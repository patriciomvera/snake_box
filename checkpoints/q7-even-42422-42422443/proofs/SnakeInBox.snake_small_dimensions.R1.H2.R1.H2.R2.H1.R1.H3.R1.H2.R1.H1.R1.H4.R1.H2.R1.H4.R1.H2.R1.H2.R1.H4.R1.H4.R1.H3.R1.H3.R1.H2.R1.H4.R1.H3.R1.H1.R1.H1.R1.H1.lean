import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s39574 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 141304358887615) (lf 936833390257324052) (lf 90117)) (node (lf 7046897705) (lf 98967723819013) (lf 8560226095687728234544) (lf 7046897705)) (node (lf 1663171) (lf 918833291707645998) (lf 1663171) (lf 1663171)) (node (lf 135805189808295) (lf 124808529051668) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1138699) (lf 3178785) (lf 17180622868) (lf 1138699)) (node (lf 105015240155303) (lf 1026938371845161046) (lf 1153035866970128452) (lf 105015240155303)) (node (lf 16174948557) (lf 963882482523619404) (lf 16174948557) (lf 16174948557)) (node (lf 1958059) (lf 1044959919126413348) (lf 1958059) (lf 1958059))) (node (node (lf 10403111059) (lf 3359063) (lf 8191183115727181119514) (lf 10403111059)) (node (lf 34638307680279) (lf 136351119769646) (lf 34638307680279) (lf 34638307680279)) (node (lf 9076770979996205891734) (lf 1117018059967332406) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303419347121) (lf 1130522267685158992) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1297089471455625232) (lf 3391869) (lf 1153049058693939232) (lf 1297089471455625232)) (node (lf 140750240481440) (lf 138553498501216) (lf 140750240481440) (lf 140750240481440)) (node (lf 14967070935) (lf 9372026973210245202010) (lf 14967070935) (lf 14967070935)) (node (lf 16712130775) (lf 747675606019375118) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1597575) (lf 17249067233) (lf 1044925280483049492) (lf 1597575)) (node (lf 3154468875) (lf 102266661453831) (lf 1153025970560024632) (lf 3154468875)) (node (lf 100344827939109294114897932) (lf 9371783754641110941742) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129454227497) (lf 1022425977131155478) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 7453250302387237781643) (lf 3309863) (lf 8560009908611962896406) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 1080987064797626464) (lf 1153040265822011472) (lf 8781505959233624260750)) (node (lf 12470404365078690807826) (lf 1080983769416859738) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8389500973) (lf 1022421580829409328) (lf 8389500973) (lf 8389500973))) (node (node (lf 83573018345606) (lf 3277149) (lf 8560036935707285307424) (lf 83573018345606)) (node (lf 136901614280857) (lf 13690830902) (lf 136901614280857) (lf 136901614280857)) (node (lf 136903762043081) (lf 8265123232001670463546) (lf 136903762043081) (lf 136903762043081)) (node (lf 974931) (lf 1130531064717836382) (lf 974931) (lf 974931))) (node (node (lf 12013854883) (lf 11543830572) (lf 8560226089090658467876) (lf 12013854883)) (node (lf 13758931139) (lf 139654889193596) (lf 13758931139) (lf 13758931139)) (node (lf 12986944728738600517712) (lf 9298276032309361573990) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136905775325369) (lf 6493974567954688507918) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 122887) (lf 3383707) (lf 999895880608120852) (lf 122887)) (node (lf 33538393350181) (lf 138550545711111) (lf 1153043562746331192) (lf 33538393350181)) (node (lf 14027415695) (lf 8412724199592309817390) (lf 14027415695) (lf 14027415695)) (node (lf 136905372803301) (lf 124804905271322) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1215997189231337478) (lf 3227961) (lf 7674674279463350894614) (lf 1215997189231337478)) (node (lf 16174686383) (lf 1135033558995271782) (lf 16174686383) (lf 16174686383)) (node (lf 16376283332) (lf 1117024661063794800) (lf 16376283332) (lf 16376283332)) (node (lf 7584210991) (lf 140754334187576) (lf 7584210991) (lf 7584210991))) (node (node (lf 12416393367) (lf 3424615) (lf 936836688792485920) (lf 12416393367)) (node (lf 1126004372998078634) (lf 131953878499386) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 52232909905947) (lf 8855419052257054507084) (lf 52232909905947) (lf 52232909905947)) (node (lf 2056371) (lf 1153003977374351372) (lf 2056371) (lf 2056371))) (node (node (lf 6641602578041397330052) (lf 15033491552) (lf 855775192826740774) (lf 6641602578041397330052)) (node (lf 127008023044291) (lf 1135006073687605292) (lf 127008023044291) (lf 127008023044291)) (node (lf 1153045214564843680) (lf 1022425976460066828) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1024123) (lf 828740402936217614) (lf 1024123) (lf 1024123)))) (node (node (node (lf 79791760605869320014184452) (lf 3260687) (lf 17180360724) (lf 79791760605869320014184452)) (node (lf 1062946280693907596) (lf 1026922978682372154) (lf 127550328897596) (lf 1062946280693907596)) (node (lf 1071978771065127054) (lf 112162266251318) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 892971) (lf 87967574753312) (lf 892971) (lf 892971))) (node (node (lf 10805715087) (lf 3227973) (lf 1153030366324899862) (lf 10805715087)) (node (lf 12550824099) (lf 123156845821996) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748167) (lf 981902372551442486) (lf 119311441748167) (lf 119311441748167)) (node (lf 62129722695761) (lf 17181925436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14698373275) (lf 3482023) (lf 8560181050895361425440) (lf 14698373275)) (node (lf 17114325167) (lf 126458199326806) (lf 17114325167) (lf 17114325167)) (node (lf 68725718605901) (lf 9298140915524447191126) (lf 68725718605901) (lf 68725718605901)) (node (lf 2007269) (lf 7674674273965792755724) (lf 2007269) (lf 2007269))) (node (node (lf 127005338443943) (lf 98967590330412) (lf 828759094633889840) (lf 127005338443943)) (node (lf 14564270279) (lf 8265123224305089069100) (lf 14564270279) (lf 14564270279)) (node (lf 107598678076771388835266596) (lf 1022431474152505358) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 14020088513050138345532) (lf 140747018567694) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 548871) (lf 9445881521099734106334) (lf 747685501624123412) (lf 548871)) (node (lf 15637749927) (lf 95666571755566) (lf 140749300269104) (lf 15637749927)) (node (lf 14698504331) (lf 1035926882019491886) (lf 14698504331) (lf 14698504331)) (node (lf 9076843046387410583718) (lf 138003608223764) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 2885804043) (lf 3326241) (lf 6493947550754970746902) (lf 2885804043)) (node (lf 131404458762415) (lf 1008926172358901850) (lf 7969930297422576746566) (lf 131404458762415)) (node (lf 15101206673) (lf 1035940076561678412) (lf 15101206673) (lf 15101206673)) (node (lf 2056363) (lf 1022418281623388198) (lf 2056363) (lf 2056363))) (node (node (lf 14161240211) (lf 3211609) (lf 8560226083593100328986) (lf 14161240211)) (node (lf 93696104730988573316399126) (lf 12483723322) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348809) (lf 1135033558256894006) (lf 53332287348809) (lf 53332287348809)) (node (lf 132506789224625) (lf 1130525566220091472) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 15100813457) (lf 3506557) (lf 8191147092427720228900) (lf 15100813457)) (node (lf 5570601027) (lf 136354743648356) (lf 5570601027) (lf 5570601027)) (node (lf 1144037465621479638) (lf 8855464099248444571744) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1144050661371723990) (lf 936826793187508238) (lf 1144050661371723990) (lf 1144050661371723990)))) (node (node (node (lf 1335443) (lf 17249018097) (lf 855775192826560532) (lf 1335443)) (node (lf 11611234467) (lf 112162266734668) (lf 7674737348549831868472) (lf 11611234467)) (node (lf 130306155323589) (lf 9150503890549486485550) (lf 130306155323589) (lf 130306155323589)) (node (lf 108807456308923179341512744) (lf 1022439171270885398) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9887797121270128132100) (lf 3440943) (lf 7305658333195195957270) (lf 9887797121270128132100)) (node (lf 62125695688749) (lf 1035953267681312868) (lf 8560289163674697580624) (lf 62125695688749)) (node (lf 1728659) (lf 1035951071677956192) (lf 1728659) (lf 1728659)) (node (lf 16175177933) (lf 1130525564072607792) (lf 16175177933) (lf 16175177933))) (node (node (lf 1253401) (lf 3318163) (lf 7010555469509138186272) (lf 1253401)) (node (lf 1531963) (lf 15301640246) (lf 1531963) (lf 1531963)) (node (lf 15101272217) (lf 9371954898024021098554) (lf 15101272217) (lf 15101272217)) (node (lf 111830139851395718072385586) (lf 639588114242846732) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10773096719422698307588) (lf 442373) (lf 1153043561404153892) (lf 10773096719422698307588)) (node (lf 15369576645) (lf 8264925065921484406828) (lf 15369576645) (lf 15369576645)) (node (lf 123710025179345) (lf 1022395190134030348) (lf 123710025179345) (lf 123710025179345)) (node (lf 136905641238713) (lf 1153009475066789902) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1171591) (lf 3260681) (lf 855785088431357972) (lf 1171591)) (node (lf 59927477723173) (lf 112159246352438) (lf 140750239547452) (lf 59927477723173)) (node (lf 16040845521) (lf 8855464071760653877294) (lf 16040845521) (lf 16040845521)) (node (lf 136904835899561) (lf 1022407286104293408) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1187857) (lf 3391803) (lf 1153022669743390742) (lf 1187857)) (node (lf 16174686381) (lf 1144046255808168048) (lf 16174686381) (lf 16174686381)) (node (lf 48934106587159) (lf 1144050656874578040) (lf 48934106587159) (lf 48934106587159)) (node (lf 16175194343) (lf 108858295500860) (lf 16175194343) (lf 16175194343))) (node (node (lf 14564139161) (lf 3211625) (lf 140748226265120) (lf 14564139161)) (node (lf 9224227823600260169882) (lf 117661435084876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608357357895706) (lf 9298167931624653324364) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9224480056518695862450) (lf 7674584201973245181964) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8412526040113757855876) (lf 16107233392) (lf 8560145025396877279270) (lf 8412526040113757855876)) (node (lf 4899528773) (lf 8043699245025388494892) (lf 4899528773) (lf 4899528773)) (node (lf 843875) (lf 140752723214348) (lf 843875) (lf 843875)) (node (lf 2072827) (lf 140747018305550) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1384583) (lf 3195157) (lf 140750239547412) (lf 1384583)) (node (lf 26941189349415) (lf 981896877879017548) (lf 1153029269497610302) (lf 26941189349415)) (node (lf 62128917192781) (lf 136351522422838) (lf 62128917192781) (lf 62128917192781)) (node (lf 811083) (lf 1130525562998865952) (lf 811083) (lf 811083))) (node (node (lf 11879456909) (lf 3162439) (lf 1153040261929697302) (lf 11879456909)) (node (lf 134702591025317) (lf 136350985551916) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881943) (lf 1117010363385823286) (lf 122610110881943) (lf 122610110881943)) (node (lf 13577312605488510992432) (lf 1130522266477199422) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10738679948) (lf 3473779) (lf 8191291205416773091360) (lf 10738679948)) (node (lf 12819308705) (lf 139652339056726) (lf 12819308705) (lf 12819308705)) (node (lf 1567320846489067596) (lf 9298194958719975735382) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 8523817079) (lf 855760899175579660) (lf 8523817079) (lf 8523817079))) (node (node (lf 1035923583082487942) (lf 963864884028997637) (lf 855780690384879664) (lf 1035923583082487942)) (node (lf 15638012101) (lf 9150566939844758159404) (lf 15638012101) (lf 15638012101)) (node (lf 130307497435301) (lf 140752723230734) (lf 130307497435301) (lf 130307497435301)) (node (lf 140754468946164) (lf 747680004065902612) (lf 140754468946164) (lf 140754468946164))))) (node (node (node (node (lf 286739) (lf 9408965512754617893054) (lf 936836688792256532) (lf 286739)) (node (lf 12416589993) (lf 1008901983103090734) (lf 855785088431390776) (lf 12416589993)) (node (lf 44535388872717) (lf 1144013273076580398) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500755045) (lf 17181925396) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403029131) (lf 3195173) (lf 6125039690877872898070) (lf 10403029131)) (node (lf 105015105872015) (lf 1080983766396960858) (lf 1153040265150922822) (lf 105015105872015)) (node (lf 132505178579089) (lf 1144026467618766924) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584194661) (lf 1022431475763118118) (lf 7584194661) (lf 7584194661))) (node (node (lf 151734014066692) (lf 3342681) (lf 6493992592248802672672) (lf 151734014066692)) (node (lf 1405154423445192728) (lf 15033860192) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 66526963769369) (lf 1144050653250650166) (lf 66526963769369) (lf 66526963769369)) (node (lf 8892402629997261095088) (lf 1130525566756962392) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1335331) (lf 3408255) (lf 8560118002699601379364) (lf 1335331)) (node (lf 13624713411) (lf 136354877866086) (lf 13624713411) (lf 13624713411)) (node (lf 53332690051105) (lf 9372026976508780085344) (lf 53332690051105) (lf 53332690051105)) (node (lf 13872496543863466164280) (lf 5903633721598635327502) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 106501) (lf 3162371) (lf 828759092217905172) (lf 106501)) (node (lf 12550791339) (lf 125356406251620) (lf 8191291218610912624696) (lf 12550791339)) (node (lf 1062963875027697860) (lf 8486466139891008454702) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 136904835916005) (lf 140754333909014) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 13758472331) (lf 3211569) (lf 1153012774138593302) (lf 13758472331)) (node (lf 11215841098488869093392) (lf 1135032458745249797) (lf 1044953867785830488) (lf 11215841098488869093392)) (node (lf 14698569923) (lf 1035953270701211748) (lf 14698569923) (lf 14698569923)) (node (lf 15906676909) (lf 101161714024504) (lf 15906676909) (lf 15906676909))) (node (node (lf 5972893719) (lf 3490145) (lf 8560081971703559094304) (lf 5972893719)) (node (lf 94905178124558541550665754) (lf 16912449590) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9150593986187843141784) (lf 9372026955618059157562) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2007251) (lf 675616911396077580) (lf 2007251) (lf 2007251))) (node (node (lf 125905424130211) (lf 12483338298) (lf 8191147093527231856678) (lf 125905424130211)) (node (lf 12027664485213765386246) (lf 918833291573428268) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 141302345490593) (lf 1022405085738827788) (lf 141302345490593) (lf 141302345490593)) (node (lf 141303956054201) (lf 1153012773601722382) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 139271) (lf 3195149) (lf 1044936275599491092) (lf 139271)) (node (lf 95119232770189) (lf 136347495350279) (lf 972891874627551292) (lf 95119232770189)) (node (lf 14966939791) (lf 9298194936729743179822) (lf 14966939791) (lf 14966939791)) (node (lf 9150666052579048063144) (lf 792721503602212896) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5435957263) (lf 3195197) (lf 140747555176470) (lf 5435957263)) (node (lf 8855234388183685070992) (lf 1144052852877934716) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232641470487) (lf 1135009369000722486) (lf 52232641470487) (lf 52232641470487)) (node (lf 17114718439) (lf 118753900298300) (lf 17114718439) (lf 17114718439))) (node (node (lf 50031738707979) (lf 3359083) (lf 8191210140623480274976) (lf 50031738707979)) (node (lf 173731159187500) (lf 126457528238156) (lf 173731159187500) (lf 173731159187500)) (node (lf 122610245001371) (lf 9298185946023162839116) (lf 122610245001371) (lf 122610245001371)) (node (lf 8389566565) (lf 6789194529629104635916) (lf 8389566565) (lf 8389566565))) (node (node (lf 56628540137507) (lf 16912539772) (lf 1153030367398641702) (lf 56628540137507)) (node (lf 5436416069) (lf 9298077842039919706156) (lf 5436416069) (lf 5436416069)) (node (lf 1892579) (lf 1022407284896333838) (lf 1892579) (lf 1892579)) (node (lf 2072701) (lf 1153029266276384782) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1646725) (lf 3326229) (lf 936857579513495572) (lf 1646725)) (node (lf 34637904994319) (lf 1080976069815566412) (lf 1153035866567475262) (lf 34637904994319)) (node (lf 62128917192721) (lf 963872586918969402) (lf 62128917192721) (lf 62128917192721)) (node (lf 1958125) (lf 140752723378208) (lf 1958125) (lf 1958125))) (node (node (lf 14027202705) (lf 3342663) (lf 1153043560464629782) (lf 14027202705)) (node (lf 1098979476296319140) (lf 11677384750) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122609976631447) (lf 1080983764853276726) (lf 122609976631447) (lf 122609976631447)) (node (lf 132507192074449) (lf 140754334236734) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1261708) (lf 3375481) (lf 8191327234213792120864) (lf 1261708)) (node (lf 17248542881) (lf 131956025983066) (lf 17248542881) (lf 17248542881)) (node (lf 69825498701911) (lf 8855446081551400173658) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523800679) (lf 140746884087820) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288670247) (lf 1008900883591462956) (lf 7674701315354766327856) (lf 3288670247)) (node (lf 1663051) (lf 8855446056262632734764) (lf 1663051) (lf 1663051)) (node (lf 9003074083391570215076) (lf 124805575901204) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 14093884496544902529118) (lf 855766396733407252) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1335429) (lf 141304358969569) (lf 747687700647411732) (lf 1335429)) (node (lf 1400875) (lf 1135002772669693998) (lf 7674701319752812838968) (lf 1400875)) (node (lf 100344237589254090412032012) (lf 1135002771930923054) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66527500755017) (lf 82470016352278) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11476787339) (lf 3162407) (lf 7231844335302459260950) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 1135026961925505114) (lf 1153049061244076102) (lf 8781505959783715651750)) (node (lf 1728595) (lf 1144031965176905814) (lf 1728595) (lf 1728595)) (node (lf 8389501029) (lf 140752723427366) (lf 8389501029) (lf 8389501029))) (node (node (lf 10256632912558071889926) (lf 3473755) (lf 6494001599448057430048) (lf 10256632912558071889926)) (node (lf 12416622761) (lf 16644472952) (lf 12416622761) (lf 12416622761)) (node (lf 15101272279) (lf 9371864826031473524794) (lf 15101272279) (lf 15101272279)) (node (lf 974965) (lf 138003608223836) (lf 974965) (lf 974965))) (node (node (lf 11208532131) (lf 3539327) (lf 999889283538452516) (lf 11208532131)) (node (lf 11953832472922519257092) (lf 138554572243056) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 53332555800657) (lf 9372026978707803340900) (lf 53332555800657) (lf 53332555800657)) (node (lf 141303956300009) (lf 675618015605342222) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 1155205) (lf 3293443) (lf 891809487940616212) (lf 1155205)) (node (lf 6862972516324592599178) (lf 126455917895782) (lf 999900278654992440) (lf 6862972516324592599178)) (node (lf 1062962225558880396) (lf 8486484154289517969454) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132506789404873) (lf 1022425977399590938) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7527046280383705464964) (lf 3424567) (lf 8191147084731138834454) (lf 7527046280383705464964)) (node (lf 11879702701) (lf 1080990361923141639) (lf 1044957166320730204) (lf 11879702701)) (node (lf 134154915823812) (lf 1144039661758300260) (lf 134154915823812) (lf 134154915823812)) (node (lf 9298240007367613317292) (lf 124806918537272) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3825475609) (lf 3424613) (lf 7674674284960909033504) (lf 3825475609)) (node (lf 105015911276715) (lf 119859250413626) (lf 105015911276715) (lf 105015911276715)) (node (lf 51133398278219) (lf 8412679180088710447180) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023635) (lf 999876089398591500) (lf 2023635) (lf 2023635))) (node (node (lf 99517413531813) (lf 14362001413) (lf 7674674288259443916838) (lf 99517413531813)) (node (lf 12027736550504384708614) (lf 1026919682630516780) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 141302345375905) (lf 1022418279878557708) (lf 141302345375905) (lf 141302345375905)) (node (lf 9445854497302812229816) (lf 8560081961807954444302) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 335889) (lf 3326221) (lf 114354578489364) (lf 335889)) (node (lf 130303739076749) (lf 981886982408585274) (lf 118753430536252) (lf 130303739076749)) (node (lf 1071978771065159878) (lf 9298276001523035996206) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9150666052578913616040) (lf 1022425977802244128) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 3288604689) (lf 3350935) (lf 1153025968278323222) (lf 3288604689)) (node (lf 3959840787) (lf 102266124582956) (lf 3959840787) (lf 3959840787)) (node (lf 103367511432038939215151126) (lf 1080976068271767606) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114718383) (lf 127550328954940) (lf 17114718383) (lf 17114718383))) (node (node (lf 12550627475) (lf 3375473) (lf 8560172043696106668064) (lf 12550627475)) (node (lf 69823216705583) (lf 139651667968076) (lf 69823216705583) (lf 69823216705583)) (node (lf 1126020317460381850) (lf 9298276018015710412876) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16712114357) (lf 8560081960708442816524) (lf 16712114357) (lf 16712114357))) (node (node (lf 88859811120682653817520134) (lf 783720902222528556) (lf 140748629180454) (lf 88859811120682653817520134)) (node (lf 7047094345) (lf 8486466138791496826924) (lf 7047094345) (lf 7047094345)) (node (lf 57731139018789) (lf 78071969841166) (lf 57731139018789) (lf 57731139018789)) (node (lf 68726792364093) (lf 1153035863346249742) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1384601) (lf 3277079) (lf 1044949469739221012) (lf 1384601)) (node (lf 91277957943849737030778894) (lf 1135019265344110668) (lf 999903577189875774) (lf 91277957943849737030778894)) (node (lf 12396716473473078755344) (lf 1080966177230815290) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1941675) (lf 90166597746724) (lf 1941675) (lf 1941675))) (node (node (lf 1812111379) (lf 3260753) (lf 1153011674895384602) (lf 1812111379)) (node (lf 31339772796951) (lf 119858445107246) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116066455) (lf 1080987063388209206) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507191877809) (lf 1022439174492110918) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1297089471455625232) (lf 3473785) (lf 1044923081460252704) (lf 1297089471455625232)) (node (lf 17248428193) (lf 125359358771296) (lf 17248428193) (lf 17248428193)) (node (lf 140202833862875) (lf 9298185953719744233562) (lf 140202833862875) (lf 140202833862875)) (node (lf 7986798647) (lf 999876089399181324) (lf 7986798647) (lf 7986798647))) (node (node (lf 3825541157) (lf 1035922481355735084) (lf 7674737344151785357360) (lf 3825541157)) (node (lf 1679563) (lf 9371981911925203976236) (lf 1679563) (lf 1679563)) (node (lf 108203214782563847118798886) (lf 6644269076) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 115457101795695841518534718) (lf 999881586956746772) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))) (node (node (node (node (node (lf 155653) (lf 141304358756543) (lf 999883785980035092) (lf 155653)) (node (lf 11342766245) (lf 98967724531758) (lf 1153035865627951152) (lf 11342766245)) (node (lf 1794251) (lf 981883686490947630) (lf 1794251) (lf 1794251)) (node (lf 9076870068535266394310) (lf 138002668584980) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1006739467) (lf 3211553) (lf 1044957166320730132) (lf 1006739467)) (node (lf 97318524477583) (lf 1035945571099918422) (lf 999906875724759108) (lf 97318524477583)) (node (lf 15101206729) (lf 981896881033134156) (lf 15101206729) (lf 15101206729)) (node (lf 1859787) (lf 140752723410980) (lf 1859787) (lf 1859787))) (node (node (lf 12013723795) (lf 3424599) (lf 1153022670011826202) (lf 12013723795)) (node (lf 34638307581975) (lf 138550143057966) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061472918) (lf 1135032458745249846) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 132507057660081) (lf 124808529150032) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1319065) (lf 3416479) (lf 1153012775078117412) (lf 1319065)) (node (lf 140749837828256) (lf 139653010145376) (lf 140749837828256) (lf 140749837828256)) (node (lf 140202699612375) (lf 9298276025712291807322) (lf 140202699612375) (lf 140202699612375)) (node (lf 17114783975) (lf 792711602964168718) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1204363) (lf 17249050873) (lf 140748494503956) (lf 1204363)) (node (lf 3959775267) (lf 112162266251269) (lf 7674728341350577111096) (lf 3959775267)) (node (lf 114912724082885) (lf 8043699246124900122670) (lf 114912724082885) (lf 114912724082885)) (node (lf 66527500738601) (lf 1022431474689376278) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1155085) (lf 3326247) (lf 1153009475603660822) (lf 1155085)) (node (lf 1450033) (lf 1080987064931844192) (lf 999913472794525776) (lf 1450033)) (node (lf 1761491) (lf 1135026964945403994) (lf 1761491) (lf 1761491)) (node (lf 7315497005) (lf 1022425978875985968) (lf 7315497005) (lf 7315497005))) (node (node (lf 963853893275631750) (lf 3342685) (lf 1153012774809681952) (lf 963853893275631750)) (node (lf 16711622825) (lf 14362001462) (lf 16711622825) (lf 16711622825)) (node (lf 136903762043033) (lf 8855419042361449857082) (lf 136903762043033) (lf 136903762043033)) (node (lf 974899) (lf 140754334498910) (lf 974899) (lf 974899))) (node (node (lf 12013887651) (lf 11678048302) (lf 1153035864822644772) (lf 12013887651)) (node (lf 125907840311491) (lf 810743601981407276) (lf 125907840311491) (lf 125907840311491)) (node (lf 12986944728738600517664) (lf 9372063008604333998182) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 141303956283625) (lf 7674566188674247294990) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 188423) (lf 3178761) (lf 1044931877552914452) (lf 188423)) (node (lf 26941055082509) (lf 138550545801340) (lf 1153049060304551992) (lf 26941055082509)) (node (lf 14966988999) (lf 8855446057362144362542) (lf 14966988999) (lf 14966988999)) (node (lf 132506789388489) (lf 1022439171539320858) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11745239183) (lf 3277113) (lf 828744800982728726) (lf 11745239183)) (node (lf 11879686313) (lf 1144040758250029158) (lf 11879686313) (lf 11879686313)) (node (lf 16376332484) (lf 1135039059573309552) (lf 16376332484) (lf 16376332484)) (node (lf 8523735143) (lf 124807320944700) (lf 8523735143) (lf 8523735143))) (node (node (lf 14563877015) (lf 3457383) (lf 972865486348320800) (lf 14563877015)) (node (lf 1126004372998078618) (lf 136351925076026) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 50033349713947) (lf 9150566957436944203852) (lf 50033349713947) (lf 50033349713947)) (node (lf 1859795) (lf 1153006176397639692) (lf 1859795) (lf 1859795))) (node (node (lf 8412490009117514285188) (lf 15301927012) (lf 140748628918310) (lf 8412490009117514285188)) (node (lf 15503909063) (lf 1144013272942362668) (lf 15503909063) (lf 15503909063)) (node (lf 9445746397715736690848) (lf 124803965747212) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 1040507) (lf 8191183109130111352846) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1106053) (lf 3293455) (lf 936853181466918932) (lf 1106053)) (node (lf 1062944631225090188) (lf 1116994970222804999) (lf 17180622908) (lf 1062944631225090188)) (node (lf 1071978770662473870) (lf 117659824472118) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 909411) (lf 124805307924512) (lf 909411) (lf 909411))) (node (node (lf 11879456911) (lf 3260741) (lf 8560226081394077073430) (lf 11879456911)) (node (lf 12550824083) (lf 125355869110316) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748119) (lf 1008923970718318646) (lf 119311441748119) (lf 119311441748119)) (node (lf 62129722499121) (lf 1022425979815510078) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 120409073868939) (lf 3359091) (lf 1153030366995988512) (lf 120409073868939)) (node (lf 140200551866543) (lf 131955757547606) (lf 140200551866543) (lf 140200551866543)) (node (lf 68725987057741) (lf 8855446079352376918102) (lf 68725987057741) (lf 68725987057741)) (node (lf 16443547829) (lf 828739303424589836) (lf 16443547829) (lf 16443547829))) (node (node (lf 783718705347707014) (lf 918828887084204037) (lf 8191183127821809025072) (lf 783718705347707014)) (node (lf 15638012103) (lf 8412697176895033917484) (lf 15638012103) (lf 15638012103)) (node (lf 130307766132933) (lf 124804099964942) (lf 130307766132933) (lf 130307766132933)) (node (lf 114852565098911132447113276) (lf 1153043559927758862) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 155659) (lf 9445881521099734106302) (lf 792721498568917012) (lf 155659)) (node (lf 11879653541) (lf 963865986829303854) (lf 8560289146082511536176) (lf 11879653541)) (node (lf 1679437) (lf 1080962878293278766) (lf 1679437) (lf 1679437)) (node (lf 9076870067985174806694) (lf 127558583386132) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5033287691) (lf 3391779) (lf 8559982887014198624278) (lf 5033287691)) (node (lf 131403519221903) (lf 1026940570734198874) (lf 936857580318883910) (lf 131403519221903)) (node (lf 16174948497) (lf 1080976072835465292) (lf 16174948497) (lf 16174948497)) (node (lf 1663147) (lf 91266109374502) (lf 1663147) (lf 1663147))) (node (node (lf 945853788618670227) (lf 3227993) (lf 1153035864151556122) (lf 945853788618670227)) (node (lf 1515577) (lf 13691682892) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 1144040757645852726) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303419117745) (lf 1044959922079203408) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1843361) (lf 3539325) (lf 8560081973902582349860) (lf 1843361)) (node (lf 5033746499) (lf 138553766936676) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 9298185957018279116896) (lf 1843297) (lf 1843297)) (node (lf 2039929) (lf 999877188910219278) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597587) (lf 17249018081) (lf 936839987327189012) (lf 1597587)) (node (lf 12550774955) (lf 119858848129114) (lf 1153030368606601272) (lf 12550774955)) (node (lf 114912724033677) (lf 9298077843139431333934) (lf 114912724033677) (lf 114912724033677)) (node (lf 108807751456828358694338600) (lf 1130525562327777302) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9887797121270329483268) (lf 3457327) (lf 7674593214670058078230) (lf 9887797121270329483268)) (node (lf 62125695688745) (lf 1080989262411497477) (lf 1153043564356943952) (lf 62125695688745)) (node (lf 14698602707) (lf 1080987067951743072) (lf 14698602707) (lf 14698602707)) (node (lf 16175177901) (lf 1044959919931719728) (lf 16175177901) (lf 16175177901))) (node (node (lf 1677910037) (lf 3375457) (lf 7674638256163890004000) (lf 1677910037)) (node (lf 34638710399003) (lf 15435874358) (lf 34638710399003) (lf 34638710399003)) (node (lf 16711885001) (lf 8855464078357723643962) (lf 16711885001) (lf 16711885001)) (node (lf 2023669) (lf 6493893502061884063756) (lf 2023669) (lf 2023669))) (node (node (lf 88255274378863047984037892) (lf 442375) (lf 1153049058962374692) (lf 88255274378863047984037892)) (node (lf 15369609413) (lf 8855220876281263800364) (lf 15369609413) (lf 15369609413)) (node (lf 141302345490649) (lf 124803965157388) (lf 141302345490649) (lf 141302345490649)) (node (lf 136905641107641) (lf 6493992582353198022670) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1237127) (lf 3293449) (lf 936849882931986452) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 119855827861558) (lf 107758314094652) (lf 90673421238059478307651620)) (node (lf 14966988943) (lf 9298185929530488422446) (lf 14966988943) (lf 14966988943)) (node (lf 136905372803273) (lf 1022408385615937568) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1140973581) (lf 3440955) (lf 855766396733718550) (lf 1140973581)) (node (lf 132503030833297) (lf 1135043454599921784) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775721031) (lf 1144052855897833596) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114734831) (lf 124807857881148) (lf 17114734831) (lf 17114734831))) (node (node (lf 972878685320454294) (lf 3260777) (lf 7674701306558673305632) (lf 972878685320454294)) (node (lf 68723570860077) (lf 119860458373196) (lf 68723570860077) (lf 68723570860077)) (node (lf 104576584816600607743361050) (lf 8486529206778466173004) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2007157) (lf 8191093036038052151308) (lf 2007157) (lf 2007157))) (node (node (lf 1368103) (lf 16644104312) (lf 1153025969352065062) (lf 1368103)) (node (lf 5436416071) (lf 8265060173910305767468) (lf 5436416071) (lf 5436416071)) (node (lf 811075) (lf 124804099375118) (lf 811075) (lf 811075)) (node (lf 2089211) (lf 7674701296663068655630) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1646727) (lf 3227925) (lf 936856480001851412) (lf 1646727)) (node (lf 26941189349391) (lf 981896878013235276) (lf 1153030369009254462) (lf 26941189349391)) (node (lf 53331750395921) (lf 138550545711158) (lf 53331750395921) (lf 53331750395921)) (node (lf 811051) (lf 1044959918857977888) (lf 811051) (lf 811051))) (node (node (lf 14026940557) (lf 3211591) (lf 999881586957320214) (lf 14026940557)) (node (lf 101167217918116) (lf 138550008840236) (lf 101167217918116) (lf 101167217918116)) (node (lf 135804250415303) (lf 1135024762163740726) (lf 135804250415303) (lf 135804250415303)) (node (lf 13577312605488510795824) (lf 138001460723774) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10738679948) (lf 3506547) (lf 8560226086891635212320) (lf 10738679948)) (node (lf 17248542905) (lf 123159932829786) (lf 17248542905) (lf 17248542905)) (node (lf 1826911) (lf 9298239994716249522262) (lf 1826911) (lf 1826911)) (node (lf 8121147495) (lf 936825693676208140) (lf 8121147495) (lf 8121147495))) (node (node (lf 1035923583015338118) (lf 963864887317676076) (lf 96763197751344) (lf 1035923583015338118)) (node (lf 14564335817) (lf 9298140892434703007788) (lf 14564335817) (lf 14564335817)) (node (lf 9003074085041039229124) (lf 140754333843470) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 140754468946156) (lf 792716001010696212) (lf 140754468946156) (lf 140754468946156))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304359002353) (lf 999887084514967572) (lf 77978150488493595035746308)) (node (lf 15637815465) (lf 1026916381612605486) (lf 101161244262456) (lf 15637815465)) (node (lf 51132727140365) (lf 963865983540707374) (lf 51132727140365) (lf 51132727140365)) (node (lf 66528037642343) (lf 1022405086409916438) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476770955) (lf 3227941) (lf 6493974572352735019030) (lf 11476770955)) (node (lf 131404458746023) (lf 1117012563415990362) (lf 999907975236386886) (lf 131404458746023)) (node (lf 132506252353737) (lf 981902378591273046) (lf 132506252353737) (lf 132506252353737)) (node (lf 8389533805) (lf 124805710577702) (lf 8389533805) (lf 8389533805))) (node (node (lf 151734215417860) (lf 3359067) (lf 7674584212968361459744) (lf 151734215417860)) (node (lf 11511308765289750265880) (lf 15302295652) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12691792317210438467608) (lf 1144052852273938486) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9445818464107209818288) (lf 140752723837016) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 2617548835) (lf 3441023) (lf 1153022670682914852) (lf 2617548835)) (node (lf 14161600707) (lf 138553901154406) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018385) (lf 9150621013826612281444) (lf 53332690018385) (lf 53332690018385)) (node (lf 13872496543863466033208) (lf 6124994650483552600078) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 172037) (lf 3195139) (lf 96761050169364) (lf 172037)) (node (lf 11745452171) (lf 125356405981191) (lf 8560226100085774745656) (lf 11745452171)) (node (lf 936861435992506508) (lf 9298122879135705120814) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 128108608659657) (lf 1022405086678351898) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 11611021453) (lf 3244337) (lf 6789194535126662774806) (lf 11611021453)) (node (lf 11216124826914795126800) (lf 1135032459483644004) (lf 140751984623704) (lf 11216124826914795126800)) (node (lf 14698569875) (lf 1080989266974998628) (lf 14698569875) (lf 14698569875)) (node (lf 16980484301) (lf 1022425979412856888) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214797333) (lf 3514795) (lf 1153018272367902752) (lf 2214797333)) (node (lf 94905178124558541550600218) (lf 17046683702) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1794139) (lf 9298276008120105762874) (lf 1794139) (lf 1794139)) (node (lf 2007219) (lf 792710503452540940) (lf 2007219) (lf 2007219))) (node (node (lf 99517413499043) (lf 12482723847) (lf 8560081975002093977638) (lf 99517413499043)) (node (lf 12027736542807803314182) (lf 963869287847215148) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 141302345441489) (lf 1022407284762116108) (lf 141302345441489) (lf 141302345441489)) (node (lf 136904835801273) (lf 7231916388498450808846) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 204807) (lf 3244301) (lf 140749836845076) (lf 204807)) (node (lf 97318390243469) (lf 138547525812278) (lf 114355383959612) (lf 97318390243469)) (node (lf 16040845511) (lf 9371981913024715604014) (lf 16040845511) (lf 16040845511)) (node (lf 8855486620552901755048) (lf 1022418281220735008) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2214731789) (lf 3244349) (lf 7674701301061115166742) (lf 2214731789)) (node (lf 1466419) (lf 95669054717996) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 1008918473160097846) (lf 52232641372183) (lf 52232641372183)) (node (lf 1958119) (lf 138003205521468) (lf 1958119) (lf 1958119))) (node (node (lf 1270046982567772170) (lf 3391851) (lf 8560145022098342395936) (lf 1270046982567772170)) (node (lf 1564735) (lf 131955086458956) (lf 1564735) (lf 1564735)) (node (lf 1126021967331868874) (lf 9150621000632472748108) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16980582645) (lf 7010555458514021908492) (lf 16980582645) (lf 16980582645))) (node (node (lf 56628540203047) (lf 17046683653) (lf 8560226090190170095654) (lf 56628540203047)) (node (lf 5973286981) (lf 8043744281021662281772) (lf 5973286981) (lf 5973286981)) (node (lf 1859779) (lf 1022408384407977998) (lf 1859779) (lf 1859779)) (node (lf 68727329366109) (lf 891790797719519246) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1253521) (lf 3162391) (lf 1044943972181000212) (lf 1253521)) (node (lf 34637770711055) (lf 1117004866834595916) (lf 972881979291402302) (lf 34637770711055)) (node (lf 12396716473473078755400) (lf 981886985428484154) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1941731) (lf 140748226781216) (lf 1941731) (lf 1941731))) (node (node (lf 7674638256168252850316) (lf 3457357) (lf 1153049058022850582) (lf 7674638256168252850316)) (node (lf 134152566751396) (lf 102266258800686) (lf 134152566751396) (lf 134152566751396)) (node (lf 118211661586583) (lf 1117012562409111606) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507192074417) (lf 140754334285892) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1310860) (lf 3408249) (lf 8560262115688654241824) (lf 1310860)) (node (lf 12416589985) (lf 136354072559706) (lf 12416589985) (lf 12416589985)) (node (lf 69825364451415) (lf 9298167939321234718810) (lf 69825364451415) (lf 69825364451415)) (node (lf 8523800663) (lf 1153025967607234572) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825541159) (lf 1026915279751708677) (lf 855780692398161968) (lf 3825541159)) (node (lf 6107537483) (lf 9298167914032467279916) (lf 6107537483) (lf 6107537483)) (node (lf 1892455) (lf 124805710135316) (lf 1892455) (lf 1892455)) (node (lf 14093884496544902529086) (lf 936831191234035732) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1138823) (lf 17249067257) (lf 828752495148040212) (lf 1138823)) (node (lf 3154485291) (lf 1144009971924451374) (lf 855785090444673080) (lf 3154485291)) (node (lf 100344827885064449117683724) (lf 1144009971319881774) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 66527500754985) (lf 124804636573718) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13624270987) (lf 3211559) (lf 7674566193072293806102) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 1026943869269082208) (lf 972891874896052304) (lf 8781442908838841073806)) (node (lf 6107619411) (lf 1008926175378800730) (lf 6107619411) (lf 6107619411)) (node (lf 7315693645) (lf 140754334040102) (lf 7315693645) (lf 7315693645))) (node (node (lf 10256777027746147745798) (lf 3490139) (lf 6789149504627947126816) (lf 10256777027746147745798)) (node (lf 12416622745) (lf 16912908412) (lf 12416622745) (lf 12416622745)) (node (lf 14564384969) (lf 8043744288718243676218) (lf 14564384969) (lf 14564384969)) (node (lf 958563) (lf 127558583386204) (lf 958563) (lf 958563))) (node (node (lf 11476967587) (lf 1105925) (lf 140748494700580) (lf 11476967587)) (node (lf 11953940559313576148996) (lf 139654083887216) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 53332555800609) (lf 9298276031209849946212) (lf 53332555800609) (lf 53332555800609)) (node (lf 141303956299993) (lf 8559964868217642598414) (lf 141303956299993) (lf 141303956299993)))) (node (node (node (lf 1351813) (lf 3416479) (lf 936845484885409812) (lf 1351813)) (node (lf 1417261) (lf 136351522422791) (lf 1044936275599786040) (lf 1417261)) (node (lf 1062963875027648652) (lf 8855419035764380090414) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132506789404841) (lf 1022431474957811738) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1171471) (lf 3473719) (lf 1153018271696814102) (lf 1171471)) (node (lf 132503030849709) (lf 1080990363466727526) (lf 140752387293276) (lf 132503030849709)) (node (lf 14497235140) (lf 1080990366486626406) (lf 14497235140) (lf 14497235140)) (node (lf 1957999) (lf 1130525564609478712) (lf 1957999) (lf 1957999))) (node (node (lf 5972959257) (lf 3457381) (lf 8560118000500578123808) (lf 5972959257)) (node (lf 105015911276699) (lf 123157785346106) (lf 105015911276699) (lf 105015911276699)) (node (lf 51133398278171) (lf 8855401037858544992332) (lf 51133398278171) (lf 51133398278171)) (node (lf 2023603) (lf 140746883760140) (lf 2023603) (lf 2023603))) (node (node (lf 125905692598437) (lf 14362001415) (lf 828753597075750950) (lf 125905692598437)) (node (lf 14430052551) (lf 1035926881885274156) (lf 14430052551) (lf 14430052551)) (node (lf 1153045214564909264) (lf 76972458213388) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 9187586568371679461560) (lf 1153018271159943182) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 598033) (lf 3162383) (lf 6174507028) (lf 598033)) (node (lf 792728653582860428) (lf 1008908577555300357) (lf 999917870841004092) (lf 792728653582860428)) (node (lf 999913480043151502) (lf 9372062977818008420398) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 909421) (lf 1022431475360464928) (lf 909421) (lf 909421))) (node (node (lf 5436088337) (lf 3547567) (lf 1153029266813255702) (lf 5436088337)) (node (lf 12550840499) (lf 112161729380396) (lf 12550840499) (lf 12550840499)) (node (lf 103367511405016791359471638) (lf 1117004865827602486) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1958063) (lf 127558583386172) (lf 1958063) (lf 1958063))) (node (node (lf 14698111123) (lf 3408241) (lf 1153029267484344352) (lf 14698111123)) (node (lf 69823216672815) (lf 119861129461846) (lf 69823216672815) (lf 69823216672815)) (node (lf 9224371956382669815962) (lf 9372081008709192351820) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980549861) (lf 1153018271025725452) (lf 16980549861) (lf 16980549861))) (node (node (lf 88859811120685952419553286) (lf 98967589584901) (lf 1153043561538371622) (lf 88859811120685952419553286)) (node (lf 7047159881) (lf 8855401020266358947884) (lf 7047159881) (lf 7047159881)) (node (lf 107598678076773038304280644) (lf 124804099702798) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 14020088513050675347548) (lf 8560262105793049591822) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1646745) (lf 3293463) (lf 140751447654420) (lf 1646745)) (node (lf 97318524510375) (lf 981902375571374166) (lf 140750239793214) (lf 97318524510375)) (node (lf 12396716473473078722576) (lf 1116994974249844794) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1958115) (lf 1022431475628900388) (lf 1958115) (lf 1958115))) (node (node (lf 1812127763) (lf 3342673) (lf 1153012774407028762) (lf 1812127763)) (node (lf 34638441930791) (lf 123156980039726) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571270) (lf 1135030259721961526) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303419347177) (lf 1044959921408114758) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 158336117121048) (lf 3187075) (lf 140748226527264) (lf 158336117121048)) (node (lf 104465954111648) (lf 126458870415456) (lf 104465954111648) (lf 104465954111648)) (node (lf 15101321431) (lf 9150621008329054142554) (lf 15101321431) (lf 15101321431)) (node (lf 7986667575) (lf 140746884349964) (lf 7986667575) (lf 7986667575))) (node (node (lf 7046766629) (lf 1080958476085460999) (lf 1153030368069730352) (lf 7046766629)) (node (lf 13758980291) (lf 9298239971626505338924) (lf 13758980291) (lf 13758980291)) (node (lf 108203214782563297027211302) (lf 124807320944660) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 141304358953183) (lf 1044917583901540372) (lf 141304358953183) (lf 141304358953183)))))) (node (node (node (node (node (lf 90119) (lf 140204310257855) (lf 140747823333396) (lf 90119)) (node (lf 11879653543) (lf 98967723819015) (lf 1153040263674527792) (lf 11879653543)) (node (lf 1663115) (lf 1008905284255219758) (lf 1663115) (lf 1663115)) (node (lf 9076870068535266394278) (lf 15234465812) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1812045835) (lf 3244321) (lf 140752387293204) (lf 1812045835)) (node (lf 131403519221927) (lf 1080981567373705302) (lf 140750642446404) (lf 131403519221927)) (node (lf 16174948553) (lf 1008918478797406284) (lf 16174948553) (lf 16174948553)) (node (lf 1859755) (lf 140754334023716) (lf 1859755) (lf 1859755))) (node (node (lf 14161207443) (lf 3490135) (lf 140747823611930) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 139649654702126) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 1144039658134208566) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303419314385) (lf 138002668683344) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 15100813465) (lf 3441021) (lf 6789194542823244169252) (lf 15100813465)) (node (lf 1597507) (lf 126459138850916) (lf 1597507) (lf 1597507)) (node (lf 17114587355) (lf 9372081016405773746266) (lf 17114587355) (lf 17114587355)) (node (lf 17114783959) (lf 828740400520003598) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1335435) (lf 17249050865) (lf 792724797103849492) (lf 1335435)) (node (lf 3959775243) (lf 112162266718284) (lf 882806688208945208) (lf 3959775243)) (node (lf 114912724082829) (lf 8265060175009817395246) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642313) (lf 1130517865746268182) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9887652990688889487364) (lf 3522861) (lf 1153011674626949142) (lf 9887652990688889487364)) (node (lf 26941189365801) (lf 1135030259721961477) (lf 1044949469739319376) (lf 26941189365801)) (node (lf 1794259) (lf 1144034164200161370) (lf 1794259) (lf 1794259)) (node (lf 16175177957) (lf 1022431476434206768) (lf 16175177957) (lf 16175177957))) (node (node (lf 117657945956486) (lf 3162463) (lf 6789194540624220913696) (lf 117657945956486)) (node (lf 16711622809) (lf 14630469686) (lf 16711622809) (lf 16711622809)) (node (lf 15101272265) (lf 9298140900131284402234) (lf 15101272265) (lf 15101272265)) (node (lf 811091) (lf 140753059471464) (lf 811091) (lf 811091))) (node (node (lf 8338730055520019054755) (lf 1474693) (lf 1153040262869221412) (lf 8338730055520019054755)) (node (lf 15369543875) (lf 7895990184446622285868) (lf 15369543875) (lf 15369543875)) (node (lf 12986944728738600452128) (lf 9372081023002843512934) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 141303956283609) (lf 8191075022739054264334) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 319495) (lf 3211529) (lf 140749299908628) (lf 319495)) (node (lf 33538393350157) (lf 139650057412734) (lf 936853181466918972) (lf 33538393350157)) (node (lf 16040730823) (lf 9298167915131978907694) (lf 16040730823) (lf 16040730823)) (node (lf 132506789388457) (lf 1044959918455324698) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11745222795) (lf 3309881) (lf 8191183113528157863958) (lf 11745222795)) (node (lf 132503030833321) (lf 1135039056553410672) (lf 132503030833321) (lf 132503030833321)) (node (lf 1761367) (lf 1144046258828066928) (lf 1761367) (lf 1761367)) (node (lf 7449927727) (lf 138001460478012) (lf 7449927727) (lf 7449927727))) (node (node (lf 12416458905) (lf 3539303) (lf 87967104729120) (lf 12416458905)) (node (lf 1126004372998013082) (lf 138550948364346) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 104576584825608357357961290) (lf 8412724216084984234060) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1859763) (lf 1153009474932572172) (lf 1859763) (lf 1859763))) (node (node (lf 8412526037914533249156) (lf 15435874309) (lf 7674701309857208188966) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 8855274919476792344620) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1153045214162190496) (lf 1022439170599796748) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 1007707) (lf 1153022669206519822) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1187975) (lf 3326223) (lf 999903577189629972) (lf 1187975)) (node (lf 1062946280693858444) (lf 1135009369739460666) (lf 140752387293244) (lf 1062946280693858444)) (node (lf 1712209) (lf 119858847760438) (lf 1712209) (lf 1712209)) (node (lf 909387) (lf 137999447457824) (lf 909387) (lf 909387))) (node (node (lf 14026940559) (lf 3293509) (lf 1153035863883120662) (lf 14026940559)) (node (lf 837768498751226002) (lf 126455380754476) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122610110881991) (lf 1035945568885194806) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129454063665) (lf 1022431477373730878) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 981886983751221386) (lf 3391859) (lf 7969930276531855818784) (lf 981886983751221386)) (node (lf 139650796044462) (lf 136353804124246) (lf 139650796044462) (lf 139650796044462)) (node (lf 1567305453124927564) (lf 8855464093750886432854) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 2007221) (lf 8191183108030599725068) (lf 2007221) (lf 2007221))) (node (node (lf 8486285992611741450374) (lf 918828887084204039) (lf 8560118009296671146032) (lf 8486285992611741450374)) (node (lf 14027399365) (lf 8486484153190006341676) (lf 14027399365) (lf 14027399365)) (node (lf 130307766132901) (lf 1022439170734014478) (lf 130307766132901) (lf 130307766132901)) (node (lf 1153060609606975724) (lf 1153049057485979662) (lf 1153060609606975724) (lf 1153060609606975724))))) (node (node (node (node (lf 286731) (lf 9445881521099733975230) (lf 828750296124751892) (lf 286731)) (node (lf 12416524453) (lf 981880385204600878) (lf 1153043562209460272) (lf 12416524453)) (node (lf 44535388921925) (lf 1116991675312308270) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908841) (lf 138004279394324) (lf 1908841) (lf 1908841))) (node (node (lf 5033385995) (lf 3424547) (lf 1153006177068728342) (lf 5033385995)) (node (lf 96218744414351) (lf 1026940570868416602) (lf 8191291226307494019142) (lf 96218744414351)) (node (lf 132505178579145) (lf 1117004869854494796) (lf 132505178579145) (lf 132505178579145)) (node (lf 9224444023323630321834) (lf 1022421580158320678) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1243006692703223812) (lf 3277145) (lf 140747823874074) (lf 1243006692703223812)) (node (lf 66524279136297) (lf 14362771542) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332287348761) (lf 1144046255204073526) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445818464107210014928) (lf 140752723771472) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 15100813465) (lf 3359103) (lf 1153018272636338212) (lf 15100813465)) (node (lf 5570650179) (lf 139653278580836) (lf 5570650179) (lf 5570650179)) (node (lf 53332690051161) (lf 8855473106447699329120) (lf 53332690051161) (lf 53332690051161)) (node (lf 66527500640313) (lf 1044913185855012878) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1597603) (lf 17248952545) (lf 1044926379994693652) (lf 1597603)) (node (lf 11611234443) (lf 123157383012448) (lf 7969930289725995352120) (lf 11611234443)) (node (lf 130306155323533) (lf 9371864819434403758126) (lf 130306155323533) (lf 130306155323533)) (node (lf 108807751488355205487591464) (lf 1044959918186889238) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9731940491) (lf 3522863) (lf 747680007689912342) (lf 9731940491)) (node (lf 62125695688721) (lf 1080989262411497479) (lf 1153049061915164752) (lf 62125695688721)) (node (lf 14430134467) (lf 1135030263480287328) (lf 14430134467) (lf 14430134467)) (node (lf 16980484325) (lf 140752723509296) (lf 16980484325) (lf 16980484325))) (node (node (lf 2214797335) (lf 3408225) (lf 792721501521838112) (lf 2214797335)) (node (lf 33539064422427) (lf 16107044918) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711884953) (lf 9298185936127558189114) (lf 16711884953) (lf 16711884953)) (node (lf 2056437) (lf 6789041407241773760524) (lf 2056437) (lf 2056437))) (node (node (lf 10773348921001831055364) (lf 1105974) (lf 6789194543922755797030) (lf 10773348921001831055364)) (node (lf 8412634141899923931268) (lf 9297942734051098345516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025179297) (lf 1022399588180606988) (lf 123710025179297) (lf 123710025179297)) (node (lf 141303956185305) (lf 1153011674090078222) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1368199) (lf 3326217) (lf 101161244229652) (lf 1368199)) (node (lf 97318390292645) (lf 123154362794038) (lf 140750642249788) (lf 97318390292645)) (node (lf 16040730767) (lf 9371972905825460846638) (lf 16040730767) (lf 16040730767)) (node (lf 136905372803241) (lf 792721501991600160) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2214731791) (lf 3473723) (lf 82469546590230) (lf 2214731791)) (node (lf 16174686377) (lf 1144050653250650119) (lf 16174686377) (lf 16174686377)) (node (lf 52232775720983) (lf 1008908577555300406) (lf 52232775720983) (lf 52232775720983)) (node (lf 1974511) (lf 114355853721660) (lf 1974511) (lf 1974511))) (node (node (lf 1269787) (lf 3309929) (lf 7969849211738563002400) (lf 1269787)) (node (lf 173726931304492) (lf 123158993305676) (lf 173726931304492) (lf 173726931304492)) (node (lf 104576584825607806998102042) (lf 8855464088253328293964) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389599349) (lf 1153011673955860492) (lf 8389599349) (lf 8389599349))) (node (node (lf 30239724216359) (lf 16912449541) (lf 1153029267886997542) (lf 30239724216359)) (node (lf 5973286983) (lf 8412634126500250615852) (lf 5973286983) (lf 5973286983)) (node (lf 811043) (lf 1022399588314824718) (lf 811043) (lf 811043)) (node (lf 2056411) (lf 855762000700489742) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1253509) (lf 3277077) (lf 1044942872669356052) (lf 1253509)) (node (lf 34637904994343) (lf 1008918475777507404) (lf 936853182272372798) (lf 34637904994343)) (node (lf 62127843418129) (lf 139650057355318) (lf 62127843418129) (lf 62127843418129)) (node (lf 614443) (lf 1130531060557086752) (lf 614443) (lf 614443))) (node (node (lf 11879587985) (lf 3260743) (lf 140747555438614) (lf 11879587985)) (node (lf 1098979476296319140) (lf 139649520484396) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311441649815) (lf 1008926169741606966) (lf 119311441649815) (lf 119311441649815)) (node (lf 13577312605488242360368) (lf 1130525565012131902) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1310874) (lf 3539315) (lf 1153035864554209312) (lf 1310874)) (node (lf 12819243169) (lf 125358956118106) (lf 12819243169) (lf 12819243169)) (node (lf 53332690034775) (lf 9298276023513268551766) (lf 53332690034775) (lf 53332690034775)) (node (lf 8121147479) (lf 76971988451340) (lf 8121147479) (lf 8121147479))) (node (node (lf 1384489) (lf 1008900880973791237) (lf 999895880608219184) (lf 1384489)) (node (lf 15638077641) (lf 8412724198492798189612) (lf 15638077641) (lf 15638077641)) (node (lf 9003074085041039229092) (lf 124804636262420) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 139105000128748) (lf 828744798566531092) (lf 139105000128748) (lf 139105000128748))))) (node (node (node (node (lf 1138821) (lf 17249067261) (lf 1044923081459761172) (lf 1138821)) (node (lf 15637881001) (lf 1035923580867362862) (lf 999900278654730296) (lf 15637881001)) (node (lf 51132458639373) (lf 1008901980485500974) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129454243913) (lf 1022413882503069718) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13624254603) (lf 3260709) (lf 6789122477532624715798) (lf 13624254603)) (node (lf 131403384938639) (lf 1135026961187028997) (lf 140750776664134) (lf 131403384938639)) (node (lf 132506252353681) (lf 1008923976355545174) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584194637) (lf 1044959919260631078) (lf 7584194637) (lf 7584194637))) (node (node (lf 1237015) (lf 3391835) (lf 8560027928508030550048) (lf 1237015)) (node (lf 11511308765289750265880) (lf 15436513382) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12691900403601495359512) (lf 8855355991966666555450) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9445818464106941382832) (lf 140754334449752) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 2886000675) (lf 3473791) (lf 855774093315112996) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 139653412798566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018337) (lf 9298194966416557129828) (lf 53332690018337) (lf 53332690018337)) (node (lf 113643491687329514818043960) (lf 6493929531958414721038) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 303109) (lf 3227907) (lf 855780690384781332) (lf 303109)) (node (lf 12550758563) (lf 125356406268004) (lf 1153035866164822072) (lf 12550758563)) (node (lf 8707800064226900869260) (lf 8265123225404600696878) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 128108608659625) (lf 1022413882771505178) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 13758505101) (lf 3260721) (lf 7674638250666331865110) (lf 13758505101)) (node (lf 11216124826914795094032) (lf 1144039658604183652) (lf 1153043564893814872) (lf 11216124826914795094032)) (node (lf 14564352197) (lf 1117018063994028132) (lf 14564352197) (lf 14564352197)) (node (lf 16980484269) (lf 1022431476971077688) (lf 16980484269) (lf 16980484269))) (node (node (lf 3825410069) (lf 3375461) (lf 7010591498306157215776) (lf 3825410069)) (node (lf 94905178115550791936065562) (lf 112162668904506) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52233044189259) (lf 9372062984415078187066) (lf 52233044189259) (lf 52233044189259)) (node (lf 2056439) (lf 828739301008375820) (lf 2056439) (lf 2056439))) (node (node (lf 125905692565667) (lf 12483354682) (lf 1153018272770555942) (lf 125905692565667)) (node (lf 98531217821732469624815622) (lf 981883686356729900) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709622460577) (lf 1022408384273760268) (lf 123709622460577) (lf 123709622460577)) (node (lf 9445854497302812360920) (lf 7674638246268285353998) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 598023) (lf 3260685) (lf 104457765879828) (lf 598023)) (node (lf 130304007577765) (lf 139647037456438) (lf 999913472794427452) (lf 130304007577765)) (node (lf 14966907023) (lf 9298239972726016966702) (lf 14966907023) (lf 14966907023)) (node (lf 9150634525732254580904) (lf 87967574491168) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3288473613) (lf 3309885) (lf 855766398747000854) (lf 3288473613)) (node (lf 3959873587) (lf 12081004588) (lf 3959873587) (lf 3959873587)) (node (lf 65427317907479) (lf 1026932871938015286) (lf 65427317907479) (lf 65427317907479)) (node (lf 16040911023) (lf 6644531260) (lf 16040911023) (lf 16040911023))) (node (node (lf 1270064576834265106) (lf 3457387) (lf 1153025968949411872) (lf 1270064576834265106)) (node (lf 34638576148527) (lf 136353133035596) (lf 34638576148527) (lf 34638576148527)) (node (lf 1126021967331868826) (lf 9298239989218691383372) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16712114405) (lf 7674638245168773726220) (lf 16712114405) (lf 16712114405))) (node (node (lf 88858040197222780681601030) (lf 17046741118) (lf 1153035864956862502) (lf 88858040197222780681601030)) (node (lf 7047028805) (lf 8265105209906579554348) (lf 7047028805) (lf 7047028805)) (node (lf 1859747) (lf 1022413881966198798) (lf 1859747) (lf 1859747)) (node (lf 68727329366077) (lf 1153030365788028942) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1384593) (lf 3211543) (lf 114355383959572) (lf 1384593)) (node (lf 91277957943850287122169894) (lf 1135019264605519877) (lf 8191327250706466537534) (lf 91277957943850287122169894)) (node (lf 12396644407632368042000) (lf 1008908583192756282) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2056429) (lf 140754333990944) (lf 2056429) (lf 2056429))) (node (node (lf 1204243) (lf 3211601) (lf 6493974574551758274586) (lf 1204243)) (node (lf 134152768102564) (lf 112161863598126) (lf 134152768102564) (lf 134152768102564)) (node (lf 122609976533143) (lf 1135026961187029046) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303419363537) (lf 1022431477910601798) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1318945) (lf 3424633) (lf 1153040262600785952) (lf 1318945)) (node (lf 17248493745) (lf 138553095848026) (lf 17248493745) (lf 17248493745)) (node (lf 1576329145255452762) (lf 8486529214475047567450) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 8523800631) (lf 1153029266142167052) (lf 8523800631) (lf 8523800631))) (node (node (lf 7046766631) (lf 1026915279751708679) (lf 1153025970023153712) (lf 7046766631)) (node (lf 5167996939) (lf 8855464070661142249516) (lf 5167996939) (lf 5167996939)) (node (lf 57731273252903) (lf 124806381305876) (lf 57731273252903) (lf 57731273252903)) (node (lf 14093884496544902398014) (lf 972859988789870612) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1204359) (lf 141304358904033) (lf 882795691481792532) (lf 1204359)) (node (lf 3959791659) (lf 12080685110) (lf 8191210153817619808312) (lf 3959791659)) (node (lf 100344827939109294114947084) (lf 8264979110216524578862) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642341) (lf 1022421579084578838) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476885643) (lf 3227943) (lf 7969714098252183502870) (lf 11476885643)) (node (lf 8781505959783715651726) (lf 1026943869403299936) (lf 8191327260602071187536) (lf 8781505959783715651726)) (node (lf 6107586627) (lf 1026940573888315482) (lf 6107586627) (lf 6107586627)) (node (lf 7315693613) (lf 1022418282294476848) (lf 7315693613) (lf 7315693613))) (node (node (lf 84023517546404981246148614) (lf 3539291) (lf 7010510433512864399392) (lf 84023517546404981246148614)) (node (lf 16711622837) (lf 17047126142) (lf 16711622837) (lf 16711622837)) (node (lf 16711885015) (lf 8265105217603160948794) (lf 16711885015) (lf 16711885015)) (node (lf 958547) (lf 17181925468) (lf 958547) (lf 958547))) (node (node (lf 12013838499) (lf 9060139013) (lf 1153025969217847332) (lf 12013838499)) (node (lf 11953940561512599404548) (lf 138555109113976) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 53332555735073) (lf 9372063007504822370404) (lf 53332555735073) (lf 53332555735073)) (node (lf 136905775456473) (lf 1153003977508569102) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1613957) (lf 3514795) (lf 972874282441244692) (lf 1613957)) (node (lf 33538124898341) (lf 138550545711109) (lf 140749837140024) (lf 33538124898341)) (node (lf 14027415751) (lf 9150566940944269787182) (lf 14027415751) (lf 14027415751)) (node (lf 136904835915977) (lf 1130517866014703642) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1215980696489771014) (lf 3178809) (lf 828744798835245078) (lf 1215980696489771014)) (node (lf 11879702697) (lf 1117019159478976519) (lf 140753058463836) (lf 11879702697)) (node (lf 16376332498) (lf 1117019163505655910) (lf 16376332498) (lf 16376332498)) (node (lf 7584211047) (lf 1044959920468590648) (lf 7584211047) (lf 7584211047))) (node (node (lf 5973155865) (lf 3359079) (lf 1153022670414479392) (lf 5973155865)) (node (lf 105015911211163) (lf 125356808634426) (lf 105015911211163) (lf 105015911211163)) (node (lf 51133398212635) (lf 9298122895628379537484) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056419) (lf 6124994649384040972300) (lf 2056419) (lf 2056419))) (node (node (lf 125906229469349) (lf 14362402902) (lf 8560118003799113007142) (lf 125906229469349)) (node (lf 14430036163) (lf 1080962878159061036) (lf 14430036163) (lf 14430036163)) (node (lf 1013431976446263456) (lf 124803965485068) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 9445854497302006923448) (lf 7010591488410552565774) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 598041) (lf 3211535) (lf 122052099407892) (lf 598041)) (node (lf 1062946280693907620) (lf 1008908580172857402) (lf 140751984590908) (lf 1062946280693907620)) (node (lf 1071971074081079438) (lf 9372080992216517935150) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 893027) (lf 1130517866417356832) (lf 893027) (lf 893027))) (node (node (lf 5436219409) (lf 3178821) (lf 7674737329858134196246) (lf 5436219409)) (node (lf 12148170915) (lf 117659287601196) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215052822) (lf 1135019264605519926) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1974385) (lf 17180680252) (lf 1974385) (lf 1974385))) (node (node (lf 12550627467) (lf 3441009) (lf 7674737335355692335136) (lf 12550627467)) (node (lf 12819325103) (lf 123159664394326) (lf 12819325103) (lf 12819325103)) (node (lf 53332555817037) (lf 8486484176279750525014) (lf 53332555817037) (lf 53332555817037)) (node (lf 2072821) (lf 7010591487311040937996) (lf 2072821) (lf 2072821))) (node (node (lf 96218610196643) (lf 98967590314028) (lf 1153049059096592422) (lf 96218610196643)) (node (lf 13490512069) (lf 9150548925446248644652) (lf 13490512069) (lf 13490512069)) (node (lf 107598678076773038304280612) (lf 1022421578547707918) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 14020088513050675347516) (lf 1153040261392826382) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1646761) (lf 3326231) (lf 122052099670036) (lf 1646761)) (node (lf 105015240155307) (lf 1008923973335646294) (lf 1153043563148984382) (lf 105015240155307)) (node (lf 101553901350691461164236816) (lf 1135009372759359546) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056431) (lf 124805576359972) (lf 2056431) (lf 2056431))) (node (node (lf 3422773267) (lf 3162451) (lf 7674638252865355120666) (lf 3422773267)) (node (lf 34638441930775) (lf 126455514972206) (lf 34638441930775) (lf 34638441930775)) (node (lf 8191327264458147414166) (lf 1144037459110920246) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132507057856721) (lf 140752723689542) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 158336117121040) (lf 3219847) (lf 8560289137286418513952) (lf 158336117121040)) (node (lf 140750240546992) (lf 131956428636256) (lf 140750240546992) (lf 140750240546992)) (node (lf 140202833862871) (lf 9298194960918998990938) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114800375) (lf 1153043559793541132) (lf 17114800375) (lf 17114800375))) (node (node (lf 3825606697) (lf 1135001672419213317) (lf 936845485690978352) (lf 3825606697)) (node (lf 14698520779) (lf 98967723884590) (lf 14698520779) (lf 14698520779)) (node (lf 131407277777063) (lf 138001460477972) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304358953151) (lf 140747554865172) (lf 141304358953151) (lf 141304358953151)))))) (node (node (node (node (node (lf 155655) (lf 140203773386943) (lf 738678302235164692) (lf 155655)) (node (lf 12416524455) (lf 98967724548142) (lf 999895880608481328) (lf 12416524455)) (node (lf 14698504387) (lf 1026919682764734510) (lf 14698504387) (lf 14698504387)) (node (lf 8781695141208057757862) (lf 124809468690452) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1812062219) (lf 3277089) (lf 140753058463764) (lf 1812062219)) (node (lf 105015240155279) (lf 1135024762902249558) (lf 1153049061109858372) (lf 105015240155279)) (node (lf 16175079633) (lf 1026932877306921036) (lf 16175079633) (lf 16175079633)) (node (lf 2056395) (lf 1022413883576811558) (lf 2056395) (lf 2056395))) (node (node (lf 12013756563) (lf 3178841) (lf 1153025968546758682) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 1474614) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 1117019159478976566) (lf 1777753) (lf 1777753)) (node (lf 141303419314353) (lf 1022439175163199568) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1319057) (lf 3473789) (lf 7010555471708161441828) (lf 1319057)) (node (lf 4765294659) (lf 131956697071716) (lf 4765294659) (lf 4765294659)) (node (lf 17114587351) (lf 8486529217773582450784) (lf 17114587351) (lf 17114587351)) (node (lf 16577781975) (lf 882783596853755918) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597579) (lf 17249050849) (lf 828753594659684372) (lf 1597579)) (node (lf 11745468587) (lf 112162266251271) (lf 8191237175415384080440) (lf 11745468587)) (node (lf 112713566560397) (lf 8412634127599762243630) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642281) (lf 124804636835862) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9887797105876965343236) (lf 3408175) (lf 747680005542428694) (lf 9887797105876965343236)) (node (lf 26941189365777) (lf 1135030260460388448) (lf 140751447752784) (lf 26941189365777)) (node (lf 1728707) (lf 1026943872423198816) (lf 1728707) (lf 1728707)) (node (lf 16980517101) (lf 1022439173015715888) (lf 16980517101) (lf 16980517101))) (node (node (lf 117657878806662) (lf 3277151) (lf 792721499374354464) (lf 117657878806662)) (node (lf 1116994424494424216) (lf 15033172022) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 16711950553) (lf 8855446063959214129210) (lf 16711950553) (lf 16711950553)) (node (lf 679987) (lf 140754334580840) (lf 679987) (lf 679987))) (node (node (lf 1351717) (lf 1474695) (lf 1044925280483508260) (lf 1351717)) (node (lf 13758963909) (lf 8043564137036567134252) (lf 13758963909) (lf 13758963909)) (node (lf 12986944728738332016672) (lf 16845135932) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 136905641238745) (lf 8560009904213916385294) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 581639) (lf 3227913) (lf 101159096746004) (lf 581639)) (node (lf 33538124849165) (lf 139650057429118) (lf 999903577189630012) (lf 33538124849165)) (node (lf 14027382927) (lf 9371954891426951331886) (lf 14027382927) (lf 14027382927)) (node (lf 136904835899593) (lf 140754333941786) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 783705509597364358) (lf 3359035) (lf 8560117995003019984918) (lf 783705509597364358)) (node (lf 11879686289) (lf 1144046255673950320) (lf 11879686289) (lf 11879686289)) (node (lf 48934106587207) (lf 1135043457619820664) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523735087) (lf 107758783856700) (lf 8523735087) (lf 8523735087))) (node (node (lf 14563942553) (lf 3178857) (lf 999887084515196960) (lf 14563942553)) (node (lf 1126002723126591642) (lf 139650460008506) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 104576584825608357357961242) (lf 8855446073854818779212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1728691) (lf 7010501415318493364236) (lf 1728691) (lf 1728691))) (node (node (lf 8412526040113556504708) (lf 15436144742) (lf 855775194840023078) (lf 8412526040113556504708)) (node (lf 1646665) (lf 7896125292435443646508) (lf 1646665) (lf 1646665)) (node (lf 827491) (lf 1044959917515800588) (lf 827491) (lf 827491)) (node (lf 1007675) (lf 855761998687207438) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1253511) (lf 3178773) (lf 1044939574134423572) (lf 1253511)) (node (lf 1433647) (lf 963882479503720524) (lf 140753058463804) (lf 1433647)) (node (lf 62127843418185) (lf 123157382692918) (lf 62127843418185) (lf 62127843418185)) (node (lf 909355) (lf 1022439171941974048) (lf 909355) (lf 909355))) (node (node (lf 10805715085) (lf 3342661) (lf 8560262110191096102934) (lf 10805715085)) (node (lf 101716973740197) (lf 131952938975276) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653084887) (lf 1080981565829988406) (lf 135804653084887) (lf 135804653084887)) (node (lf 13577312605488510992464) (lf 1130517868430622782) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805797005) (lf 3424627) (lf 936836689597956128) (lf 10805797005)) (node (lf 12819308721) (lf 138552827412566) (lf 12819308721) (lf 12819308721)) (node (lf 1567320846287716428) (lf 8855473100950141190230) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 2023543) (lf 1153022669072302092) (lf 2023543) (lf 2023543))) (node (node (lf 1035920284480454790) (lf 918828891043889196) (lf 1153022671488221232) (lf 1035920284480454790)) (node (lf 14564270277) (lf 8855419034664868462636) (lf 14564270277) (lf 14564270277)) (node (lf 128108474179749) (lf 1044959917650018318) (lf 128108474179749) (lf 128108474179749)) (node (lf 1153060609606975724) (lf 720658405899026452) (lf 1153060609606975724) (lf 1153060609606975724))))) (node (node (node (node (lf 548875) (lf 9445881521099197104318) (lf 882793492458504212) (lf 548875)) (node (lf 15637749925) (lf 981880385338818606) (lf 1153049059767681072) (lf 15637749925)) (node (lf 51132727140421) (lf 1135006073821823022) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129454243941) (lf 17181728788) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9597722763) (lf 3178789) (lf 6051252714582900473878) (lf 9597722763)) (node (lf 105015105904783) (lf 1035947770123173978) (lf 1153035867104346182) (lf 105015105904783)) (node (lf 132506252353741) (lf 1135019268364009548) (lf 132506252353741) (lf 132506252353741)) (node (lf 1941613) (lf 1022425978204897318) (lf 1941613) (lf 1941613))) (node (node (lf 1243006692703223812) (lf 3293529) (lf 1153049058291286042) (lf 1243006692703223812)) (node (lf 66524279136281) (lf 14631207002) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526963769417) (lf 1135043453861691446) (lf 66526963769417) (lf 66526963769417)) (node (lf 9445818464107210014896) (lf 140754334384208) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 15100813457) (lf 3383707) (lf 828752497564123172) (lf 15100813457)) (node (lf 13356277955) (lf 131956831289446) (lf 13356277955) (lf 13356277955)) (node (lf 53332690051153) (lf 9298194964217533874272) (lf 53332690051153) (lf 53332690051153)) (node (lf 13872496543863466164312) (lf 140747017977870) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 7158066364012550996100) (lf 9482770506747171700960) (lf 140748628738068) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 125356405981189) (lf 936849883737489464) (lf 11745452195)) (node (lf 130305886822541) (lf 8043744282121173909550) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789404901) (lf 140752723296278) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11610988683) (lf 3178801) (lf 8560036930209727168534) (lf 11610988683)) (node (lf 62125695672337) (lf 1080989263955099748) (lf 999917870841036888) (lf 62125695672337)) (node (lf 14430134419) (lf 1144037462735044704) (lf 14430134419) (lf 14430134419)) (node (lf 15906676941) (lf 140754334122032) (lf 15906676941) (lf 15906676941))) (node (node (lf 3825410071) (lf 3473761) (lf 8191147090228696973344) (lf 3825410071)) (node (lf 94905178124558541550665770) (lf 16643981366) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136904298930377) (lf 9371972912422530613306) (lf 136904298930377) (lf 136904298930377)) (node (lf 2007267) (lf 1152999579327774732) (lf 2007267) (lf 2007267))) (node (node (lf 10773348923201055662084) (lf 12482723845) (lf 792724800056721446) (lf 10773348923201055662084)) (node (lf 1630279) (lf 98967589666860) (lf 1630279) (lf 1630279)) (node (lf 123710025113761) (lf 1022401787203895308) (lf 123710025113761) (lf 123710025113761)) (node (lf 141303956185273) (lf 747675609643401230) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1630343) (lf 3178765) (lf 999900278654697492) (lf 1630343)) (node (lf 97318390292621) (lf 131950455947318) (lf 140750776483900) (lf 97318390292621)) (node (lf 14966939847) (lf 8855473078959908634670) (lf 14966939847) (lf 14966939847)) (node (lf 9150666052579048063176) (lf 1022413883174158368) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3288473615) (lf 3522875) (lf 999881586957058070) (lf 3288473615)) (node (lf 16174686353) (lf 1144050653854679160) (lf 16174686353) (lf 16174686353)) (node (lf 48934106488855) (lf 1080966172666970166) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194287) (lf 138002668585020) (lf 16175194287) (lf 16175194287))) (node (node (lf 50031738707987) (lf 3342697) (lf 855771896305139744) (lf 50031738707987)) (node (lf 173731159187514) (lf 125358016593996) (lf 173731159187514) (lf 173731159187514)) (node (lf 122610245066907) (lf 9150611993433217990732) (lf 122610245066907) (lf 122610245066907)) (node (lf 8121131109) (lf 1153012773467504652) (lf 8121131109) (lf 8121131109))) (node (node (lf 30239724199971) (lf 16912449543) (lf 8560181054193896308774) (lf 30239724199971)) (node (lf 7047028807) (lf 8855355984270085161004) (lf 7047028807) (lf 7047028807)) (node (lf 1876195) (lf 1022405085873045518) (lf 1876195) (lf 1876195)) (node (lf 2056379) (lf 1153025967741452302) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1384581) (lf 3293461) (lf 140750642249748) (lf 1384581)) (node (lf 26941189316623) (lf 1035940073541779532) (lf 8560226103384309628990) (lf 26941189316623)) (node (lf 62128917192777) (lf 918836590645182522) (lf 62128917192777) (lf 62128917192777)) (node (lf 109412288176133264657432618) (lf 140748226584608) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14027071633) (lf 3293511) (lf 8560289131788860375062) (lf 14027071633)) (node (lf 134152768102578) (lf 12081020974) (lf 134152768102578) (lf 134152768102578)) (node (lf 135804250415255) (lf 1026940568519524406) (lf 135804250415255) (lf 135804250415255)) (node (lf 13577312604388730732592) (lf 1044959920871243838) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10738679948) (lf 3252619) (lf 972865486616985632) (lf 10738679948)) (node (lf 17248542897) (lf 126458467762266) (lf 17248542897) (lf 17248542897)) (node (lf 69825498701915) (lf 8412724223781565628506) (lf 69825498701915) (lf 69825498701915)) (node (lf 8121147447) (lf 999876089398919180) (lf 8121147447) (lf 8121147447))) (node (node (lf 2751782949) (lf 1008900883457245228) (lf 140749300006960) (lf 2751782949)) (node (lf 15638143177) (lf 8486511174787770613804) (lf 15638143177) (lf 15638143177)) (node (lf 9003056068993060733092) (lf 124805307432980) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 2089087) (lf 82467398795284) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1204357) (lf 141304358969585) (lf 140748226035732) (lf 1204357)) (node (lf 8560118009301034123428) (lf 1080959577141149742) (lf 140749836877880) (lf 8560118009301034123428)) (node (lf 100344827939109294114947140) (lf 1116988373153005614) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454243881) (lf 1022418280549646358) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10403045515) (lf 3309861) (lf 7010483406417541988374) (lf 10403045515)) (node (lf 7010555477762724118670) (lf 1135026961791287386) (lf 1153043563685855302) (lf 7010555477762724118670)) (node (lf 8855446076609772716176) (lf 1135024765922148438) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7584194605) (lf 140748629237798) (lf 7584194605) (lf 7584194605))) (node (node (lf 47832447000599) (lf 3440987) (lf 1153011675298037792) (lf 47832447000599)) (node (lf 1405189058262794264) (lf 16107602032) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 12691900407449987383320) (lf 9298077849736501100602) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 9445818463007429755056) (lf 124809468690524) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 87650737709102135901454371) (lf 3506559) (lf 936838887815741476) (lf 87650737709102135901454371)) (node (lf 1613893) (lf 136355548954736) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 9371981942711529554020) (lf 53332689952801) (lf 53332689952801)) (node (lf 13872496543862660726840) (lf 7674521152677973508110) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 565253) (lf 3260675) (lf 882802288551657492) (lf 565253)) (node (lf 12550758539) (lf 126455917879398) (lf 1153040264211398712) (lf 12550758539)) (node (lf 1062963875027697804) (lf 8412697177994545545262) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 136905372803303) (lf 84669039607834) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13758734477) (lf 3309873) (lf 792716003963699222) (lf 13758734477)) (node (lf 11216124826914660876304) (lf 1144039658738401380) (lf 1153049062452035672) (lf 11216124826914660876304)) (node (lf 16443449541) (lf 1135032462503542884) (lf 16443449541) (lf 16443449541)) (node (lf 15906480301) (lf 1130517868027969592) (lf 15906480301) (lf 15906480301))) (node (node (lf 5972893717) (lf 3391845) (lf 7231952427191074488352) (lf 5972893717)) (node (lf 94905178124557991190806554) (lf 117660227125306) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52233044189211) (lf 9372080998813587701818) (lf 52233044189211) (lf 52233044189211)) (node (lf 2023651) (lf 936825693675880460) (lf 2023651) (lf 2023651))) (node (node (lf 125906229436579) (lf 13691314252) (lf 828753594928267302) (lf 125906229436579)) (node (lf 12027736550504451858438) (lf 1008905284121002028) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 141302345441441) (lf 1022413881831981068) (lf 141302345441441) (lf 141302345441441)) (node (lf 9445854497302812360888) (lf 792711605917188110) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 204817) (lf 3293453) (lf 107756703416340) (lf 204817)) (node (lf 130304007577741) (lf 918836587625283642) (lf 140751447654460) (lf 130304007577741)) (node (lf 16040845455) (lf 9372026949020989390894) (lf 16040845455) (lf 16040845455)) (node (lf 9150666052579047833768) (lf 1022421579755667488) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5435957261) (lf 3326269) (lf 8560145016600784257046) (lf 5435957261)) (node (lf 3959840803) (lf 11543167020) (lf 3959840803) (lf 3959840803)) (node (lf 103367511432038939215151174) (lf 1035940071326974006) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089199) (lf 122052435230780) (lf 2089199) (lf 2089199))) (node (node (lf 1270064576834265098) (lf 3285391) (lf 7674728328156437577760) (lf 1270064576834265098)) (node (lf 69823216705591) (lf 138552156323916) (lf 69823216705591) (lf 69823216705591)) (node (lf 1126021967331803290) (lf 9372026965513663807564) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2040053) (lf 8191147079233580695564) (lf 2040053) (lf 2040053))) (node (node (lf 88859811084653856798556166) (lf 17046757502) (lf 1153040263003439142) (lf 88859811084653856798556166)) (node (lf 5973352521) (lf 8412679162496524402732) (lf 5973352521) (lf 5973352521)) (node (lf 1876069) (lf 1022418280012775438) (lf 1876069) (lf 1876069)) (node (lf 68727329235005) (lf 8191291195521168441358) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1646737) (lf 3227927) (lf 999913472794427412) (lf 1646737)) (node (lf 91277957943850287122169870) (lf 1135019265209892940) (lf 1153040264614051902) (lf 91277957943850287122169870)) (node (lf 12396716465226405969936) (lf 1026922981702271034) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1941707) (lf 1022408385884373028) (lf 1941707) (lf 1941707))) (node (node (lf 1543675923) (lf 3244369) (lf 1153009475872096282) (lf 1543675923)) (node (lf 31339772796967) (lf 117659421818926) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804653068439) (lf 1026943867054456886) (lf 135804653068439) (lf 135804653068439)) (node (lf 141303419363505) (lf 124807858061382) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 158331889188880) (lf 3449251) (lf 999887084515459104) (lf 158331889188880)) (node (lf 17248493729) (lf 139652607492186) (lf 17248493729) (lf 17248493729)) (node (lf 15101321435) (lf 8855464095949909688410) (lf 15101321435) (lf 15101321435)) (node (lf 7986798679) (lf 1153035863212032012) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288670245) (lf 1026915282100977708) (lf 1153029268558086192) (lf 3288670245)) (node (lf 6107521091) (lf 9298185928430976794668) (lf 6107521091) (lf 6107521091)) (node (lf 108203214782563847118798918) (lf 124806918242324) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 14093884496544365527102) (lf 82469546278932) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1335431) (lf 17249067249) (lf 936838887815544852) (lf 1335431)) (node (lf 3959808043) (lf 102266662068282) (lf 8560145035292481929272) (lf 3959808043)) (node (lf 100344827939107644646129676) (lf 9297996778346138517550) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129454227529) (lf 1130507970141470742) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13624369291) (lf 3260711) (lf 720658409925640214) (lf 13624369291)) (node (lf 8781505959783715618958) (lf 1035951068658057312) (lf 8560262142076933308496) (lf 8781505959783715618958)) (node (lf 6107586579) (lf 1035947773143072858) (lf 6107586579) (lf 6107586579)) (node (lf 8389501005) (lf 96763667513392) (lf 8389501005) (lf 8389501005))) (node (node (lf 10256777044238889312262) (lf 3195229) (lf 7674593220167616217120) (lf 10256777044238889312262)) (node (lf 136901614280873) (lf 12482723894) (lf 136901614280873) (lf 136901614280873)) (node (lf 14564384921) (lf 9298122885732774887482) (lf 14564384921) (lf 14564384921)) (node (lf 958515) (lf 1044959923018727518) (lf 958515) (lf 958515))) (node (node (lf 11476983971) (lf 117656804573189) (lf 1153030367264423972) (lf 11476983971)) (node (lf 11953940561512800755716) (lf 139654620758136) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 53332287299617) (lf 9372026979807314968678) (lf 53332287299617) (lf 53332287299617)) (node (lf 136905775456441) (lf 1153006176531857422) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1105927) (lf 3547567) (lf 96763197653012) (lf 1105927)) (node (lf 33538124898317) (lf 138550545784956) (lf 8560289150480558047288) (lf 33538124898317)) (node (lf 14966989003) (lf 9298140893534214635566) (lf 14966989003) (lf 14966989003)) (node (lf 136904835915945) (lf 1130522264061280282) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9961448974183116652550) (lf 3211577) (lf 7010591492808599076886) (lf 9961448974183116652550)) (node (lf 11879702673) (lf 1117019160485757030) (lf 1153049062854688862) (lf 11879702673)) (node (lf 134154915823812) (lf 1144040761269928038) (lf 134154915823812) (lf 134154915823812)) (node (lf 8523751535) (lf 140752723574840) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805780631) (lf 3408231) (lf 855771894291857440) (lf 10805780631)) (node (lf 102816351084699) (lf 126456320278586) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909905995) (lf 8412697194487219961932) (lf 52232909905995) (lf 52232909905995)) (node (lf 2056403) (lf 6493929530858903093260) (lf 2056403) (lf 2056403))) (node (node (lf 125906229502117) (lf 14630838362) (lf 1153022670817132582) (lf 125906229502117)) (node (lf 15503777987) (lf 1116991675178090540) (lf 15503777987) (lf 15503777987)) (node (lf 1153045214564909216) (lf 1022421578413490188) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 9445854496202495295672) (lf 7674674275065304383502) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 598057) (lf 3244303) (lf 127550328635412) (lf 598057)) (node (lf 8707655931444491223180) (lf 1026922978548154426) (lf 122052099670076) (lf 8707655931444491223180)) (node (lf 1071978771065159822) (lf 102266661453878) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 893003) (lf 1022435873407041568) (lf 893003) (lf 893003))) (node (node (lf 9731956877) (lf 3195205) (lf 8560181045397803286550) (lf 9731956877)) (node (lf 12148170899) (lf 119858310889516) (lf 12148170899) (lf 12148170899)) (node (lf 122610110882003) (lf 1144026463994478646) (lf 122610110882003) (lf 122610110882003)) (node (lf 62129856913489) (lf 17181728828) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14698111115) (lf 3457393) (lf 891800693324169248) (lf 14698111115)) (node (lf 17114325179) (lf 125358687682646) (lf 17114325179) (lf 17114325179)) (node (lf 68725987057755) (lf 8855419057754612645974) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980549813) (lf 7231952416195958210572) (lf 16980549813) (lf 16980549813))) (node (node (lf 127004935774371) (lf 98967589584903) (lf 7674674293757002055728) (lf 127004935774371)) (node (lf 14027399367) (lf 9298122878036193493036) (lf 14027399367) (lf 14027399367)) (node (lf 107598678058756990325784612) (lf 1022425976594284558) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 14020088513050675216444) (lf 999877188910809102) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 7379454317793767374980) (lf 3162395) (lf 127550328897556) (lf 7379454317793767374980)) (node (lf 97318524510351) (lf 1026938369496236037) (lf 1153049060707205182) (lf 97318524510351)) (node (lf 15101206733) (lf 1144016572014116922) (lf 15101206733) (lf 15101206733)) (node (lf 1958091) (lf 1022439172210409508) (lf 1958091) (lf 1958091))) (node (node (lf 5570256915) (lf 3277139) (lf 1153018271965249562) (lf 5570256915)) (node (lf 31339772698647) (lf 131953073193006) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 1035953265466703926) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507057856689) (lf 140754334302278) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1297089471455625232) (lf 3375485) (lf 1153043561135718432) (lf 1297089471455625232)) (node (lf 140750240546976) (lf 136354475212896) (lf 140750240546976) (lf 140750240546976)) (node (lf 17114603743) (lf 9298239996915272777818) (lf 17114603743) (lf 17114603743)) (node (lf 16712130791) (lf 1153049057351761932) (lf 16712130791) (lf 16712130791))) (node (node (lf 7046832169) (lf 1135001672419213319) (lf 8191291214212866113584) (lf 7046832169)) (node (lf 13758980235) (lf 837768498414829614) (lf 13758980235) (lf 13758980235)) (node (lf 128108608413863) (lf 124807857881108) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304358887647) (lf 792718200033984532) (lf 141304358887647) (lf 141304358887647)))))))
set_option maxRecDepth 524288 in
private def p39574 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x156434684b3096208b4a11c229005d508617182e107f5507e46788db123950763e587830da2202a9f5c7c706ae24c29cac21d044606a29b9c7c926e525469f5880a920725dc481466f8cde1b9c9ca8950a8370524108941981e201faa0bc8db119d505615c8298a8270ae414e541192c2250a9bcc7c706ae4de24c6c3c30c051fce4c688c70f861fcc391832ea81f12942a9540da61a25faa05c7391021502624d856d0a894f5640a93d4a80f05841a254058ee21b0c3f854038d061d0c2ac540188061a32982c91526094ffe1d0802ea7fb1b6c34647e78d4e20943f353fb890211729d3c3f908614b7e1f4807ea5830ff496f43478f9e4b041a392c305c20b8c9d3487f92f621fa9fcc88727ef17f403052c18f9e1a2c11a823725814fd644288c192de23029f9c20f0cad231649488c489b3126c26c53f18a3216fa9f7c6a90e194fb635f8912a7d71cec1a053e98d7e1fc29f3c6cf0e2525564aa866ea7cb1b2c40453e38d56100c9de53a58f0a20224c0c7cf0e8e0b8417193a50ab520ee41d8980a7271f141f9869f27252106420897f0fb90d163e7823106ba0d129f0c2310d194f7e1d5843092271f1448a891326094f7623f85bca7774eec48153db8e661d1c25e53d78d6e4f5a9ecc22b27af02dc130491392261fc4420871912fe1f6a9cec98f12254c163e285490a8e19949ce41638f9e058c204930527ad1fde3e187f6a7af1f3c11b8163068d4f563e793d0a7a71b3438653d18eba1fa23f6c7cf0fd94f3e365880ea79b1b349a249318eea1fd248ac7c1131a2644420883b12fe24549e6483d907a24c29e6c5490a8e197c38e87daa797040409353c98d7e1dd43f853c78eba12f29e2c2a306f54ec635093b10fe14f0e25384a9005d140e3e7834689fb140c39c84fca7831b1c3e1877506b61fca9dfc7cf06894ef6366868ca77725dc4c953b9880a100401753b78f861f6c45693b58f861dc436187f28bf717242fd53b38ba21b4c1e187870c154ec645687e0a75f082410185eca6eb1a0c104820326e94eb62e885d503c9254e96787f0914f19bc13a89531306229a48dc83d12354eae294807ea753260c48a53a788124e96203802e87f70ffc1fd802ea60f4c1c48a53a38d6a09729d0c60f0bf14e7e4a08992a73b1c843f8539b8ba6175401748f392c223ca3f5c6b30fd54e66374895b9302260c4ad5397a59225629cac98f12b14e4e4c8883b122a2634420897f0ac21f6c38e8544a7231afc9c7c7c30fe54dd633b9374a71b1ac412e538b817611729c4c5cf0d624d12456d36f131920fe41f88aca70f22a44a0c97712814e1610d82a904e94e0e340867d06814b36966866ea7031fe49b5d36b04e94dfe337891912c225529bec2c904b94dee05b8262a6f30b541975377843e0b5419b53758ec217b23f8c7c30fe14dce3ae87e4a6e3244c9b7c98f12fd4db64b088aaa6d722ac4b08994a6d3078c36a81e6a6cf01340f186d5263d4d9618a8061118617f64ab8848850b01342fe828503c94d8e01e8095084e02e217ac03b040606640e242eb85d61ccc17a5361809a081414081e2821b04cc07c810d02f64d7e434815792fa220a0aac157001605529aec0d302ed4d6e16d8340a6b31cec3a384fa89bf137c2738748a6af4d5c892820122614d5e0fe81ff22754d569aa917307b245929aac3db07ae45aa9a9c5ff07c64cc29a8c19903854d3e3b282eea6934d248ac83d122d54d3635786a90ca54d2e72c83cb1cb54d261ec83d522ad4d1e2279347078a110c1c78430a68f0f741ef8430a68b1f3c115868ca68705241f79336a6831b4c1fc868ca67f003c0008398a67b07c40ff9120a67700e412c842d01714cc60269330a67307fc0fd9110a66f0134103807ea66b07f4188533387fa1a32991c1f7001a000412081a926460ac2998c1e7005a0f12997c04f07c601fa996d1810dca45b2995d17d10064602994c36b06ce44ca809d0171006404a993c5d10f961e0c3a4512986d60dd4894532586d20dcc1bb91f4a64722c4448c97d11214c7e101931ea6430da41bb91caa63f01340cc81e6a63b0a0498dc04d040a07a2474c97b11d14c663e5877d262f1b641b0880aa62b1f24356875b0fcd4c4e191832500fd4c461f6807ea61f149c2df52eb894a1f342bb92eaa61b263c463530b8f860b543ba833725ce1fca984d2f50b414c1e41d8990a60b1d1c2ad46518ca2156a981c7c306b21b1c10f87f725ce0cca980c2db05e54bfe35a92e0a5fb173c2f547ed86860d1439986790fd94bee0a6816ca5f31f341fe8558a5a71f3496952f787ce1ed297ad2c912554bce3a987c910461fa2978c3a3005d4bbe0c181b900fd4bb63e684ab0b024bae2018552a5d31f3425585810806156a971c1bf25bb173c1d585f091931f0c971884112fe4b74464883b13221fd43fb87190cb61f7296ec3310e3e4b72973c99125cb260c46452e38f86231c4c683310e461fd2970c7c90fd94b7e2528558a5bb0ccc33087dca5b71f3c1a052d98f86244c48a8841107625fc4c887db0cb61fc296bc60d0f214b563e187f5132220ec48a83f30d464b443928544a5a7100c255855aa5a31f0c363821b0fe64b3e3378991259b260c4a952cb85c2079a964c98f13194b1e18e82eea58b1d743f652c38ab21d1c1a352c18ab2194625884b3005d193e327807d0ca1) (ReplayFast.packedGroup 6 0x17be2e785ee8c13174430446078ba2181a302c5d10c09180e2e88602838300ec0e041c9807607220e2c03b0389071e01d81c6875b00f41d643438f9e0d0a2f8c5cf0be11f963e487e4a5831f34960434180760d0277fc6a51dfd500e3e69402a75b01349d6531990364c62a53c24504823d32418c831002552963be94a38eae1edaa50c0d901ba44e2a4fc0c70132026e04d868ca93b477437291d4a92f483c902878d23cd52461e285d307261d22256c685046e08d43a484ad095e00baa47d14924ae167c92e547f8d0a1a0c050939aa8fb05cc0b68091017150e636185f8a86b0124026829aa5ef1d5432087b4a5972e042b78b74931b1e0436685d10c6e2632689c04f09f931462ea8685038a097a546c75728690b2e1658062948b1dc43b98d68947f3f3c13791ca8bd71d5497b85ea946f1e043ab851d0f7128c636386c318a1287601384051a251efe25184be8f7b1ef439587be93630f841f3839492871b34466c3f908bd1cf63ab84a50e910d06034801f038901be36684810e25018e3668a8c80331cf4037803b00c628fc00c93650c6e0d04466947d2871233601d947d119921063e08840919b1cf400c8a3f007a3bfc4668a3100de4d9431b806306824c644d88a45143a0d5c4a14a1fa80a280e964893492871a843a88a1f043a291451b86c30fe5233600c947f13b90d0616086cf04620d7414c92cb0681006601d947d003122ae2e486c50ef2527a00cc73d147e524401e8eff28720064a4c8a031462287c52286990ea2087c1ac949c803328fca4894390f8200f477f8063003201bc1a98a1d03c6523c5018a31143e28dc2e3821f05aa0cbc0e987790d8a23344b088ab12861b3413a94970bf1527e0e985f8a87300e401d94812872287aa4ec6c70fe71f043f95491a92226929c3d38704e9526e3a886990fbb1f043ee548f8ba2523aa4cc77d28e1525e30682a30e1d525629384baa9270c2c175549180761d6498047df8f821f7aa47c6370efe50f2a46c2a304e9522e36684870e254dbe364870e8fe71f749b787f2a91315cc3f848c7807205ca420c841118d13862708748a90f1a2c21c548585ca1d22a41c7c7043e0d54197548185920992a3fc03900760aec113825e947f00ec51f947d863a0baaa3dc6810e2551e69b688cc92cf25dc24c8966a8ef07bc74a546580c2519405554718d96202aa2dc6cd090e1c32a23c6cd0e1d50f63648604a763129426053658d9e0b043874eff8b9e1d5432085ea9277258449d4ef38abe3bca39ec73d007a1cfc39684c09de715bc9d8485b808225ec42d80bc9c231b0c2fb4ab7946a11ea52fc8f912ae221a423c96f108e018251ac8fb02f22364444490b88f62adc030473d8e5a1cd4a1e8a5f0c9a19f4a2d8713146a511ca3886370bae1d0439e86890dba1e2c7878e7501b6242c3d982cf00fe148c0a18e1100663bcc77f83cb05de0b2416081c926ca4c6c0d2543180c250c40d45475927225dc4c24ef39c2200cc06d83c5005a0e3c77983d105824d9671880431d8204e40f28e9b05fe07cc9b2490b9e1e1cb439a94711cea036c3c58f1507ae04ec2cf847b11ee25bc4858516a8e7050403f5471a88651043dc546f920e21ce4bd8872a8db504448c5441828a51024b2c98312ca1ca2a35ce3105fe3a6aa2dca5f287a122c39a872d28b61ee4384946b262521264248060a897512c43b546b9e2a3abc39f87350d1219f40258049009a013c7188deb1d360a6c77f850104de133c5055469921221a64be8868a8cf0f4c28b5465a88a2112a31c90b12de51864428180a8b7122ca2d545f916e24a4431545b8f661c24326852d28b601faa2ec5610abe29b2a2dc67d00921a24026829b00963b047578e311bd63a6c17f826f1411516607b811aa8af050c090485182ee055e0ab88509a270f142314cd1892a01fa60fc35b183d30666688c191a2551564c988b992ee22e2a29c97712cf259c394545192de242aa27c881289b25ec42d544b92de2212a24c3551a25511e343867d287551164be8850a887051ca20c0ed00fd50fe1ab8c1986b23062a1dc0491e4f013c22e4a5f946a50f433e870f0e1a297c01d803d1e4e3a142ec8ef2a8730d2c4ee4a5f81e21cb439a87b7042250e439e867d00fe4cdc0278605063a28e47938e9b0bea3bfa51ad43d0e7a1cd433e872d287628d4320870f0e1a17ac3db85ed042203c401e807f003e084418e82c9038128d6a1e867d14be28d4108864d0e1d50f639a867d0e5a192c38683eb0f6928d652f943b0d121f3c770831d146a31daa19c0ef00fd297ea1d87350e5a1edc326864b14bd29860ba838294bf3b84a1f867d0f9e298452f9433287a01faa1fc7410d121cb41778a34a87b1c4c0778382946b28d465b8a31069601fca158bb901660982a1dc7410e6a1f3c39694390c823b8419287b9028e0bbc65b8c7707060d2c1648bb8a8731cd439687b502921edaa1bc85112fa21d2a1ac52d0f712a36245871295172a34545807e95372a6c54e807ea867298452f942aa863224442248499092043c4ab886c8bfb01842fe890c956f211c4b788f6912725bc4494ab5956a2adc03f542f81ca01faa16c14900fd50ae16782cd00fd50a6367829ca58b1f2496244c383ee06a225dc4bb0e62130aa13c7cd0dae100c40887390aa5502e3e685570aaa19fca055425a806)) (q (ReplayFast.packedGroup 6 0x1dc1d655738eca12f2ab8c761075955be25184bcaadb0e8425c556b8dae2042ab4c073092d559e16d82eeaacb100c2a95563827e0482ab0c3611021557e4348842aabb06fcaadc6b10be155661af9542aaaf0ff4a9755558cc21782aa9c4c1028e0f9c298555184564b6aaa7c2db0e91553618c807eaa97246c4cb87f4aa931da43a6952caa8f264441d87daaa8b1a643a887daaa8708ac9ad5541846a54fe11b93c2aa7b06cc12e553b8f0e0f0c251851909f554e631f87b6aa6f0f0c22c55358c625162a99c7830da22022a98c35d29c554be35b80b7086d54b696c85450cbe19943ed88ad0fe154ae3ed95298cb61fc2a93d2c90a8a19943f855258c1a548e283878eaa43129425c551f915a1f72a8ec6d50c05546e0ce81c0868f05841a35519894a545e1d584c0a7ff0b749ff84c0aa2b1b443c183e107de180aa89c6d10f06182c301951184121962a87c20903c554369d48544aa170e644738060aa13314422e55078f1e54164998970aa0745d48b184cf214517ae32385eaaa03062c2e254ff86160bb2a7ec91b11f953ee04b80c6a9f31d5c29587b8a9ef20ec4b954f5820253ce0a08120a9e3085432954ef8e9e18443c854ed8456140aa75c29d053e08bc0f354598d5e5162a74c845116e0ad2a73d0d9099e49daa72d3710fc5538e11892daa9c312941d584b8a9bf20cc42e54dd8ec24bf2a6dc47f29b30fe49efc6af27bd535e29387bca9ab0afc15e807ea9a70ff42a954d18806503aa67c55d07e62582a66c6d92749532e2ae94b2a9930d84a63c6d9101d53162b194c38d3e1f6aa32c6af28c953063c29316a97f1d34a5ec69f0ac252d4a5dd3710fb552e628592b4a96f139429854b589361584a59c3f30a8952c636b857f101152be3c28587268d52b610581c8a957084c32942c7858e0b0c03f549f82020482a40c3f30a9151963b0945987564bf2a20c845116e0adaa1cc69f0ac64edaa12c4fd09f612bc09054098d321f8a9cac50b0f1d4e1610f8336a703084c32b537b8efa4d1a22dc67f08b5475e8eb85f525214dde1c783c4a68f1b5c4045329a59a24fa985c6110f1d4b0e4188836a25300c4a324ef38f9a5092708c7c327013146024949e943b173c628498f803628724c1c7c11de519463e686508bd7173c2f549518f9625424bec04f268d25ee3e792c292ef0d5c98549758b9250e239ec7cd0e7925be021945892db1724708496b8d5652024b4c2112881258e01a939492c31f14a0444c3806a130a4afc6c12709255e35b937a92ab0d549bb49318f8624c24a5c377225124f61b4932886671f1c19945db8b8e176a2fbc5c90bed06ae01a81aa835b00d40d641a9806a06a21cec03707390e6601b8398873700dc1cd40a9806202a2052c0310149029e01880a6815700c4055411d8086047208dc0430235047e021811e8233010c08c40bf808202fa05ec0410179030602080c083af01140eb41d9808a07620eac04503a9044e0198112873f00dc1cf41af806a06ba0edc04503b504460198110821f00cc08743b3808e0eca1dac04707690ec602383b08773011c1dc43b7808e0eda3fac7c30fe917e62e485f8832f260c0cb4937930624da445c98f111524ce4c7893c9203263c480401392ae004a471c95711c5227e4ab889e912b255c44a485592ae215247cc957129522d64ab88b490c3255c43048ed92ae23e2470c95711d920d64b7883491b725bc470489d92de227243bc96f10ed21ae4b7886a914b236c4524905926624124a7c96112a925364b0895e909725dc425493992ee25d2491c9771271236646c892291cf2364473492991b2253a488c8d9122123ee46c88fa91e3236447849259252253246ac92911a922de49488b6914324a445048979252225a419c97d1065247e4be891e91bf25f446f48d192fa2342426c97b109920c64bd883091ff25ec492489992f62262394c96d0e5123f64b58728911b25a4394488b92c61ca2250c8ff0941213647e84a0832f222c0cb484b911a065a030c84d00c12116425806090872114030483790860182009c837002520e641c8012906b20d400948339066004aa54c1a70bc1233e46788db13321fe29d0c6bd0b924e82197c7c7065d0cde3e3833686631f1c19843358f8e0cd23edc7c10fb51f8e3e087e28fc31f043f047f98f861fe22a4c7c50a9115363e2854c8a8b1f142a245478f8a151a2a5c7c50a9517762e385dc8bbf171c2ef45e18b8e1782165c6ab059526c62e989b0a8af012ca2b54998f965262a38c7cb28e150f62e8943c928712044a1406f8d5201ba9ecc6b727b14f3e3e593ce8fcf1f243f353e58f964f92a13c585284d4e963e593a4850b0814142536784064d9a9b4c04d26d14f463e493d0a75f173c9d753a384564e8a9e5c04b27951fae3e487eaa6b71f3c9ad535184064d429a9c20926a54cee075933aa62f1f2c98b41e3809a078a0f2c04d03c9079e02681e683d701340f543c5809e0f12406c7cb1019202e3e5880a901f1f2c40748098f962022408c7cb102107a602681e8838700ec0e145578f9a155a2aac7cd0aa90d263e783488ab71f342ad45538f9a154a2acc7cd0ab1503e3e6940e8fd31f243f441a58baa06921cac5d30729182e2e8860a8247012c09141278096049a092c04b0249031e02480c6817300e405c4121809604822f6c5cf0bd9) (q (ReplayFast.packedGroup 6 0x5c5c282860b28ae0824b91c02903c55c862c18810ae3f0ebc2328458ae3b0504092571b926625fab8cc987129a1b9a4c0c55b08122602b8bc3c30f0e13eaa44c77329115c564239460ae27183437357118c3a1e3a9a0c5d126815c3e4c989390f1d58de114822d2c6d5c36a0b8999271d4b763b092dcae175b6c2ee570981aa0ac405288b1a88a22c2b83d6db0f1d5c1616f82f2ae074e3c333832eae0324e44ae56ff8f0e180ab7ec62f0d921c32b7dc6cb27495be6b07938eadef15fca9956f5841e0722b79c3e907595bc631887baaddf246c4c487e0addb1afc34a96eb88d21b9ab74c60d05461ba277fc3ab1dfd5b9e3069464adcb06640f156c38d7e1da430e96c3271d54fe3a396b12a7e140a971c6b725c55b8e1fe8407075953fe4ca8993127624e42ee8791034e53fab66d6cd13294e360df938cadc3588c4c954598756516425d84c107de5b7e2518530adbb18742ed56db926e25caaf1c93b2bc55b66964938eadaf0b7c17756d58d5e10c421c92fd01d61924323807eada7099413081b3045a00bab68c4a52ae55b3e30785daad9b253437456cba5921fc2b64d3970fe152a61cb94a8ad8f058496056c58bea4af2ad2c6b12b4912b63e784acad874e5c37356c18c9a006403f56bf892e039423156bd80ba017c18996ad021d5aee0668176ad734d041e256b782821eac3d081232d6b04140818748ab9f0fe436d95ce90cb23c443256b3ad3e20da21dc6532b5e1962219c43b0cee10ca51ac0db146a11d2b58c2e1046a140ab57c10f06225ab6462886ead570f241c3810f2cea0e62472c89711c95aa62fa81d6ad4f009401683ad01721d84b52c1b52d471ac42f656a1800a029a451c141040e0c9a1dbc5f503ae0edc47888a2ad3f21cc08c569d8062035c41b569b81a600c402180f710911bf633c868b086d1bc61f684970dfa1bc4346569983025a5e441969590d2044aa31d4630a2559661f486a92cb15a4e3528654ad2323c443e4461870e0e6222dc45b08c15a3e3688810ad1b167c95a5657acae223ab45c39911ce2162b44c6572d0f01e4298568581e2125ab41c0730a61475e8eb92b6ad03599c24b567f823200440ea567dacea043ab3dc3fd281d233636b88ccacf31cac39c84bcacef19c433f8436ab9f1adcae7567591ce21c2b39c1470a614afe37292beace31ecc32b53998d264e62b37c3cf108d59b633b868b04b959ae18c837aacd31d7c9705667884a10b4346566583f200d4021812f27ed598e10a83ef0f6619620ecc19300ae016445088c5112e076418986110359598629887570efe1d22b2fc4b5096e1d22b2ec12b01ee043cb2a80bcacb70fe421b56598bc60eb2b2bc89903ad589e06f9626acab21ac42f5653820e1d22b28c0f7021d1e7607b9604892b1e7432c86550f0e14c42478495075a008496f484f814a216c427564f8bce1962b26c05d00b6017c0d48857912e21bc42b964b821e002c052564980ba016c0068011014a591eafb810eac8b03e4087492790c2249ab21c4970c5e0eb2b20c869021d58fe02e805f035a044cb1ec89710dd58ee17f819303b158ce0419632ac73511442e5605821e581408d563785be00bab1ac083017d58ce05e885d288a029ab18d38f2c5f4b9c197562d841607129ccd3990fb558ae9dc9602ac531d9417782f3041a070aacec55f0ade567296fc03d25bd242e1eb859f01b6242ab13c08f017158961fc952eac4724e43c855498ae65522b10c76d0a1615b426b561f8e9e1da43c8897912e224ec96485db2c3b196c9c7561ba8ea176ab0cc723065d585e07d8118ac2b033c066912aac27021c05e561181b603447d0501d90ee046223cc033006e00d480e41db83e2076a239c47300b611e29bbc3dd26ed583e49c8992ac1b064c0d4560b84a6070ab04c13f0249581e087960590d221d2b01c6d30d19580636387f8abff07ec9fb55fd8e9a1f7aafdc35f2bf30d0c9df873b0d02202aafbc85510d957d63b487f4aaef0d8cabb55f38202048aaf8c7210cca1512af7c997131257b63fb87f50cb61c643ed55eb8ed256faaf4c7650e91579e35a87e49c231b1c70855e586160bbaaf1c1a70bb9578636987870786180aaefc3ef0cb157763368336abb718342ee55d98d6a4dca41cc35111aa20e2aebc76b28a557563af87e4ab37566c19a55d3844e0982ae8c2a302ea0deaae7c2270d19573606980aaab971a643508bf4ab931b641b18810ab8f06fc17944ad85b612b49ad55c588ca1172407c6d7101d570e9dc868cab8322cc4608316ab7f1f6c45687f4ab7b4e4c3fa5383901a203c39d9382aa6f1b4ca9b55bb8d5e56e63b192fc8cd319a42a255b785b64b1aab0c6d92ac156d635087daab67142c3c955b190364deaad7c77f0c15313e3638c4eab5b0d74ac955ab837e0baaad4c77d0eb1539634f94e48eb31d6418e87b8ab4f1de43bd8d66a5b34b6498255a5837e17b2ad1d39f115556863c38604ab3f0b6c1a1559d922a1fd2acdc66d0a9156663b284beab2f08dc9df55958c1a1812971c76125c5564e118935aab2324e43c9558f816e1adc11382b904c1563609393cb02060d0aac5c88b12fd5626392894eab0f036c9fcd3f902ed56163be95838dae202aac0c74d29894b1e3ac92c6aaff1a2c130557d85aa0cc2abdc143024955e610381e8aaef1b641188950aaeb) (ReplayFast.packedGroup 6 0x163c29b80bd124e15d2c09c0d70822029ac08c085014d5fb609997ecb01f1e142c3956ab01b0f2c1d8580b8a6e2daac04c21500fd601e2528558b00b231443d5803825651deb039476ac67032cb195801828e0492bffc083019602f2bfec0cb2cb95fee32086a50e1d5fe607b97f4afef05dc9fa8314afeb043cbf9c869110605dabf8c149266d526640b9498afdf220c0c057ed81ee5e4abf5c40f07315fa6107932eafcf08541c157e5894a15524eac9d713aa01fabf1c4d32f2d5f864358112afbf0fac2da8530afbb011cb37575581aa5d5200bc017003a01fabedc19d05c9005600a801b00fd0ba617482e70e91592ea22964aaeab04d40fe8245062a5abc45f800b2ea95f6609a93352faf5ab408957d5882a029abe9c07300ee5b7abe8c04327f15f3e1c883acac931e043bf83c490af017c121964910ae06aabe6c2e7038935166a28d6f0ac2362abe5d3772f931b4c30246f1841e00f4075842b2f7e0084013839100fe02e429482510de15f1e0999644812b024c04a868caf8b13a4bda57c380660604441888510d25f064238007021d5efe2f383acae9f080cba757bd910a05dabddc079024921260198848af7300cc09b83d710915ede1c385f507655ed60a195f2af6700e4073807eaf631104226868caf5f0fac2d98496af5b0f241c383b10732237c475567788b60fe422c96772f571b6cbc057a98e9a1f72ae4c5872b910a2e352945a84ff09fc145868caf4f03e4b55442581d6109404a80b8ac9f0fa4b2757a58b36518abd1c0452f432114bcfc8c506215d6607c9469826e043ca34851289e313c4bac579d8202515abcdc4030ab15e660f7819303595e5e095879caf2b0364b8a579382f24d7c087531181e24c42bc8c03707a64fda49fc087017d24de2ee8937127d5e3e04b939a9bc303346f0578d8dca396abc5c41101ae02aabc4c135021d5e1e095947781ee0462740c60f1aa532d62e785d1196232d43098cb29cef39dca3b8e80af0b00440d4578381be5e0604780c6aeff00ec01c8262aefb4fdc3c688c3062d5dee0699779810a0292660c5cf0baa58b265eccc1197939de0fd81f51ced50c60c99430aeef5a544215775908e210c429964b90d2592abb9c86d021d5dc6bb78eab03e23a52bb7c1ff03ea3a1abadc3e12eb55db638494f0ad871a44b61546f823651bc2894cc18c1e3302bb5d44d017d055e0ab8178ad3f5a7c4404d218b9e17546905769aece361c30e8d8caecf18443098d88aecb04b408d5763808e010c71057618b9e175410781c4aebf15b424d8546aebb2494422575b8ba2174c27283c4aeab51140524f139e263c342cf8e70aea30f941d642c5858a085438756b787ca03ac2158496ab4b173c2e8806b00d2194aa66d435273551561ef84629a4308340e24d1d826607d4b4d4d1b85761c3a3adc75b25c12b360af815b005d2af635f8769271d29463b195a4947715cc2b78d1c9467346c2b88d2080a7010c0298f9c8bfb17f428948a3908a231499a40558ce219e414e40539bd637a402380451faa3ec402a85ff0c0228cc02987b50f6e13b4b5b405380a601147d888a31f8a011c7ea80550bfe3f945288a3b1fb9298e0d082e494a301147d88de91bd6011c7ea80550c0228ccb5a8a509467011c7ea80451f6201542ff8fe50c02014c6f58de90e661d5c3b088a305ea3f147d68a631fba597c7e885d9146513ce35892fc80ab01147d880471faa37ac6f4805503ce00a40d08abd09e65d540914abd808e3f540228fb100aa079c0148a511fba014c3ab876111463f145318fe507c61952531c75714771e3451d4a51828613b40914055808e3f5403e807900aa3f7427683c50056048a02ac0451f62081c7e282091fca014c283878d0f7a28ea029c0451f62011c7ea81151bd637a43b2975d00a613d427684f31fba0b4c0d082db00aa079c0f58209040e53347f28fc50f1a29445318acd157a1dd41ab830928aa4ed202ac0471faa0f0c029c0451f62011c7ea80532ea205040a197551f8a3f742ff878d1fc9014e00380532ea201547c79757ac822422ba8d75b0eca01147d880471faa37ac6f4975680ab014c02a813f02863ea47ee97510a2d5d76bad8765008a3ec40238fd5000e014c6f58de90f163e3c087887112225d749a997570282050c3de575d808e3f540298055098a13b428a8fdcaeb7011c7ea83e107ba01ec3b284bf09465d662548122aeaf048c01596b50c020f1227cc40308bd13ce27984f90e915d5603d807926615d4e10381e6aea3011c7ea859f0b2a3f642218fe2ae9f06640e0562189365882ba6c2e1046a4b6aa87c60b2a1e180aba5c5f1041e4bf2ba4c6af074617c2b95c6b704c55b763a796dca3db1df4b95519981de03c41c04f6f9ede466412191ecae8f0dfc385837aae8b0384a7d57438e061be43465741903e5d024c0c747130119463458235046e1942ac8d59113255d061af93ceae7f1c541b987bcae7b4c4c03f864d0f795cee164870eae731dd49c7573787f21204a9b56cbad9625c2256c78709595cd634c861129fd5cce2e887872bd3128caf454e58ee6126ca9654b5a96a1584a725731aa3e1fc2a96c55f2a591c5ea1587158e2e19c438a572f8d52123c386572d827e048a9b8d3710a955cae1af97299036202ab93c76d0abe142ca7bc7db29ee1e3ab92c3c32bc2)))) (q (q (ReplayFast.packedGroup 6 0x643e05b8172aa0b074ca82590d8c261ba24c0c231277d194632889810a0525663b189589b4318746d0590b8e72156ac84cb931662074c5815907884e10bc34659058ce219fc2185861b0c2140ac81c6c10dd164063bf8604a5e305cc074947c92b31abc97e92f10bd90f0602783c1005d24ce4998958b1ff1b6c14c55098d021a143459508b1fb050c0914d978c26365ac7dd3af03cd4d669ac94570a0954163b586bd0c2617e4a828790b1f319444c08348a5e306dc978550da912126c2b9950d1321578e30e874f0d225b3455e82a3132a578c12e58f7859263d635587129177087c16a81d3060a09d49b688bab1e746741238f72aa7b08a4a9e58f1927625342ee82410dd163beb8e82eeb1db069cc7458eb8cce4e3ac74c6990ea21772259d8e7159a15542ab84b3081200bac73c4b1080e154ac72c3fd016e638e35b8438b1c306cc0d254ed85b653b2c6fc6910c3a24ec4a696dd081e1b9ac6ec407159a05b2c6dc22b04b9636630e96e1adc22af29c3c1d3270e6332c6bc2150cb15b3635f8691157a1874b6658d58c2222aac69c6cf044e0aec355829905ea0972c68c2270d561a32b95c47f2c494f363558403279958b635b972b2c5a098249bc6910c1e24dcc6658cfac1e2af2452c8a51315547ea8f938e99a3124c66858cd8c1e22aabe1c1332f855cf6414973cad0303acb4056c18c965b02b6ac7552da959862e89660ac571744b1552cf8f864b3a04fc687013d551e34995469de71a4c77958cb83f25e7a378c3eb0de15e9609d97a4aeaf04dcbab579382665e4ab57c1352d5d51663b09458ac870f94b21449587ce1252485c13b121552460279490ae1b1dd4b86589987b66262493c087124d61463b4985094771644bf64a33947628cab4dc12d2d355aee09c96baad130fbcb4455198ec2546250ec67314390436019810cb1770b54c5d58798da261e2b9cc6bf2e71138e0a184e2b143084cc50589787b6625ac64c135022562361f2988ca867012ca1958c7826a5912c62c0d12c25630e06880bcaf6f0f54bdb42c58d560b12c60c133021d11861e68460b17f04c4b2856a983ea5aa2c56c1f9035159c610a9670a9df1daca7741978b9a065a425c5cd109562760a198acb043083cc10587b841e6272c3ac3ed30f5607e1f29874afbf051cbef57cd841a5f32b27c20f2c9d606e10a981eaf7f0fa4bdf576b8412606aae4c7852b9158360f7960cadbb1a44b6e56fd8d4a5bf2b1ac0cb2c69582e105960aac2b0344b0a561181ba5842a9ac7552a69572e34995caab53206cad454e18ec253824bac77112e925be095896e92db1dc44b649558f8e2552457c0cf056a5dac45757ab81be5eaab72c2032dc9014e0208052ad1f1e0cb47555d8ec65572c5ec6b325894d9e0cc9366a6a300ec9a8570d86ae5c349bc58bb843a0d5c19758798f06543a967c5c9259e4ed204fc109013e0592aa3d5472e71508e16f9878a8430feca1081590a053bcea8f9738874702dc2e783fd1de610e4346815b02be0e8ca1155d38576574ac36c77d30d95d263b181bf12ae5d2411682292e0a00bac5cc549260e1fe2c5bc65b0cc258c2a16c211285962d61d68027017162ce10581c0b1630fb438498af84261962c56c4ef0245138e2718122b1570f5c06e8836b1531d842f7582187d26082c53c7870c1156e60e095b9038562960c981aab1471d542f658a18dfe09541684295801e02fa04dc233052a026ac4fc6db08b962762f381c4b13703e409b810eb133080409e8846b12f04f43c68516801300dc46d884700120e62c4ac0e329f5624e340868b08c558e61378083307e58e405f58918b2205e4bc9885b9102002c42d588faa26193a42bc6710d02097202ec05d00b6215ac46c03d01d610ac03f988b80420eb2c44c2b7310f22d44435885828e03bc96f584981d66122988c2132621620e04f809d0d196206240864eb0ff03c4109870905a161f60778496b0f71c249c0587985ba00bac3bd44302e561d621485e9075961ce01681c2b0e31b341fc86a90d1961be34f83f30ac2105aa19c13f286551c63c29470b0db205c9f2554f8f9e553ac35c15d02b24e6ac34c6a907f2250cc33c27f30cb038c62858638e621ce43dc56838d4e4dca3add44d10e602f40058118853f01dcb414297853e1a0414b42778d8209da356c6ad0eb51d7e9ad875f30c319e4970585faad60dc49a3585d87fa3522b67c6912d9d616e9f49859a5ea169ac2bc4ab0b06154aa14c2c1285161561bc8710b0a71aa4109870925be10c2c28c74d2e6125de10f8976b00703dcc01584f89ea048ac26c81f28e1612e35285ecb09310ac05c584781ea043ac22d3f710da59121dbc0c704ce0edab29d7c9078904260849652b087104cc1fc083307d610632792dd8d5e4b72c1fc0cb014d60f6128868cb07716440bc5839806e0f449fb583787c201fabe8c12d2fa15d9ebb38b8e90b3216447d8474b06b23c4030583387aa4fe23d2c7a50f365ad2c16c3eb30595a2e208968b302560c64378265918a0c5a12dc25b0cf20992c17c047109160b60a380ef002d60ae43a982990d2609e0959650b04b051cbd9582385be4d3ababd7570a2960862f38654b03f05243d98326b03b079c9b48602b03717fc0f35819870e0ec2c0bc761038960560e084f303895a7eb4f8176ac835904475492781a2) (q (ReplayFast.packedGroup 6 0x4fe22a5c76f060a0c1c3c981cf0262152ad07c30f061a4fe2abec7250a862fd63e3821d0d2e253a4b1c357157a265449d89930ede0b543e385c70e9e5b34c6c96c32dba514c06e830f061a11bc1c4950a8c47615c35687d106ae1dbc3ae92c5094a19dc34786b5281e1564162856b029a08749f589951326264449d893925ca55f43119a0b15c5188e3b784a5058a08745fa874f177a0d44b6888d30982141c44983970f1e17843118962b41b0dc40b658f1b1e262ead05d6dd2e220e5c28384b8ae231d3cb885a098e9e63c2d03c82727a168161f384c0b40701fc19380b3037e096ad00d2fb066d231e0c58487118e171429299c702921b341c0948b0e2a0d9433b8679042a50d403f997b018600a4c4f976b053562e619b86670cda62e2cffc21d175967f63a7869b0bb967ee18d8cd0b3f34ea42a459f78a3215ec2dd59f58d6a5752cf9d8d108820a6acf8c22704b967be28585a0b3db15ac2b98b932a762d9a15dc2270d9e0aec14c59eb89461464ab9428b8c5e0a2accfc6650a992666a0b89991196126c2b9999f28a53d762098f5cb3d31a2c14d59e78ede1d349bc59e58ade532ab2bc1932cae06b2cf1c4a508060b12cf0c357157a4fac2b78be6b3bf11a4b614ab1806a28f42f08a51156167761e18504b37763dc387863b19a14de616a8357316e1f749bc99ba80db0c9c03681490b8a123c97859db88a21a32cecc6770cfe1c3acebc07500e60c9aceac24d04aa1a32c75d8eb066d674611399170d561b3c9f3936504ba50d4ce859d383160e0ace8c20f19a1673e1c1936106fd673616486ab2915672e18d814ab3930c2c1c159c787060dfcce2c2c106c9670e55e8995129a1afcb7086e906160a8c1c159c1829a25de3638976aeff19dc345977f0cfe0ae4b36943503666372cdfc60d0c2657846be59bdabc22cfac9cc78f0dce141cc9c43ff81620ffc21b455782c2155a4b6c61312d966eec5b951ea6f325fc333930d26f166e610f86992db15bfe36a96feb36f2af45be58698d9a61a2248c6cb092166d616493d70d021242c85c5850806642c9d259b18206049acc6c6ab0e1d660e35482c9092266c438756d9865e50343f152ef8d926632248c6ab05921c3cc7b83ed016e1244cd0896b25de0e0a4b2c81f295d198e4b2865d0cc65b643ed43a3b3060e8acd9c5cf0d625002779c6bf1de563c630e98f0b3630b2405b93d731ca25accd7c22930f5504e36c9412b35b1a4c3ed537f8b921b149bf59ab80de1204c4a845cb35301cc16859a785924f62cd0c31b063250ac03f84910e25562e2e3958b2a894b9e1ad995a8cd30ae4cd042c586ae0b542a985590ad6053497387f482fb083442b82c482f726144bf9453273a19a202bc17b00ae05f2cd2d6b5024d667698f825ca9d70a5c10494eab31b1a94cc655478d7e551a255c4ab0b02667497459a3a63e0a62cd0c2272719667e33187f88f2b0bfc3ca5963a7d6658c4c9866328a55c1e30e97072db94b9e9738336b33b1e1c1e197172f3a1412ccdc667066d66660e9992a92cb1f044b2945313222614b0e59978c2617daccac76927d14c1e9839488b3271afca4459638f8a1fc44c9996313211ace35992e0a7cf0b049f3563186b21b1c10f96308a8f4c1c2a35991ab1e3102c2bc6a7104a4dcab90d7210cfe615acc7c88102fd6636317870eb3170b241c0544b85820a5a08fd44b023d66263408260a5fb1a9497e561dac3a1f6acc3c61112e966163558260b3071a049eb45fb8d8617eacc0c57316b952a621c94a912d565fe30e8d86914707f4451597d81f25abacbdc16d02e602440b25979840a0b42cbbc2272801160ec2b867f0b0565d692e92670f1a485acb9c68b080e1024bbf802eb2e31e143a4596f8ad656facb6c16125d165ae01d82f2b2d31614ab557218f0a5c82cb3c3c30f0e1b4ca8748a78d8e547a447c98929850b662e486c503a6229a16bc62f2bc106a616c82d71062223c0d4596583a617eacb1d453275219a2cb0c6cd32bf1204388595da89a0302cadc6c7271d5b66b6c897ea7c31b3c9f058d18d9e6342c34d86900dd654e354803d0072654acacc7cb0db24f829d2c585268d160e2c193a4b2af18bc388565b8d521204b2d59558b0e2d72ca9c48107f210d2ca8c2bb329f089c9eb562589025892ca6c3c12a1d652e0ba816a86c70d8ca7159498da2180a2a5c54b0235651e4a6892e8be300f401d85f0b28b2f54c538beeb287069c175441791e6105aca0d62702d1575e2e495d6b27f119420e593d8eee4e82c9dd4230e9164e623285bcb26f0f64b8a593585b6140ac99c3d9108d64c63bf8602b21b0134027860a913f075444f88789af71af4c864be997d235ec0e9895eb25f4ddc22c592d83320792c95c6bd0c261dac2fc5929a89e05e2c93c6130ed61e42c8ec5c93239155e20185770aad5216015802d29090bb62048407284600bc0d982ecb24b02dc37e93d68a97004c43c43338a9619b419954018db65002c91c6b32cd1648636d84589ebf3d842078f5eb23f01ec03c8658b23b1ddca295595a6da253413a86e903965652c70c2dd31c1646e36887830c09245e3e38917123a514ca0b866b066d64660da825cb1c308a4c705917807600e412d591580560592c89c10902c9571e3b195c6a45f48bc2088f62a6671aa4999543d8f0e50f2c88c0e90171) (ReplayFast.packedGroup 6 0x637c06e830f061a5e44490856485170d5c55e89931272265449d876f05aa1f1c2e3874f2d9a6364b6196dd2e22514c06e830f061a0f4c24d85fc80db0d5c3b782d505161d344f9806d122e2fc41768d713426351cac780b718862a86ce0817085db0a2c036891719561d944f98bf115422a8c3a683570ede1294b6884c10a0e66dc1cb8995132624ec49c87930f1e0c2c30696d705d60bb452881a7058a55546c4491780da0a2c3a683570ede0b543e3818b31ba5534d09966b33d6643c0b68d3b029a245ab35cc8b2b1e02dc60599c102dd55360c587ef065263c43b2990f02da05344bb966b044e0ae49c68d7332f600ac25489989ae70ae4113938d031605cc0598039321e1d9425296d11ae62664292852907060084aa6566b831605cc05980391876285cb6885250a520d94163966b00fd63c69758ca0b1bb0a2c036818b13e61d341ab876f05aa1f1c5de99eb17b605b40a692eb122e2f9a6c7c3cf2e29266625e84c10a4a0eb2036c28b0e9a0d5c3b782d500da684c4cc8d8f31ba65445a658dd9b1e0a2c036899905aa1dbc1ab874d342657744bb9625184957760a68171016e2d326c7c28b00da26644f98ae09ac31aa424683a70e220fbc25d430785aa1f1c9738977132a0c1c4c9499985aa1dbc1ab874d342614cc4f98329105a062c4cc82c90d56662c1c18d61044e67449b2825d0a520c6ccbd84bb005261ea6b0c7ef06520d924ccc82d0a661fbc1948d6103160d5c3b782d50f8e363ccf5816d029a25dc5d28917893615cc4cc89172bba15326c7c82d0ede2e8c4f089dd17624b9c24789930b8a24e428385250a521e4ca1599c880db0a2c0368d8f16d550f63b2957309820f9c03f83ad030600accbd417d85920bcc17582dd06ee05f499281e3147d363e145806d287a0b24c8b86ab094a363c3678227286a617613080af2eff1f3420194010ab2056c9cd4d8f851612943a683570fde1dbc19483652efe1d94b6884c10a0e0e5c1f38d8f271e26544c9893b12721e4c3c7830b0c1a0bac1bd8a51034e06e40c3818315361a642f0577f980a55f610f99e2a87b0a2c4f9874d0ede1e2c5f089f113de2edc25287652da2130428383e7287a26544c9893b12721e3c3c9860d06160bac17781a705ba12ccabe8187030659cc03f84c509ca06f410199450c222fb2abec4a50eca13041cb89ef13e205b4c6e8acd058a0e9433085e117d950f61ab938f1b1f199ccf14ba7843e25dc162814d08120ff40b68171030e02e2036c9f3105a673403648c7833261ea036c82d0fde1e2c194806d05824bac463406d831620b43f78329174e0d94ce38381059a01b4b68831b02da05cc292814d007250ac4bb89d8974f35245d3428b8c460a2c5cc4d8b8b8e1a6cd054d7383161294b68977f0b56154a6a4d2fb12ed0a2e3118b81051620b429987ef065235246b0c2c1118d35266a4818b105a188c3f7832915d60d94cc54d498316188c1ab82d5043a68041ab93eb276a67b2183d4530a86682a145c6230ede686c1458d7317e61f3425282c9060e173c6a498d1058a087c6224d498d164e3465643078c46686c1458d730ede0d5c5f986ab060e265449d82c9094a1f346c58d61188a089cac7825d1a92069ccfe861131e2363a6b0c5c7043e2f34162869b30b90c1e3e693b525ce363cabe8c448517188c1ab876f105a0c1c2e786a50516264c45c8d6134222faa6b0c18b105a188c1ab87ef0ede0b5419487cd338e0c2c18281cb15d60b24cc583650d9e089ccf993e689931d2408482e4860f20b431183570ede0b543e3818b3432264c45c893925d635e45f585c70e9e0b24a29838306160c1418394ef0f261e440e58d7d09921834a1e8d60b44b0eb42605a1b8c461dbc10e9a1b344a678c6b95a25843a0d5c16a828b13224b9419b9a23829a68860c5816c851720b4352938f05160b04a455a1b843a188c3b79a1b1ae612946568765343f5b441629a1d89820f9cb715a1b843a0d5c16a818b343268064c892e5340168660c5882d27d615ac24385c0b42f4bac6515a138d3e63aad08c2c929150a2e1458a30b1d71584adf94c30cc615044bf92c9261a63aac78c5d1280155f62e89976979b087cd0589f587e20b124f9c34b33cd188e1ab876f05aa1f1c3119a130d7e2af44ca8993132e24ec4a6883d317a1d7496286ad0d1e1ad44b398f10ade55f44f98bcd13ea11a42ae86e70dd61684d0885a4aafb15bc55e899125ca4ea44ca86bf043a0cdcabe94cb169d63c63e382d50ede684c1ab8abd1326265449d875d12ce4b1435a86ad340e63c45f649679272259ac78c6ad340e684cc788b78b423189c31280d9342163c63a78357157a264497289950d7e1a5cc785a138c460d5c3b782d50f8e4f44c5e875d258a209435686b5342e15bc9f5899313224b94d0c8d4d179e171c3a7821d28a6322c19b8499029a684ad0cc623342e15bc9f5899127524b1435a86ad27a220943ae98bd07e61574a65854909320534d098b16b42f4f444129a0716f9685652881bf0c1a524c3c85a0b8f8e1b1c10f894e8c47188c1ab876f05aa1f1cd0a8abd132a264c49d893927a262f43ae92c50d5a1ad4d0b89678b8e1d3c4b39a0ab42f2af44c892e517c6087419b8c9d029a684c0b6874706ee0bbad0ac62327a220945b85a13aae613041f3816d02e2061cc5a5a118a22))) (q (ReplayFast.packedGroup 6 0x61ca29817106ca1264057943d018e06e40be4833844e098412e80b3015e06e40d993c32879123605b817302e205d40c38183029a25dc24696d12cf6555c283856b08ca61649f5448d816e563c5068c3b141e0b244b599250372123403f466b829a05ba2fec6cd2b850bb62f4876501361d3403683570ede0b542fe82ed0d3e158ca628663130e25fc24c88f325924c34260938f072e199c332841f066e028c0a6817085db1d941ab876f0cd61f3425296d10982141c01e83e72dc60b1410c8667043e4e3c4c989390f260c2c17582ef03721d141768d4d31a2309a335cd3f2b1e02dc5508c368bfb5674d09814d02e202dc5a745e981361d34036876f06ae0b5458985c70d3215642f48563298a56fc4bf856b25924c349c78667066e0534bf28b0e8bd317a46458c83144a28a425285fd18024b9c5e689948bfb129435582c9044e61722f4c5e912ee05349609625194117a6ac78c0b18060b2425283fd27ae086416245598ade157cadf409b8ede0d5c036874d2a8e02842b1855f0d26026c2f4814d02e202dc4f487651a7e1294b689a1d0ab117a63b28357157a26449728993127226544a686bf0ede0b543e38977066e086433585fd28a61264ab984c10a0e00f41f3878f0f261834309830b05de0bac39d81b905da309c1d68d4b071e5472176d58f016e4f5c509987681371dbc1ab806d0e9a551c0508abd13224b942b1855f0f161fbc311858b0dba20bc34999e70136053419682ed1066678c64142ed990e4b0464e409b86ae0b544bb8337013608642e786b10446320c60082338f9a5002111d58f0756639460140a1957a264c49c96c30b325c4204dcc872b1e301a036c62304462e04176878b0fde188c03686dd044620bc1ab8abd132624e44ca893b0ede0b543e3874d13e61a4caa389f113de2edc3b2896717da173c4198bcb0ac22f843e684a52da22e9c260850717520e943c787930c1a184c1858bef05de0bac36a873b05ba508c2f48605159a08cc204809501360282419c78b28ca5164306818333851e5e175830b0f2d0bb6311822317020d5c036874d1de60b543b78abd132622e4490822310660bb441c832d06ae1dbc48b89db13d329440df860d05d60c2cb7049db8eca35bc2529a1e922f678c64d483986ae01b43a682d50ede2af44c988b91242088c41982ed0d261e2c3f786230dba20bc4c892e5127226544a686bf0f8e25dc19b82190cd6514c24c878b10721d942fe95731882141c260958f05721e4c3c783e70616183430983ad0706361c1c796ff2ce520e664d8ca7180a1f34cd9483385aa1dbc1ab874d3426088caee82d50ede0d5c3a69a130a6601b4aa3869304462af44c892e5132a253449d89930d7e188c3e38977066e086441985fd10721d944b34839b3223512419cc052b1e3212145c13128dd088ed11835700da2af44c892e5132a253435f862305aa0cdc10c866110720a2c111874f171617f458d4223851620e416a835700da2af44c892e5066e087411182250cd6198419889170ede264c45c89210c461f1ca29849f093a126c55e899512760d444699451106a27fc01b860d15610a2e48b87c705aa0d5c0368abd1326264497283370cd61dbc3a694530936127424f9a130cc220e41118225043225dc0c58995129a24ec35f828b006e5b7441985fd1402563c5114833945e67ac53f428b85aa1dbc1ab8abd132622e44908995129a1afc1458833121227fc306861313b627a4cf5990f1a7127a6b958c8693b751942fe8c892bc2320241cc2d506ae01b455e899125ca0cdc10e866b122e264c3b787c710721d34d0994530936289c55189db33d627a2551c7c705aa0d5c55e89930cd61dbca29849b093a127c10e8223044a198445c8921051620cc48489ff0c1a51945dc99eb17ad289e5d899eb178d27fe55e8993127226544a686bf0ede1b9c3c796e107ae0c3c289483985aa0d5c55e899125ca0cdc10e866d2752188c41c871d0a9a2f042b999eb17bd20e616a8357157a26449728337043a188c11182250cd60cc43b789930f8e514c24f849d13fa20e2490c04500860c2241cc9ff1071245e0c592fb144e01b40c5891712421a4c1ab8abd13221d3497289930ede0b543e38977066e0864335945309321afc55e8995129a17f43b086b10be24bac5158c030572097413081bb01661d8426084bd07524eaa513c18b25f601b40c5891712420d5c55e89910e9a4b944c989390ede0b543e38977066e086433594530932289c3b2957302e6643c4cc85070a4a14a401c80b300421e4c03f830b03720baa513ca272b1e1adcaf18c06944f1d34aa38abd132a1afc55182ed31be289a551d2eb193924864f9874d12424bec3b08357157a2644972899312721dbc16a87c7066e19aca298499154655cc0b681730982141c01c809107560e943c980b906160194a1182ee95474bac5da492186ae2af44f98993132a24ec3b782d50f8e24843b2896715c524865dc89df05d9245e0c592fb00da245c490862306ae2af44c892e5132a253435f82d5066e086433085fd342d24860c592fb122e0d5c55e89951276264c311876f05aa1f1c4bb9a170eca259c6bc8d731895245e0c5862325f60d5c55e899125ca0b5419b821d25d62faa2feca512dd24e32176c74d2a8e2af44c98939132a24ec35f876f2d9a6364b6196dd2e22) (q (ReplayFast.packedGroup 6 0x2fdc2e786a528010896311806d01360284133822509571dbccf14225932a253447986610cce19b4112821d17f62fdc5e8862708d21bacb84841b072e1d849d8449d91620ac2246c56b0b49073eaf08b5e829f026c036862306ae677c53a89628143026c311814f0e9e2e2c3b7862300da026c05089db093a264c49c81cf14a206fcb68860d0a0e1e5a0a7c0a1013601b4311876f029e127424684aa8a97112434644ab8ede188c036809b093a0b543e384a509560ff41628661043e312c41c8c0e89571dbc25284ab0c4601b404d849d132a278cb68876502a2130462583e7043e5f3c16244ab8cda27d224ec357271e4fac9738a310ae212ac619448d8142053c4c989390136188c3b784a5122e073eabe8c0e829f089c05087cd3366563c050848d02a2053a0cbcb9309562d9a0a8c76f05aa1f1c25296d10eca13041f383ad2f9e639c162856b0cc220e49f5414f8136188c5c540a1813601b4311878b01421d2c38e874f02a22a5c54c8d79194629440df955d05d60fa40a741518ade4fac4c893a929962e2c35885f1163629440df955d07d24b8c53c82eb029f0c6418d82c73405028604d806d0c461dbc0e785df0cc6264c49c80a1342a328a050c76f0c4601b404d85df0cc626449728993127222e40e785d7014208ec1ab82d50f8e15bcc5c996302a2053c24e849b342a0b543b783571242026c3118c0f147a087cb18854b06a20c344698893106a06bc0cb45df839e19a4246c09b0c462c6a0e7c09b0c4612340508b75013601b431183570ede0b543e3856f27d6658c4ca89931322265c24c893b11e622e449c92e5107a62e42a189f082fb0c2cca1817d13d2141c2ef83972b31065e0e7819693e31dbc49089cd17162d5c0be869b0a0e2c6cacc8397083e1784b6e80a3034e25ac5cc49e3996e303c6c58c8e8143123404d806d0c461dbc050876113c627c433189931272328c0df89170e8e0bca4f8c6230136123405089e30cd2328a4f2d2cb27d5278e04d806d0c4615745ab40a1814220ca4f0c839194520ce04d862316e90286311848d00da026c1ab876f05aa1f1c194856f0aba4fac6a88a7714f2264c2e380a128a6355429d82c90d5625dc6158833191d1236246862300da563c2c583570fde1e2c194836524f65894417448d816e12344eec6b7075619761fc8438891b1dbc311806d0136563c331899125ca264c1ab82d50f8e1234330865d066e514c29d8d79014258946bf448d8ede188c036809b2b1e198c4ca893b0d6e02dc1ab848d1af230fc2e380a1341635fc1f894a88cc74fac973856f187d1236ac79625013601b431183570ede2e2c2e380a1060e3152111c6c932ad05f63b7878f13d21e4a04dc17d0e9a1dbc04d84030445026e03689f3013612342b18ada82fb0b543b783570e9a27cc04d848d13ba01b42f48663093205f4ab985070f1e1e4c4f0865b0d3e4e3c4f289e31792265c2b7883d13d127862ac8ade93bb2ec4d098bb492cf009cc8a45e98abe158c5e4448d813601b42f495190919088e1ab82d5044512363a689f3091a0ff43b782d50f8e1294b6892c12cf61d9416284c10a0e057c0ad856b0cc200f49f58993107224e44fb879327fe5792246c3fd0f9a27cc3a683570ede0b544ee89e117721a6424680a1177a129496082c502be056c10c821f27364ccc3678ba28bd3026c036858b0f16259c2f487638ec60eaca2c84c1097605243a382ee8bd327cc3a683570ede2ed42b7855f2a5a05f424c85e892cf026c4f9896713df1a6457149678ede0d5c036874d13e6026c4b389ef05aa1f1c2ac8be310720d5c9f593b50ad615c45f2973717a520e63b285c7132a264c49d893928a61264ab984c10a0e0e5c41c49679772259c5da49ef93e61d341ab876f33c2572c4c8855910762f8c5f380a10fb5123633184992b7e1f6c2b5897f0ab64b24986848c93d31e342d185a101b60f64d0749678d321562111c66309320b142a9866132dd05f64b9897110764b24b0e409b82fa026c3a6806d06ae1dbc16a82230d3e63ac2b194c52872198cadf897f093215ac964930d271e4b9c3338337029a15545878b7114a219a43178c388447088c0be809b00da162c3b7878b094a259c52881bf2aba55cc1f482eb06364bb4298496792ce12943b086b1191628a416489db1802087c4bb82c5029a1a2cb368261037613040b683a903065eca4edc6b10f9a173ccbb496787566392111c17d33ce1d341ab876f05aa088c32d87d9271e198c4c98499127217a4585891794a25494ab945e98ec251941d5860d2a4612e2111c17d0d621d842f8809b0e9a01b41ab876f0f16156411185e914a206fcaae92e307d20bac6a48a6b12d20c6418d9a028bd31ac46508c83059202dc1d582eda90e4f5a111c2230cd24b8c61142238446320a0bec09b0e9a01b41ab876f05aa17a417686990ab205f42b194c52872198cadf898712fe12642b5857112764b24986938f0cce0cdc0a6855525ce2dc416486ab2a7a245c61799671871245e113825d16de2d6c0d395db2bc112369c7814d333505f62f487650ede0d5c036874d05da1a642ac85c7013612340be84a52da21304283839707ce0eb4c73856b27d626544c9893b127220e62f08793034e524a0bec76506ae1fbc16a87c7065229a45358d4105921aac4198c2325ce25dc6a48993029a) (ReplayFast.packedGroup 6 0x53ba67acd2500da33d2a72d8cf2e21533696493c0a97b1b3422c54bbaf3e21eaa54d4a90b6616d48bf54a9a55616dc8b45493a73a549a55bc13b01b62adaa43c13903024fd4188548383160d941c054758d9220b43559917337551be45a82b0a87b59b435b8430a8731da4cca960f2e2150c65a295ad160550861ac87f68ccf1fdc3fa86672c31156e0b0855a93c71aac16489e2a8370d7cc265401891e17129ffc60f17212fd62e3834b17ea261ca4d53fd8d7e1fda13bc2a904ed4fbe07c93e182665fd29bcc77526f14f763678a22a7570d84c2653738da65c92999c82d31ed1bfe37f868ca6532084a5852f78e2219dc22c52e78d9e0b0438852e38ed61a4c30994f6a5af1a4cc95971b0fb54b5609797a0a59f0384063502596060aa45754ef383160dea6cdc6130c1e366a6c5c7570f7117ae3aa86cb0efa17aa316d75d0c5935fe36b84589afb08a4c8c4d7988b235ce1f083c49aab0e84c724d51859266126a4d4e903fa07fc3c84d478d3e157439087192976532a6a2c55d272657bc3fa891b0e4267922f5c6a50c825fec97b85eb0e1a506c3db4d3bb106644a69cd5f7304d346e28592b2996f025c0b24ca1874e12ea64ec48f086532061f6980890271a9c409937298ab15c4625c77327d1310e40a87ea9873149c2e24c378ae652f25fbc7610bd92fbe40f9346974f1a941fc83ab174d2fb62af954497cb051c03f83e107d6116a5f1c3ed29e12f7e09d81ff27f12f5e251851d09fd2f4e2c48458979b08140cf827b03c52f1e0f7943090ef21dc44e967e8ea71d4c3f24bb987ce00f402480e328592eb609b984497530fe45d3c48108612ac699488aa95471f14a67849b29f9255e35b822b12ae02dc1d581b5284210e2179c76505e52a863b29566952f120436693ee952b08c49fe488f9236223a53fd8e928ea551253bc94d2e25276e35489da94eb12ec25383ac84c7557413195c7074a58da534c0f7109128f61f9894e945f07bcb2b4a278f9e4f82512c57f32a9288e3e69332942715bca724a0d8af654ea111c6a5044517ee3b885fa89c704142714a0187de59c23cbc6a70f2d25ee0ce97cc8ec7058428187330ec625ea4ffc0452d6527f63a8973493ef1d3ca7f49f58e664ffa1dbc1f5076d27ce01a97a292c70c644b142638d6255740df82632b8e0e94057942293e30ae4cf849e980ea196220ec3f30aba10720cbc611032e53ba35ac6b5258927963088d9893c70e0c389831933f527863c1994890670b2441949db891e1c4a4b1c20f05d524862c29564922f0efca8748b1903e4f3a426c20b0705212e3098611196520e69d48960906b207cb7d4833a7ae1a04cc143a3b22e1f341d14797904a57523b1c67725c119b64aa8c568cc706d4b364661925a1682311c6bd0dcd177e1aa8c108afb5514b8d98d48a870d84c074307903a0c1a29dc821295d12ae16a94828943062c2bd93dc860f15f4b7d42c5843e0cba112c78733b9065eb6d99fc82fb51d43ed414f871e0eb2050c76109e5026e4359826811b1aac3678d1a80db188c036858b0136053c4f282c5011a0b54050814f013601b42c586230ede1e2c3e3817d044a2e2c2e3874f0d3a20e41838c0e82fb1e2c3e38ca3032e1a740be438d8d9a1172162c2c50136188c5ab8357014201b42b7808d0ede026c311855d25aa2c0a162c14f106505f63a78838811b1f1c16a8993011a171c3b7874f28a61264050869d06ae2644972821d066e22e44908997107a24e44ca893b013601b431182c50ade126c29d8543129e1b0c5b3874f0ede2c6c4e68b9302fa4b5caf042c585aa02843e3808d0ede1d3c34e814f0136188c4f0408d811a026c036858b0c461e2c5c582258ec62c6a0e8c7612a2d065e65187631af1023604d862316ae26449d4814f013601b4311808d299e2dd207fc17502d9023604d862316ce026c3118b8b029e026c036858b0c464b2c16a835713224b94050821d0d461dbc4c988b912424ea44ca814f013601b431180ff05821a9416b808d29962dd2046c6a3043a1f1c392808d07e62e4c361894e81ff26449d48995129a065c11287252995023616a8357043a0cdc07f876131762a546be86c3259e0e34046884d0942219c0098111032235f4c7d81d1204a09044254225932a25343e3819707e6253c35f8b98832f35fc35f8469337e1b9a050c0a10136188c575414f8ede053c10e99e282a311a434a86ea829f026c31180a1029e1dbcabe8bac829f026c036862306ae053c9f593b50ae2065a0a7c7c705aa264c11285c70ede1d3ca29849906ae22e449087cd029e1b3c160815107fa4be4162995302be056c10c94cd26650546112874f0bae028404d8623095608740a88bc0829f1264050809b00da188c3b7814f08160ff4162821d13fa258c5fd414f8e9e175c04d8623029e054466142258f9a028404d86230ede1e2c11283fd0bbe086410e8bf70b9e1abc96e94e128ca1a3410783ef0d9e1b5432b45df87fa12941624225844a028404d86230cc2177c25546618ede01b44ca894d0142026c31199e30cc2199c10e8bfb2dd62f422f8c6bf0dcd0896311876f01360284306822507fa1294a3282c5043a2fda112c60d0142026c311876f044a0b04367899125ca0d5c16a84a50bbe0cdc162814d0cee1a2c3889365084a05bc1b884410539177e3e68219043a))))) (q (q (q (ReplayFast.packedGroup 6 0x4b6c33d837517c60a642e88a1b156a3b0c50d8acf03a617443f2803b13ca56946cf403b80320dac2e8867b06ea1a145f182990e8a4b6c50d8acf03a622ec52a80710ce61cbc38887e71b4a0d2c5fc8cbf26fa121401d4acf8fca00642e785d11a0a342c308860f1a2220a46864ab586aa22ea50dc7e50cf600641ba868517c60dac14c85cf0ba2315c6298c4d105218446d148bb967e074c61047e58e8a0064342836b25b619ec1ba8be3053201c474a8edb1d563bbc1368c2118360cac1818e4529ea38b200cc0711e4a01c433d86731b2e5b0450d8d9706161a143a285d105460d9c96d8ab50032367c6868d310ef21b141aa88ba80330844a1d8149064e1cbc33987e500e219ec386801907d6291ca154ab5842250ec0a480710cf61d142e786730ba21cbc18e996b13ca1c3416783eb28562b3c55a4a1b9b2e50ec0a480710cf61d14339872f2ea60844bb0831d32d627943869365059e0fac50d807eaec30844a1d8149064e331439786730fca50ec038867b0e1a4d94167801907d6286c98957539b2e19cc038867b2d831c3c4f2831d1989365e6cb95a5863a61da62bc5cf0ba2314c62b860f189950ee03887370e5e1ed4ad2943a9b47368c68881d318b556963978743097e01c4339867b0e1a173c2e983e5152e0eb2a1dc9e51e493c4e7338e071b8a5a6c7144edf9dbe39624f2cd970b9e17445cb89e51b3d3b7e72585f51cd52b0e5618f2497c717442ea975295873a642fa8efc94ab295456181d3143501c65f19915063a5d842e785d11e2653c4ad287af0d0a19cc39787e504ba3b7c03894358d0a1d14c354be39e2664543d785cf0ba253c41f68be30f660dcc2e245df8bbe31fa789d9150f5e19cc39794351e2650ec19282cf327550ee33d8683287550d6c8a8be30f5e19cca454be397c6645418e8cae9e27173c2e88f1297c72f8cc8c4f1387da5db25f1d9150f5e1ecc2e885d5042a079c33d86850b9e19cc397832517c60d9c1b4943505361f9478980e507da5b04a784be38ba2175410a81e70cf61a142e78299322e0b045f1593b8fca5b02c8cd915063a6464c8a831d0f5e17442ea821503ce64ec74c81d3182164eec8a831d18d964662e88cbeb22f645418e97610f5e1ecc34287450ce61cbc78983730fca4b6c12e8edf99963b7ac8ac5d1042a173c32a98f100f60fbc19387432b31644e10995dcb1f7173c2ea98369997332cc7d8bc2a6fb1a14339937cb1f70d2c63f58f18b9e174410a83e90ca963ae6d88e4f04863922c6fc20903c963762e885d5059a0b040f242b783fa036415b403b80761a143398261037203ac03f58d988560eb2c67c5d10ba613b41e258bb8d3e158c3f04acf95861844567586bb0d6140ac5cd7d7062161de2e785d130ed27ce06a89f28eef1ddc2fc4d9d8baa174c6ce58779972183c65f417d82fa176a756c0d9290d3a0e7418ead04863722c2ec2092759365e2e88d969b3b2b34a014d979b2e18743078da29b2f173c2e88d971b3961163728eacb06f082c0e1578d9cd65e34727580987ce12f2bf4c00b31815f363a2872f05dd5ea63dc83ef29555e3e080978eaa0f1dac3a786112a0e17e2bd1c7370b9e1744397864f04121ee4bcfc3ef0ca55d761f695dc9993332465c8611197d5cee33c86810e1d5ce63098b94ac4704cc0bb542f87d650ba9cfd623130917eea02939f0bf55cde35097a8ae6b45ec953859725755c968bd92b30b3e4a9ab8dc59d0b364a82aa4c49b2a915c6634f874d0c265c64a61464d8c96193403f571388fe116a971c74d25c558662019618ae071b5c1fc84628cc3157c33093a91076532c38e961ca7f71b34027804907f24fea985c76b26155bee3688783321910fe3668677087e1c32b75c3e107d61162a63c3610afe531ab38c03b2fd12b1e10381e28aaf2d04cb685568ab7012c02785048aaf156c5a08ac70aae2d8c2b88b7c8aaf155c5a04ac78ad62b245639670a6b31cec9ac54dfa9be02f22adcb4106be2d042b5956b08061ce42ad56e984fe3142b70c4cb099e43c2b6dc04f306d5aceceb837aad232cbc1ad8b00acff2dcc2b78b9eace30584328566b8b0a5f92b2bc147097558de09c9714852b018442388f110be0a541d9563186be583e2bf960ea8f31b14a3c47f3869608741ac86c70fe558be10882d0ac3b1584a615597818e53ecacb56198dae118ab07c821101d57be38f87dcabcb129449044098eca1f3434184093275578e3b887f890131ce42a78808908325fc3f0442190820cd220cc4210cbe1062aeec5d10b9e1952aedd3f503015336a66897e8fe71fccaed871f2c5d576e9c787190fe557561ab9738aba720549e855cb8d261f72ae1c7752e0556fe38f83348fc71a6c3a885610fc551e61aa84ab03a651e413a5415844e5052abec215064d559e10781c286930b8411a8348aacb04ccb4c5555874a1302a44d2c9273a126c2b9999f29112546365835f103e2542a0ac6d928295536048802eaa97552c2a448cf8e4e1c841ac88cf270912b63b282db32d612b2a06d40d05890be626b84d907660be4b488118aa770d7cc074bc7808a2f1aa96d545034e261c49d98e8a72b1db49ca550f8d92543aa93c6ab2ba554960cd8238aa471aacb9d55178d1610c2a7fc1e30632673aa7ec7310e56161c9b954e58ed25392692c987130a504449c998705f6) (q (ReplayFast.packedGroup 6 0xc0ca3b4aad9cd618b472481fb1cb60f6455680490ba6175401e808f005e03d44248dee955b1d0c39780470086396470987bb87ba633c25e462d9cd6012401e867b0d06173c33985d10baa174c6908e5b07b2372472982011bde3304ba98033026a393cbc68711086e037406f808f005e03d43dd8e5f0c5a1e2c4248ab9189a2ab2316c3e71cb6393c06e978d1cd60f6401e85d11bd21474296937700fe396410180471dbe18b23ddce531cd61cdc39785070f1a1eec6f4c67b0ce65e343888b969b9339ac69085cf0baa08340e186832a5e5d4a690c049007a1d0c1f280e51b920834690807f029255ca6e4c4471cb20f3cad28db10062173c7298dc9047663ec9a88e4f1c9603546f78135022621a46824dc99ca608042238e59079e011c2e785d307ca0eb420595a51b6237bc66081351c9e035489449df856a277c73840a98b9e174c1d6840b1b6200f46e4886d10aa225405580a901aa003472798ad1772394a6e4cdef0092609c709978f02d5314ead283e51d12314c6d88e4f01aa173c2e983ad0816342c6f78e53026a02acbf0885298a7173c2ea823b2ace63aa5e9c40b1cb639ac1ec80dd08fa23dc435811093e7611479249df9a2200f45e883e713be27cc0778bd30e6e1cbc3db9313009237a25e9c9f32b4a00f439b87432fbe37a4223844b00921414bc7817093e7277c1f39753007a19ec34186730ba210dc4f98bd30b5a1464c974bd38cf61a0c3a187450baa174cb398de90092023c01781670216633c5d9c4e908b127ce33997530d0610dc07383e7007a1cdc33d85d10e5e14743db937708ba012498949dfaea60f9c01e867b0d061d0c34286730ba2277c6e484370a4e1474073937708ba012404780c72efe4c645e949dfaea6173c2e898811a165d4c1f38e892b4a1a143a285cf0ce61744397878b0a3a4ddc240865318a607b410782f104be277c22596091c5e3a6475f86850ce6097c3a2872f05e227cc77e8e8309a62eca4f9c2ff025e381c6e28ea71cfe03dcb5e89f2997b174465e8cb493bf372c6d48dd71baa374409a98c901aa57dc4ef4dc98cf6173c33985d10c9e644c3894dbd83e2091413797089b670bfcc014a6981ee22de17f96ae856b34442e785d3056a22dc72c83dd075a102c53495a52c6636c2534c0bb10b922de68885cf0ba622dc1f295a5075a102c53496331b8129a62e785d307ca0eb4ad285d126ee110c23f84810e6e1d0c339872f25c212f4c67851d30be20bc53480831b9129a67178e0f2ffa372245bc0bb0cf61a0c42e845c91432154052485d8cf61a0c3a1872f08be5d6c25e42b59a225714bb082b510ba1a0c1d7867b271521762e785d307ca0eb420596332b4a01046e383cf116e36dc06781ff10ba228452ac13f293d2286ad28dad1b56218e0958a6890bb033c1f295a5007a36bc4318dad2c26217c435885c90c736bc04381ff019e0f3c07780410176012ca19813f28fe03d46d58849026a36e499b820d1b6a36cc1378193017e5aa44508862916f56941bc8dc8856b0ebc1f482b50196033c45b95a51d1236da15ac5cf0ba60fa41d6840b075e1a1433985d5056a214c42f983f116e56947448db714aa02fc1308dbd2ace4c8c6d94a5584ce09bcc2e8db4916f02ec750485db04e36aa15ac86b075e02ec15a800b01063a84ad281111b550ad605d83af1d1a3a1c2e785d307d20eb420580bf10c6217445b9445014e3a84ad28db729561c1436e82b514aa07c46da54ab90d6173c1f485d129e236e4c648daa9d4319ec341845c9d1b0fa433d86831d121172743c26730ba3a1c748826f04e63a941b68ee49d0f0fa47438e898b9e1744bae4e879d42099cc2e886b1d0e09c474683691d1263246f94ea190d609bc13994ab0e123a84bb483691d395da64359768a957173c1f485d129e252ac74e9769b19237d2bb0c5cf0ba6396c1f295a5075a36c42059632aebb1c24a5555c5875e02ec33d86832b895d4e3a185cf0ba61cbcc0483acad833c94c228f0cad3f133c14555a58b9e174c1f298d882fb1d4434c817caabf04fcaf940398096040401c554d8f5a193a5e8c7430e5e12f2427c083109d2f2e5e885e9179550ee76d8b7ea7eb04b407d969e8fcb21cc3f253ad8e165a12457c271115d4df61f585309db7173c2e89768807317542e980392a993b0e102828327593a5604280d50149277e0198243014a592c4ef800d2c9a210a6d2c88310d263226d1c0830149367e14394fa9b2f03d4c604d35882602aa697c08f308e4e6a688c7430e5e1302685c2150f665d72682c04503ea210a660c7450e5e0bbc6604cc984261c1c3294c5b848e583262bc1f305fe075252ac67b0ce6637452a985d0e1d295652a867326ca4f9c104975c94ab1cdc397882917c629543db4c538e6e1cbcbd187b6989b18443078b968033006458e4c218e6e173c2e8872f2f521eda5fcc5d10baa08140f34acf8226011c1e7955e956b0874b6c4a558ba2175410481e6943703344f2c0bf117751343f2c88102ed006600c97cc80e30d941be403ba7ea05da00cc5cf0ba22f8c00c836b0fca2b3c03888bb06aa3a3401d83250636332245dc7e50cf600641ba868517c60dac14c85cf0ba2315c6298c4d1052184462d40718fca1d1400c868506d64b6c2e785d11a5e2cfc308860f1a6a20a4698403b959e1d1400c868506d6) (ReplayFast.packedGroup 6 0x102c00c983f2b9a08ecc7d8e771d863742556cd1117a20f9c33997530d0602a421b8e89081600647028dc31e36347409980d31dee011c1e78aad307e029cae68de3001608ec761884931f639da556c0a90032370c0698e0502af04cc0ab82b581523444ba9840b00320ad45568dc301a6347477b8bf91b62390268ecd110152370c33997530d0610dc20584472c66378a5fcc0191a222f440548aad1b86034c1f386732ea61a0c21b8e891e360ad4099803308160f3c5fc8de3307e214ca2297dd1a0a08047498be31d712fe66888bd107ce19ccba98683015210dc7448aad1e36370c15a8019007a0124761978f1d2634747134aad9a222f441f386732ea61a0c05484371d1200640ba803d0b222fe402484471d862ee46608e77155a112cbc78f1f1df20f3c7894aad9a222f441f386732ea61a0c05484371d122fe47618bb9198239dc22380190b220ad4099844b1e3e390c6e28ef901a60f3c5564bf99a422fe46ce4db781a636c6be38d9fabee60426cec0a932960062690c0190b220ad46888bd12ea61a0c054840b07ce19ec6f28dc5307e214c231886b319e609c7144bf9856a34445e883e70ce65d4c34180a9086e3a240788019007a5d6cbe28bf91b52379c6ef8dcd079e5a6c10081f51bae5fc46e94bf9856a34445e883e70ce65d4c34180a9086e3a242058019019a58ccbb18dc71b8236b41e7886303ea2fe46da42b58ce63444ba98683015210dc20580191c0a36ac2c88e070896097eb198dca821703e4bc940a981d23444ad28bd107ce00f433d868301522ee4793942c81530064085813317a217542e7960b0152044c436886f118a348412f82b50b3a165c73e8eb91e2e07e4bad8ef7008e18b61e593f6856b006408581330baa173cb058d1117a2044c43788c51a42097c43680a92b4a0f9c7818eb51cf616440fc8f071e1a5d6c3168bf9056a3bd47858d65879e4fda12fc0e91a22569400c805901b6097c75a808f1d860c4474882fb1dca0a1c0634d2182160064664c133022632f6434888300ad042e6888bd10baa173cb0580a901d256941f38019007a3814700859d01b6042c0258143319e50b403f8dff1bee07b402383cb2c6d042e00c8d112b4a380406d8e050b3a17542e7960b1be237b40858df717f207e46f982ff290d042e00c812d1a222f44ad28e011c0a1674074975308160f9c01e942d009e37fc1e5810a997703dcb4f4cb58b9e1754bb8960b1ced314e0718d9e97a700ccbbb4bb3afd2029a55cc0f910912ab607c982e9467085496f49ff899e144a4efc0d901a636da42ec26701810ad602380451d1d097e06d8de0821728d470040a9806600d46f840199a22277c054825f056a2f44024803d0cf61a0c1f385b706f20ddc1b880192f1e633c0b896092b4a2eca00cc049007a27ec9cd80f5286a051c07083e700fe07b4ba98d9d0e6e19ec34187430e8a19cc0858167086e111c22585052ec6204429880190f16217445189ff079e3be47658ee31d463acc6ff8dc1155a28ca4ffcebd1dde27fc70548a39c5a0f3c710485d8e6e19ec408801910ba28cc4518ded1c36387470b8e151b5a2ab61ab97549147228c6d58db91b7e27fe17e96ae914700c44ff8df71bea37ec17e812f01aa228a4ffc8630256609c06a886f04ca3a7242ece291c0e371442e8ea693f7023c04b817090bb035443147bb8c2235922e9c5d1196a32f4626861d19750ad612f80a913be0ad468897530ba616e42d8885d2e25174e6f385d32ea6378c34285cf0ce61754397837906ee5f346ed92e11baa4f5c0e38dd104822f045da855f176d174e01e85d10baa174ca018acd009a013c6e98ddf0bea0ddcbe68a3884bf344415a89df0152097c5e883e90c5a37543dd8dd70b9e17443d68dcb0caa08246e983711bba0becbec425f93be34441f4862d0b9e174c1d680a90cf61a0c3428673009203844fd8bd1028e10dc96f808f0412097c06349fb93be173c3a185d10e5e1c1432787ad0979097e1b882988153277c15a8d110e861cbc6e780a907d218b43dd825f18a612f23ddc7af31e118b62e785d11991097e68889df056a373c05483e904be57743d68bd084bf394c72781fd1cb603746f781350066174c2e783e9075a012401e86830ce61754104820f1c963924022825f1cbe10dc047802f01ea043c436886f27ee632c9a582ff319e384a12fc50717a102a63168e4904be02a47618e4b032617442238edf1cd639641e780e52b4a1a0c3a187450e5e12f42d98bb905e2112c6548e670aa605ac64f80970ada0eda054c3e52b4a18b472487430e5e63ac05484bc84bf39ac72d83d91bde1eec6d880d704be27ec09a81371ca62ee472f49fb8c5a39247618e4b008a39ac0fd8035007a210c43489fb2c8a38ca4fdcec31c96038c02485d50ba6025cbc7802f1c2603d44ff83031b3e395a12fce5b0f7636c406b8def1cd60f643168e4903f6012401e867b0d0a19ccbc6871131d6097c4fd816b2f1e218c70947bb9bde396c024803d0b9e17542e9808f005e03d43dd8129026a04ac09b8e531c26397c1f38bb90f620eb47318e4f2f1a2f4c2c5858f0a6213a473347bb8092174c2ea803d011e00bc07a8def1cb639ac3168e490e861cbc55680dd1c9e3b0c72581932f06099c1438ab9021e219c44c96a90f76396255cce571d86392c07a8def1c26))) (q (ReplayFast.packedGroup 6 0x44826dbc37702d136d63be97289b631df440c94b09b5f087ca3c4aa38eda2a8a6d6d18d1eb6091c8f74dab8eca4c026d4c7730ae21fc26d2d3e9115a66b26cec6bf0dd1363e3a894b49b1b0d741c04d2f8792218e02188629a431d44a624d1d87e61584a864d1180da2cfa685c72127d133063ae84c0996b09148c44ca98f064eaa5fcc4a502c92f8e3a384c097731cac39c84c09767444c8b585d922ad2b0e2c2816495731e0cab04ab58e9a5c9a556c6a11569297e3619506942b209c3f449f3809a0124345867f0541277e071997891f71674bc9414f87ba053a451d8ad113f58f4c63488984de0ac22e9c6e507b253a214dc1fd1d59097e2c3971682af225cbcc40a987da3a2201cc89f023100666888019015200e44ef95a50ba500e600c8157026605dc4418d1102ae006443497c704be5d4c205829b304e2224ad288a30072388c2ce8e269147097c00c8e3b0b3a3902444c25f17a200646e18daf1b5a1644be28dc484bf0064688825f2b4a02a44ef815702665fbc00c815702665a5214dd44510d22eca12fc0a91a225d4c3418673086e174c14d88a304be3c2c75589f303fa3af212fc8a30152097c47d820103fe3a7212fc3d9079e222477a8885009e097a47dc5d302ae5f0c00c48a38ce60a6c2e98d112ea61a0c21b88fb14be228c4f9ca15008e0f2c4f94a5f815217442ea81ed03ce5dc24f9c01902ae04cc55c88631c8a00e471648a391f6228c1e5804717a2052433980a90536174c68897530d0610dc00c81570266102c1f3803d016a4cdc65a8ab910c627cc71a80391c29228e47d88a317a2052433d867301520a6c38885d31a225d4c34184370032055c099840b07ce00f42e88a15016a4cdca1d976f13e614649bb8ea2942b055c6888bd107ce006478d8efb2eb6633c69049f380660f64372847d11ee21acbe048fb91462f440a4867b0ce602a414d87111a225d4c341843707ce00f42e88ea51e1607fc05a93371d22011447d83cf1dea4ddc28c943a91f7006468885d30ce65d4c341843702ae04cc55c88631c7600e471148a397a21ec478685d11a222f4428e93770ce61ec429381490cf602a414d87112ea61a0c21b83e7007a27cc6c680b5266e2b0a14dcbd11a220a6c3d998f08537174c6888bd107ce173c2e8829b0c9e194c28e81ed26ee23ec00c815702660604be18883079621a445148fb82ae3ad46d28888853702a46888bd107ce19ec2e786730ba21b7438987ad0caa01a414d48a382ae632475948898ba600640ab81330301174e054801901b60364752429b8032055c09980a91a225d4c205829b110a23dc2398ea5056b03640c0429b8ce63444ba98683086e00640ab8133007a19ec435825f1a5e117212fc86b0ce634445e897530d0610dc00c8157026600f433d975b1a5e117a0abc0a91a222f44ba9840b07ce00642e785d11c0a37d406c815726ee5d6cc67851d1c0e37b42c8812d04be193c36e84811c0205fc52f847284bf34445e885d102ae4ddc28e851900323814bad8e070b222dfc05497530cf619cc705995f1db5055e6889753081600640548df501b237fc0ab8e01079638142ce825f08fa23ec444805684bf02a45e88df50b9e174436e86e51c1e55347054157803202a46888bd11bea0364ba9840b0b9e1754ad28dab02ae382c6858df70272097c0c08883288a02ac11d82432ace37c212fcd1117a20064ad28dab1a1637dc09c825f1b9638142c8844b1c0d097e00c80a91a2237d406c975308162144c1f41579a2256946d58019015237d406c97530816097c6fb8be302ae37cc07296391b95097e1e780a91a2237d40ff95a51b5600c400c804701b23814ba9840b02725f74b8a88530b2260fc703844b1b95055e1e780a91a222f446fa81ff2b4a36ac00c804701b25d4c2058175007a05240ab8dcb009250bc1068df1048644a40b5812d2f1e37b20abcd1117a20f9c0a4803d266e37cc2fa8dab015237d4ba9840b0cf61a142e880bb307e09bc14d8853142a227403f96a9041a064c6f840a99a222f44ba983e7007a1a0c33980a9086e03c474481571c16097c6ff82b5040207d46fb97f11be5097e0548d1102ae36ac33997530d0610dc205844704bd0ad600c81571a222f442e98df7027202a46d580d300620f9c33997530d0610dc7448e0b056a011c6c745d3803202a46888bd102ae36ac069803107ce19ccba98683086e3a2470580f1081600f45dc942d1b96012c01f804f307e37b46ff8853025a59ba0abc2b51a222f441f386732ea61a0c05484371d1200643a285d10e5e055c06980cd1b8e36a42238ec3177237046da8cc105e217d4654848f0a4e174a0abc8a302ae0062451c2b50ce634445e897530d0602a421b85d11b3a34744518dc126ee120423f851d2875228e6ce8d1d17f200640998aad1a222f441f386732ea61a0c05484371d12102c01e8db7307e029c0408005001621246d88a3b1146012cc67939b020238e2451c8a3088e37326d8cbd11b62377cbad8de49b63111c2258ef89b3b2ab46888bd107ce19ccba98683015210dc744840b003200f46e38db7307e39146f3804908965e3c690cf1f147638b268ec047003204cc01983cf2eee2fe63398d1117a25d4c34180a9086e03c41f3803d040207ec0fa8bf91b725fc46da4bf99a222f441f386732ea61a0c05484371d12) (q (ReplayFast.packedGroup 6 0x4cde10581c10392066c35784569c033804bde532f81ee5e22991c03101aa4fda989c0d730214c463b4856f0fe117f628196b10e8a0b8c2fe4ee382c23b8a980c5cf0eaa1d22978c56f1a121fd43fb891b2be121de019813301b220da2e9c1ff0ba500e60f8887710be02fc005800d00714b5e1ac9600a33f0df410582f0a31308c41ae829c9a1315bc4cb8d090fe9457e3bf86310eaa1eda684c56f132e4ff48af8d090eea2cb28afc997131215bc2af95ec9a1334248cf9857132e15bc3fa89310ee64622684d8570ade265c8af89311a11467ec2b856f132e57d496b919f1a1d4b5e2b789972bea26242af92d686631c9c19852d78fea1fdc49887190cb61f6c687519f8ade265c4985189931a33aa8afc6c32bc544a61f9961d0ac24dc27e6c20332593ede35388250e253ebe04a80b89f4f1ce4ab94f4985b6571a793d9470dcd3c961549902947b1f1451e4f1f9e3e457c2cc915c9e3f166c2cf928a9e370bfc9fa4f1786be5262789c1870306193220fc69f083d3bee34c8efa9e1b46ac8cf85f5230520663ab852710323c2e3be87b89e0f0b8c7474f0381d20b4277ed9e9313d107e018803707e6158420f475f95420dac3af4efb8ea2178277cc14d300d3bde09782fd0232601499a415381f6054a77ad60d1ddf22544369826916f07c445b403d807a50ba326c03d0c99102601e84089dcb00f4b6d4ee3807a63e22f5c03d0bd51c5e01e871697cb00f45f249e3807a278a4abc03d12ad098e01e82628bfb00f42fe4833807a20ca76fc03d33693b6e01e994c892300f42484651807a1942765c03d33410f0601e83c092b300f44ac4ec3807a4bc2259c03d0965334601e8cd09d7f00f4a194ebd807a5d2275cc03d28453ad601e942c868f00f41a34acd807a2b32759c03d26213aae01e973c9d4f00f4b694ea5807a5502751c03d2a7d3a8601e96d49d3b00f4b1549f5807a27d274cc03d29a9287601e8a1c9d2b00f4a3e42c7807a0b1a749c03d288525a601e89689d2300f4a154e8f807a4ee21fdc03d07f53a3601e93c29d1300f499b4e87807a4d0a741c03d265d00be01e802e80ff00f403f4e7f8eca0dc41b492c715420bac39d874705ba0b7c3ac87b7028e083c32586412ace061c00a816502ce549c49083649cfb09141208f489cf73dc4121919a9cef1d44a044d258d321d3caa28d25276d39c63e599709cd700f43a082e305c208ac2fe4e678e861ce439f87313349079636c86d103c9398e01e83eb283104660978118956f0f5c55b4e5f859251d2721c3f91c85396e34e9a08835300d40d4462d808e18b2702c6a11c0938061818e009113033c4444e598e8e4d625e3c035178d35162b78d449c831d447204e3b8d1238ea6eac0471ba9376e2ae8dda952b1f3c54a48cf8d8e233a72bc74d25ad394e1e4981893bf0a0c4ef4e4f9042531a725c5852c3139261b094149c270d847094e458eca553a4fec76513f927de3b289f69c871b34cd543b7879e0eda1d1c6af074539063e0958a82f71f140bd4e3b8cf2542271cc6bd270d38d63b298ee9c671e1c9b94e2f8e9e5c1a341c67732e5027e341809e8de356943784e13844e504a6e0c03d07de084ca214d47b186165cc944a1f83fa5e524ebc4110012214c0538005001e3702316c0db0c591d4ea6694c287fb0124027845b13ae1d4c2c4804f0092100c22e86d30d9a1aecc4f8e21138226f44d189c9138e31544ca893b129a287c4db8431072e0ff44e88d470e961aca6a3c4030092013c710845d0d76627c4d186cd13921b4c4e38c55132a253450f89b708620e5c49d8d472d9e270a6a3c04f0092100c22e86cd13921b4c4e38c55132a1aecc4f89a3129a287c9ef89b687fb1a4c1fe89c30c1e1d442ed4a1f88d21a5437586e70552183430789a1138629444d3475393ae01240278e2108b615ac9768a1f138226dc4df8e2f0ea627446a38e128ea71d4c4e54e2f937e26dc3b48e13258a2742709d393280a1fc44e386bb1c2538b6369990c9c271e1cc864a1f8946384c1fc93df009e012422e86d31c4210c41cb93fb13ae116c2b589c31392271c4e58a1f2db9280ecca8a032db938a6251851d1bc9208e024804f1c424b123a9c8230ea5389e027804b0f021474711c4a30a013886338867708b9387607b8e1b82565aaa70bc72b0e62140270ac06d13690ff61fe93de9c27013c025851d0f021402707c13b02721e4a705c9bf0abe2742703c59922d1381610e834b2b7e1f72451c1931145115e22b99da9c0309b40f8887685e31d941784dff89d255ea6fdcb3b166a158c5a244f78282048409284f72d6937de31d936e9beb091474a4df3807a4c4a640c03d190137561e78dd490c3218447080bd001e0ec26f8c38707920e6a422c03101ae21126f7c3872fd537b606980db1eed37a63e782db2e65379e03b80750cad37963ab84bc9bc70fac9d64de18eda142cb884ddf84e209bc8e34ddd9f6e3ebc1368fcc9bb711a4a67856d273a24accf74dd797062c9c1ab8b3a9bab00d4aff4dd38eca5c1208dc1310235374611882989b9f0dacaa84dcd807a01fca1682130f6d372e01e804b28e5372606880c09b8f0bf4bc342ef807a1d9417796d70e8e27d26e2c6390e19370e01e92f10701370601b841107a2542a6dfc8212ded269640d87b6807b00f44d2876517c665aa6dccfa704de) (ReplayFast.packedGroup 6 0x1c3e687cb0e824d3c649485182662142003cccd2e0e14fcb93858b1e12167c78880db026600cc0bb97f5110a001c07b969f1c563c843d6855a9bfb3334b8384c51bfa3c242cf8f1109da38ac07b81332c0937f626281330b2a165c78084ed1c4a56fc07b9606999b14fc72e8e690b1e3992649cc931ead19d629884c52f2d156e1f084ed028614c229fc53f1c52333478885991e3114fe2ad853f1c52162c66683791bfa59cc3d88ebb0f5a3c8433e86751d521c4437283711dda2cb4b0482fd1c5537f63e5867d0cea1f2429583ef30aa20ba666c53f0f9a1f2c694455b8ab638a25fac18700fd1a2618c919e8bf70bf4baa453f8a7e38a41b8855b9e3a163c791453f8d0e19f422f80e108b20eeca9b873f0e6a156c71485fb1bfa163c2c98e1f1c7a13fc0a3807f1d8a3bac70f858f0f9a1f2c344867d0cea1cb43e4858b1c7e0b54a3b947d17422ddc5ca8ccd17360af414c87792b1e1af49d78aed171a2fd429f8e409d8b03843e587410d1219f433a87cf0f920b3438987112ce2535414c837705e209746658ec50f961f3ca3c4e3f8f962cca70fc7cb0f9e2d1a6fec5fb0f9a1f2c3e48ba116ee157c78c45fb8d0e19f422c83af2a6e38a46fe8eed1c3e0d641ab8f231c7e072c2fd8b2a9c7f1a2433e8af106f20a6270fceed0f9e2cfc79185fb06ee3aec17d8b1e9bfb13143e687cf0b2615bc59c8e3d1c7e387cbcb8dfc9c7f1f343e78b3906ae2c9271ec4ed1dd2295471f832b1da538a678487cd0f961cfc39a86870cfa34a42ad8f050a0a13fc71283e1028e117c3e687cb1a521cfc343867d0cea1f3c39687c90b16038403f8ecf1c7a53ec0b38097086e3a640b28f0f1c5213044178711005619141d64ecf9e1e1f3c1b883771dce3adc767832b05fa2c7a782cf090f9a1f2c69486870cfa11642768f010b1a3c12b94c6870cfa117ab93cf0f1cea165c7915713881e5e9ab86c7cb0f9a1622b45c3d1070e5a2ab84c0d7106e5134bff57078cfa1a1c22c57058db60d92b77c253322146ce91c8803247946b68d991ad03fe07c48de51ada36646b40fa91e4a36707cc10081fd23655b6e8df81f123cd5b5e0fa820122355b5689081f322755b4e0cc9360ad9f599c05c56bd8d1a154469d56abacea37c2b54c1431dc95a7e1009932ad3707e418b56958e561ce425f568d850659be10281e2a9775914195886f11aa0d326e3c12b05fa52ec6e35231a3c648c4372923e987b0b8c72c4be999e62e5c5f48c3c9d3b1b4c3e792db1d3a1cecc864f0786ba54c454a974d1e0d00e61378038a94f04b4095900a9a7334e40525285826a21227bad4a7250a3dec2078f74a50b10442099284a94f4a047bb8415254d39ee1ca8eb893af0f444eb4dad9b5a529c73d5639874200ba4d2c73b0e660c744d2563787ca125ab17c73b0e661edc323864900fd57be074962e902f0d2c10e86a12bde0cba2f5c8170bd558ae2df85bb2c3305140778c80ac03089c2e7c5cf0d621a32ae1d30d25920b541ab95c28fe71a843f955ff843a0d2cb8655a3ab464f02afbc049007925ee3d0897b2cbd57c612895ed83360702af1c67d0d0e1172aeec097013a0a72aedc143040e3b940f39369313a180aaebc0332ee957362f398732f7d5716021875b017a000441b428583320a1402683e90bce4d44cea83fb2f9d56fe07b9764ab4b5ad4b96558b80f266a2ab4d4f10d1953a601294e8a92306840f35473a92251cc1e2554f826a04e47f3554d8342182aaa0c7750ee21dcc6724cdf86aa0d6466f553f87ae145aa97c0e300fd3cdea978f3701aa40eaa97c0d701ba3ccaa84c5891b6b1b5c6da4f4b9a523d2c5c15507ade6521600c9484a9e3068c11c94e980460b92a6ac04d041201fa50fc139143d3dae0ce81c69cfb39f47b54f6f8912120c03f4c939ede15bc2b88c929edf326c2b98c949eaf32bc652856d19313d2ecc08b6a996b3dbc65a8241048e3d5a65accb51e955336b4692aaa98f080409c95db062d2f5e03b807d05a11e063c08bd6a8ff2cb41ad8afea32f43fc88586e5221d3dae8cb82431ed534a66948b770ada2da2694c5710ade2d6a67ec5970b2a4a82666cb83173611a45ac4c47960e0d6c5774c1d983a34a467e8355188d3076a3f8c1d06b63332a3fc35906ae3052a3cd47f28ee51e4a55d477163d51fe5798bfd28fb0d5c582547986b62d1aa3bc35906aa2ccaa3ad74f03920af414c43058eea0c12a39c02b005a0b92147c28f08821a32a21c3f30aba15223e9c65f0e3a1f4c2a2543b803261a2a1ac6cd09f150ce11a9628a85f100cc03542d816205c238bc2dd038514be0c7818d285a193429785b50e2d50b60c7818d1d561934249973e881307f4b8a4407880e1022250c519094150ae00c87488bef19e496244c78eda250449c95d70bee131c3c754238d8a6592a0cd3d5163a1d7c9e854158e9e248c49c85dd0f22069c18582f0a827078c10382090f6d5026814837120111d8e96286790ec5500e24385c4a78701ecab453b9841e085417853b79c421c4a9d6c6bd197d188e34a84690c454e6e34f96ef299d4e2e1e9839a98e71d1c9634bb5976a0d2c6394abfb21a2afa9c3c60d039625d29b9c12d02ed4dc6d0284bca6df2a841b5935aa6b3147428c8b7e989f1b0c35f8c4e8bbf177c1ab835b17fd4d2e108820d04b54d0e17882dd03c5)))) (q (q (ReplayFast.packedGroup 6 0x33c43148d5800a05b40b980eb012e0fac0a499eb2be61b742c581db1d12421c0ff902f202e03647fe812d056a221444388b511aa3a5411d82b11112099ca7d8f8e91ab102c215906f07aa00220edc09702920fac2d987b12dbe3b9a04bc17302da0244ab984bb0e8e129c1f2842b3092571c1d6401182665fe2002c0110dca001404b8d0511aa051c3b2934f05d61d1c9b881db0192033c06a8fbf1ec201244fd97b305de06e405c41db91aa00443728005012e412c91a81ff06e2387c7149219218246e4c138863060609b443386151132076a46ac0110dca001404b904b006607fc89c94a10266044c436849d245238f49a7449d808e359204bc8d5000a0a8c36e8097093a3b04504c76500322a849a7873b0e8e0df43db95730982274cbef96b708524bb4a5781712e0a34ea24ec09701de1b7446a8d052f5e51942058175000a00440ff8765269e1d0439d874706e2387c71484c12f925adc0b8849d1412033c06a8f2d009211341324a098dba1d949a7874709825adc0b8814d08520b7416982eb3046141c3728aa105462a7460e80690092006c4da81c3052e0594130892129a208642b585a7125a4b9419b947728fa282260ec1710eca4d3c3a384c107420b7439d8741159a099417786d7088a112404085051e9648547b290c5048a34e254ec6dd0eca4d3c3a384c12d6e05c460e8a9d0c1e2a7a60ed34f0e8e1d04550826505de1b5c36d844d010230747de965d217d12768238f352092409c12280d5093934164cd9572812f1b7446a8096999b04cc089935f056923563b28019000a004437282a333d6235491a8eb72096341466685b70b621ce491692312b4a430475dc4cd2f2d341600886e5000a412c2c591392942559246ad9eb0b161d9400c8005002223542dc85b50b5e3b048299679246e4904ad283db219203dc266946891ab23540b94aa98dca0a8c7bb92571bea465a4cdc747269d23563b2934f05d605b43a380912ae61304c24852903722944c46426585be1d9426080190852620c4fa4097a69e1d1c7734005802207fc04b8135022621bc46283170c2618743c588d51bfa4d3c3a3873b3046266c37282a30eca1b74ab984c11d76001406480cf055e099477396b72c6e38a4a3283a108525f245548ea715c509961328e1f1c52341417e82ff238a0dc48ea4d05a156439417d837121a509960b691411f460d44a7d87d11c7d0016008899b012e4d3c3a395731d761d9426081ff026a044c43788c5062e1894436885510d200cc37286dd04ca4fdc6828047000a3bac77396b71c3e38a479e90a7048a0292775d34f1dd2387c71490aa9dd338f48ae4ebb83fe37f409a82eb0dca0a8c0c599eb02da674c77985b32796426c13282ff019e447c7d18ea985225b924e9c187092e58dc75d49c587b65df204bc6dd00221b944cd82a3138a025c9a787470eca13040b681711c3e5adc7f9900120f603ec77b837120c5025e3b2934f0e8e4dc4260957305460044372899b138a0bac36e89d302e6061c0c18e1f1c523aa406780d51e6e3ca479d97af0092025c1774ea983fe1b9436e8ea9008604bc77482ff1da640ba774c9a9135a5e8403f861f037a2ca2769c2fd05fe5022754cff31ffa3cc47f78fe92f5e0dc4122840b1fe21276055826d0939274e0b396b7202127169a787470316674c80885b32ae5266e09c80d9002207fc9a782eb1d52010c4e2899b04cb044c431886f0c4a09924cdc6dd0dca57449a7874702ea07fc71e8ee720e241ec1e78043269e0b74c1180d9154204e40ba817727f222144d4899b135e2304762831700da274a4e2c73b027205d42c594c71c7a184c3129715138a180c9b386089d5304e406c8e69269e1d1cc11817500221b9436e8ed31d523b9c7f94ea9a69e1d1cc118ea89dcf1d940b996b709813b4ecf595730a52048c7fe85b31fe506060758496802300440c0913b20a23b3e06c8ead826639a6bf9811283034d3c0088e6903023ab42c58ece9d5b04bc0fe8ead1bfa609c17f88692242220c15a4ecf8dba04bc0fe87470eca05cc2608e3d2d6e3b3c0198dfd304e0bfc4369121239e18b48e94ecfa02a41e483f859d1d5b07f4816901505fe3ab20c0c011030205b275dc3eb097d0606008817303fa004436e8ebb026a044c434888310da00cc9a787470eca55cc2608e3d2f3a428486f80d90c5a0604871858b2d6d3b1640184b332f538f60278e3c9d774d3c3a398231ff63aa6a2b95729cd300449a7873b05d601349b3931f0c0638f60b98e3d02d9399627a81269c7f0dec1c18361105d38f63a38765012213041c78eb8802338a40084e2b8eca4dc4c1295729c5301340c38183269e0bac98f873b0e8e4d9c101860300fe3b941ee9598999b16dcab94011999a004482891bd18ae487c1b8924298af0c0cc014011999a0a8c8d680111bfa0bf417f91c906e24772008cccd205a00448338371210d004609782ff266a22f444c826d18ae004477b4ccd999a3fec70fc13f1c13608c0904dfd826a62e2666c1833046048485790f3218e0dc4bec82fb21ad2ea680a8863214114fe3548ba8800f3334003853f0b2e380a29fce09000f3334b83853f2e4e162c0038dfd1e12167c78883e10f6205242ad86751c5537f62c585950b2e3c041f087b10292156c33a8e24800f33340038ebb0b2e3ada003c58b1bfa) (q (ReplayFast.packedGroup 6 0x138c872812b008600cc0d7925703fe01741519197000a4a841ed8bad055f0abca5d836924e1138e4ff86e50c12025c83d805d0546465c07c811110da22540d780e7000a012c6668d39041a138c7154d39a4ae0bcc6e98d3923453336ab984a909463ca265dd7cb08b527fe0d780e7012e01741518609232e00140a2908701f20444436889511c627fc65d92ad01ba4af48798e01041a3b9494c83cb1bde218c94381f107ce3332700d2670eca0bcc8d58dd58e8e0904b069371199b3a24a4e4cbb93fe025c304908700ba0a8c8cb80f9022221b44718895035e039c0028145009632ec95e8ccd1baa0834c1296a907ce4a646f792869bab499c1798dd3235634e616e82412c1a576ca4e4ccd878e0f2c1e88dcb1d124a64943820d09da5f2c6e9989c9977025c30492ac93ff025c304908700ba0a8c8cb80f9022221c448881af01ce00140a2957309761d1c179820d10ba32ec95692bd256e4a648798599026e0f5c4ff4cbb800a06bcab984a3095205140914acf8d723eba42ec04f07ba01fa02ec005035e051404b81670c12217437281ff20f63ddc92b80d5048a527c87288631a720f1c1e7861f01064a3c02e8fd9009e468c070820d00fd21767bf908701aa4ab495e926708260914055885310d6609c08890f301ea0482304cf09035f025c0d7932d01b2182442e86e51d5a41ea42ed2ad0b3a4af2304d32d0c121b94666907a8c134cb466690868c033fcc83580431e090ab6a48931f05e506be0b681730c1200143d88149012e02440d7885d0dca40443008acf213619d43729011304e21b44718867113207fc3b2806b078e0f841f3937110c645748ab84a709523a341568df11dee064430781d7223d2b3ebce86088c03001404b8609035e2174372809133d614942d594a9159e426c65d8e5d20220064bcb980309a60c0c8ae8ee9223e013c1798207266206643008e8d05d12b3e0028ecf0c1121763d8814922d640548bc979d2142609c43688e310ba19d41e383e107ce45846f7915890bb0244cf585250b5645f442e836b22a5217673690150eca0064bcb980309a60c0c8b09121040e4cc430083bf02123bda0d7c609000a1ec40a4809701b2217437281ff035e37545678e0d1c02218c1e386749c03006471290dd1c7a0f8429884eb2bd1375606c8ff3025a3c647008dd5110e05da700c12d1c06036404887b11e3e40ac7008f1c9e3f1d9400c8149009a0664746937105d214c43c3931e9e3304b40a4858b0a4a0ad4440944d1e323c761b590629bab0bcc80f8e3d1baa41c278cc12d01b238048158e8901be3e2413880c0835f1b9406c8097000a5f140d78133159e3c7c089855b10d24a2c9468883307506bebe281ff0dca006482c90751c0641dc2c880571106224476784a309de4d64174861d203e09040d74ecf829257ca42ec0910c12001404b8f191d9e2172706c58b1999217606c8609012e001436e907920be41fc7fd859d025a0ad44408883289a234442e8e0d0fa2648c35a83512c4e0aa40608f8c9c1b3fec096907920fe167415a88870086383406c81491de60dac78e804d1e4207dc81082e703324c7c74695152e665982790c76530723c8483682e7263e12d4993485d9ff604b404b907920fe167415a8881289a036400286090292149442e81f1055640b40608e8901be3e3242ecffb0a4a04b483c907f0b3a0ad4440944d110e03640a48f2106d63c7474480df2dca21747c64f2185e6408471e80350c5a41ca78cc0d901223ab478c4f1f8b16559278cc04b0eca006483c907f1c1a167402b888111d23cb426284a309de13b43a490731d720e14c064eeb8b3e54fa75bc24501551826304817299770dac8a5460982da025c04895732cf212ec25384a909463bdcbe58eb70dca1824996907b159e4a3a304ceb70dca55cc2518097000a3cb4b3c84bb2f9618241b58cbb1dd63c64567909b223e45948a585f5099e0c0c6724acf806607fc06c8133159d3c6678f92889d6f025c75b9087265a3c8c6664eb7812e3c84ab984a32cf212ecbe580051e5a3c6475b4f239e4616742cf92b09e474a942cd929e9e333c841b58f231e3204ccbf94f2d828257ca794c141024532ee1b58eeb199a426c8ae935519764592775d01120563bac8318ff301b23802791ceeb1e393bde0268ef69e43036406e916a9e3b41e480a8ffb205a419c06e8e009e33044cc13813721cd3c46cae8880823b03dc08e4f0f879e218a1c9c39309813c261bb80049e0b04b401b98329e033bcc3d8853106d6603a77bceb9005e06641794ef3863a20ba45dc8bb01793bae096813b1fe93ade99e917322c20f345d44c1db1c202bc7464097800a0a8c36e809701de2a740b88c1d1a0a0fac24b94651acb0fac0778145063a0c64bef8017002a01fc9768165003e36ac9ec81c29a0b2a740b880ef028a5b44ab984bb0e8e12a41f2963705e65194106801500fe007c0e193d902c930760c58096953b03bc0a28765153a0fac2da84972d6e519405b84c10e8e0bccb14820d003e609254ed57309761d1c25383e508560bcc1d6820d14a2235600a9848812f001436e817301d6025c1f5814911aa3b9c24b874728ca02dc1799629041a007c03f48d58dba00140ed8097029205cc075816d0b1667acaf988d502920fac7448319199a57dc772933d2302458c8518fa9079e) (ReplayFast.packedGroup 6 0x5b404889ff0636025c02480df2c4e2b4403f94652c524dc401484a52f0656b4cbd40978dba025c180805d02da02444ff831d063610ec00284d503b60a54784443b9dce0facb6f429582da0244180809700ba27fc26a81db06360c7436e8ec32bde03a420582671dca10ec14a855b12963ab42388a35819a3f624a5d0a31f5245b4c1396551b91156e80b90810b3a41ea14ac05316fe156c0198cc921463ea48c0916d22c604ac31286270c26034414a455ba02e421c7fe907b0c4a04b451a443b9dce398c3a3843a83b701744ff831d02da025c00286dd06d60dd40ed855b0f96574c4f684d112960b6c6d5815926de5d3421d86792c5200bc1d295b889a327b42688ead1f42424c89591310082529c07b846f10924ce40fa8f1f2231252e4a58b7e93db5854b088fb492971b843138625129655944319092929740cc7f5900b0086529c9fc89ed154a0d2c52d46e1a262559482146df8c2665fa2adc6dd03b60c7404b8765105e648c96286ad1d2a5f4c260814f1c41135618d831d02da1b742ad95f32f8a128c773845a89a340fc81d859d20150c0602e816d012227fc04b80050eca162ccf58527142a149429495f314a60b9c21d807f019203a406f80eb1c0616ac1b5808910422eb2044d5651f4244b47269093225644c44a5912f07b21b8436f97972cba134404580891ca2449c431980309aa253c3138301111a1f5c5ce4bada08640ec7f5900b1f06410481a83d90086529c0bc8d4711022214000944d0eb6211c060862706b62e7a529c2f314a62b460248d3894a7025c294876505e61d1c26084e305ba36ac6e9816d0b16017404889ff000a294c70182f30e8e1d942608e3d0dba3b0caf78427313d294e2d5997b0966154c032936293ff1d94175934f0e8e0b7426081c328ca0e947678e94812f55cc3a380970c130c649a7409780ba025a271c3e509c5062687a8fff21fa4224b0897ec812f55cc3a384bb02e605b41798091012e10ec0c48077074e3a5221dc01f00ca58a4a328e948313129c03f8e8d016a06dc1d64097aae61d1c18d934e80bb1b7402e8097031205cc30487b307de14b4ad582eb041e194c0c394d51d061b4c21d460998e655ca0c4c765016e02cc0c487b307de14b4ad582eb269e083c3a3807f09820084b794189aae612ec3a384a72f7e0bca04bc09700b906160c2818900fd025e3b2831d258e0bac3a382dd0982179cab3405d8dba017430480972cc62804ae382630e7638b24adca1914a625dc56846ef87de14c2376c6ef0cb61bb23a1c6930e9a256c377405d9e3a1d0c00286dd063618241f789ff0e8e128c17985310b16062c0b681732bde01745d694fb1c0527fe3048a012cc60c6c10a87650982593c71282f30eca13041d58ec313fd3c7636e809682d75bec368816b005d3c2689992091c0639b62ce920292b7256c3ee4e039f7644cc82288d5819a55923a1c6dd0e851ebe8fd904521765f8c90647438c120fbc3b289630cb2195c04b81490f5e13043a384a305e614c42f281b703161d0a3d7c60907de258c32b86d50cb20064b2785e305e639b43a087af310605c204bc765269e0bac3a38e02800b025c18e800489c703ac46a4005800a025c27184a31e120fbc0a485310316138c78484b50dba001404b96632aba05241f784a30a621d1c1798173175a536c74a4f1986d2560a784c0050dba1822271c005012e1b7427181451c4b062c0c382150eca55cc26093712cc628041d583a52c864b7c0d783fc89c7001404b821505461b74ab996631402052427182e713ff4b743b284c102e60e944ff44e38dba00143b284e3098127fe39d8e2500ca27fa712c3e925be0054c8688570171025e4cd80968cbb197424b47438e861ce439f86d51c4a3a340b5c095310605aa782d49b0ea2586a73dc04908a2115473d4ecf80ca3ae2736c73b0e82196432b83a50daa389404a8eb89a730abcb134097800a3b3c04b8d390dba0bac10783ef15420a8c3b280711cd93c060978ffc9dd3442c9f7916c9d9f025c9a78d390dba0014175820f0e760fbc15187651c1a3894736c6530bce130272ec2ff2fb1389636a990c80e33834b7d80709c1b0e0c0a38bf49c07593c2604d39812e1d9469c87b91c031cec9a74d3993361b7400295992c9e0baa3d7c73b07d2643475c838f074a54443054097800a025c69c86dd0f5e0fbcb3181491c021ab478047af8dba00143d780969c0316dc0b947af8f5e182235cc5e30d7137d609a97d7062d3756ae082b09a73001404b82a30dba0172666c6d71f5d2eb603b8065015a635c0db8e8c9553033c7d149ff815a3ae202ec7af0c120fbcb318a01029227fc02e81bf036e1ce425185310b6616dc0b680911d1a0194c868e950cfe4f7a4ffc76505e6374c96e873b0e8e0b742608377074a05b4048802f00ca643442b8e948c1355cc25d874709c7593c17942af85be1d1c05889f4835f195cb7d807e822310acbdf4097800a1b749a782eb0e8e01763b2957309821eb4b2740058546025c02e8609232e00140d786e520f603e4088886d10aa2aa20d7cf7f210e03e4088886d10aa37d49334005812e01741518609232e00140d7814501ce27fc37281ff20f6495c01980f9022221b444a84e321ca04ac5d68ccd041a3b9494782af0939333692b876505e637548d14bad93fe1b94304809720f6))) (q (ReplayFast.packedGroup 6 0x81403f48e5a11e424484c81930bb2103c0d688e5073d2fe61e883d9079641b4be59072975b2eb482881fb20352eb60fc8201204101760f6805d055d2b4671f97828eb34b1c39d8758953f57cc87f4a9d86d60d84b7282ea8dc35b9437094fe953733f4a664a358cf208bc11395b89423218c5e98a0980823e424ffc135026e48da4e9c0d701963f624e2c201138926968059119226207d4529499b87de1eb40d7882e92b7603c298492f81ae036c7a246df8dbe2dfa33dc67b101521668b68fd920f6033477446e185ba0bca32ec9f3313d188604198c28c2f036c51a44d5a27a36cc89144d183e637d2180c135026604ac84a42afadae5b52132c3d10735094631386210c2e364a0decf771b463f6204bd78b014a020c7e84089809254ba00ac01501710176026807e807b5134b1a4005800a1b7402e803d14a20224ab982650e8e128c0b9817105e64d3caaf818b03660dcc1bb87af1a0a38b2044c03d0372017452886b50032001436e8507011211941f5809702ea060c0c58187305a3b94afb807f092e005402680b70d6e563c1fc81710cba053425a81bd27ae4f646b282190d02624c0b289b5269e181c2b5892105a6256c34982510b4e24bc496894d25ca1bac19b86c10d7e0a56a3e8c1a84a301fc54d8a4d1422375c71c8a9e837b0dcc550934f05d605943a099d50892534204bc08907d600f40dc805d14a2001436e8173016e02cc15784972f5e162c29495f71c05022601e81b900ba294400287650112060c0c58187037a649412880970e8e1ce425184a5269e3c642c48f4b241909463b28377134a4d3c0b8874709824dc4c458e2a837b061c0c58183037229443b2837306da0de41578aa1269e608c0b8873b0e8e1edc9b88531002a3a4c0b2972107f9022601e81b900ba294435a80050eca05cc0b680b701660abc0de858b33d614a429285272be63b9414a807f13da00844cc83ad1e121d1c2d5934f01120c020dec03d00ba29440b980b3037202dc0de81b3055e1ad43b286dd04a21ebc9b8829502922a8442c838284a300f402e8a5102e602cc0dc82af000a3c24002803d00ba29440dc817301660abc4f680b7037a09440d980af0d6a1b749b78859063a0c6c26a8ef31dca1f2c4f084d116fe1b7c37048598eca4d3cc11837b0e8e13049b883ad004201fc762852d105d06e60dc831905d51ebe02489fb1d190abe05b82530379099605780b72ae612ec25384a91dee0eb40358c1c837b1d9417982eb0e8e052404bc4c126e2622c03f403d80ba001436e8097037a1ebc0c588591336060c070804904ca00f415781708f5f025c0de80e113a655cc3a386090f5e4d3a4e9c097037a03844fd80c72b5a1b7471e818300920174002876513fe05c452a8a09208a3d6c4e9807f26e212a45fc49d3831601f40f6831913a6608c3c5816525da59ca504c1712b5a062c0ba837706e22694c118e2931fe07b40b28679284e59a4417878b141200c44e98feb2076410c79b903100860f6452dced325a9274e6fa91e523be274c8594a099e6637d47a849ff81c227ec06386db0316060c02481672c4e0abc1fc82ef25823b9403f8e2b08b20ddc1b4851b0e72202c2c4431385fe0c4a4e9c0d713fd06f604b805d000a1b7454e818b02e206f442c8265133755cc682899a84cb21640c3818b0eca0fac24b9465324635949a798231c520bac3a0874705ba46b450484c103860e840348acd04ca1b5c2228449105e39643c58f4b10d741046fa91e290b3062c3b283731a724d3c175874705ba2b444e941bd812e2a7402e80050dba38f40de95730e8e128c733934f14b60ddc4358858837b05c402e80052f3a06f452d89a510d641124d2c1870316060c3b2837706e22a849a798230e8e4dc403f801507fa05944d297212ce5296e0028f5b175a0ddc71491ac837b0174002876503da0c643048bad05d61d1c63981bd098238946398031199221b442a8e4d1b56102c0a78e5123be04d452d4e51b086119c43190b69c9b3ed47dc89ff1f2938f60c3818b0eca0dcc1bc8d39269e0b4439d8747262e55cc9b883fd1d252166639903d207640fc7c183d70b32104c42c98429c5b41144358f5a98e7032c06b8fb490d731cc429886b304e42ea712d03b207e3e0c2098dab80620104c1f885310d633247f5903b208640c4097969e9a73082c10882ea9993609c089813521652eb65d68f3298e73eec901984324112eb67958f591eaa3cfc06889fe953b025c02e86dd01ce060c1578bad0f5e2a7463947af86ee0dcc0c58183000a5b44ab984bb2cf2128c733885d0f5d31ce04b805d01ce060c1578bad06ee0dcc0c580050eca3b9463993710a361ce42528e670f5f3c642c487ae98e7025c0c180e7055e059c02e8bad06e60ddc8cb83692b3e001403f89b506ee0dcc8f7832b26492eb63b282eb269e1d1c16e937103860054a3280b8855f1d9403e80690c120c64157874705d613040de98b495a351940e14097812e05ca132c74704c92a9629b8564812f025c03a80690c120abc74a4097812e05ca52dd201093a47e2529d12b2262424c4ffc3d910c5252e7f9859d1fed249e09c812d1fd9156e2ad92070b2e47f22adc59d0b2247fa21dc29f1d290c0681f903b1fd6410481b9039081e134cbd642958092037c03f41db9ffe40fc81d8f83124e410204bc05d0eca) (q (ReplayFast.packedGroup 6 0x3b9c4728c7303552f8e00b997a8aa71b742a94bc78dba206c410811f1006252c1bd80e900ba15d43ff95d30572538c15e8ec31dca266c35c89e10542079c014895b124265ea554c0d9019a3eac7dc85d91f65294e529921921a60bfc8e248ff99de340c67f88ff1a01294e52990c105f642aa529c2fd060646e2508c2fd060646ea4f6c55f1661279617e8303223526965c58b8916da2e1447fc55f25c5154e2c3855283b72d340ed8b6a919b18749ff480181d21cbc01280af31662f5cac58bc70bdd1cbec8896ef2ab5047e02e8bb9023e0dacab5411f80ba2ee408f956a8aeb1ccc5f1411f80ba05b45dc9561012220843e586dd10020d7c4ad84c10e5e047c1f580eb2f5e5a0405b967b099308e413fc02902c9047e36e88212ba6206c1b78ad1119a05b402e835f12b6130436e88212ba6206c1b78ad110022ee4ab080910fde1324af2845f08b6059433b83e101ea047c13f818902ee220444188ff10d2043c83a90770b2215d45a681db8ac22e0208fc11f03b51326410800510ad076e3b086dd03b6132432c94fd2d0d256e25484a532f5252e1f5895a924f15742b18b7490af2c44408c46916151ff61378af48d7319e4a8b42518dba193c60e82512275198e2388b108bdb021c45d45e380b2036c0668fbf1f963e5c6e38f888aa72f5cac5853089931b7408f855303b6195c264864e8ab7588c4418869304e5f1c845455387de0fac08f81da8a0b44dc80683d110c513263b0974a878b5d3c05082f483b70f140ed446f808633f2233c1a1005d0f169a4935714a636aa1c8c6d7067f117c22d840107890ce606d9936855f00dc06d8e388557010c68241ab88de284202ec05d016e02c400c87cb03561ffcc8384b7096a1fec3a481a3055608e4002842f084e1f2c3a482af1ac909fe06c89ec8357017405b84b707ce12d440d80050356052419c980f104214c20d5c82100ba10bc21380b7003212dc1f384b510361f2c00286dd035614c403c8339067e02d405b837b04fe0b4219fd68f26ee5c0a19cc0190f9620043fe835f06c2641ca788748835700643e581aa855f041c0b642ab867e05b20edce2d202106ae738980f1002641c19c836129e105ae17d9090823f07944f640ad96fe2d743b68b7f1c5e2de202ec821096e0f9c25a881b000a0174056895b000a12d41f384b700ba1b7440d80ad016600643e5814906f605ac76240ad82da00641b788010aa6119c33197ce80bb1b74b5b805d1036589c0568e95053e05b4c07800500ea006425b84b510360a7c738951b098a01cc06c83e70dba076c233836b0cb206440d085d7023e06240bb888310d2044c4a58b10823f062406c8675055e047c00581ab1f020bfc7c241ab81b205dc441889113ca0aac154826f03564062157c0d90fca5d920c4c133124d047e096811f02ed02b6b1386dd2d6e017400c84b707ce12d440d87cb000a0abc1c8807500ca032407480ad053e379c32c87851ce21b441d285e30312042401781a305c25af42ad8b1083131fbc2c38188872300641f387cb316a178c66642af896e12d440d80051d2a03a414f96b303b71e1400c87cb02da04247388803067614140a797db072217b20c4c55b03b6042c0c4405d904201741518019096e12d440d86dd2ba60abcb2784c9016659b40b688570aa60dec0a482151335154e3e5880306be1ff41c885531a75132600287cb00321b74ae982af0d72206c25a86d71f5e0a7cceb8de700ba0a8c1bd8e3f100638ca157c05d05460f9c00282af03fe07dc99e9357222a0524ba780b31d110abe02e82a3003212dc1f384b51036001415780b302da5a9c233837b0292256a233c7cb06be1ff426442af8dba5adc02e96271d2a006425b83e7096a206c0028075053e0abc3c28e7109ca053c1c8951b0bd90e463e586710cee20442a9835f02da0424cbd42af80e60794157909b0cea4042157c6e51ca1079606e8aa880bb206c00286dd08ce20841f396b700ba0794b27911103f2606c89241e580b207b44d293571c5601340a480b300fd01760f6801907ce1f2c074837502d60174b53816d1d860abc03380910572093c12b81e52e461a341c8802e9c57016489889a52e9e4ce2233c82108cd2f1e10981ae9423218c806446f88de3f9caa78a1088df04bc4319007178e4022233ce2b000a1b74b5b8ed32016424c895886308de119c6424ed38dba006425b83e710361f2c074816b1da538ae40d8e2b10421b7406497af000a05ac639912a82d7006425b83e7096a1f2c9c0836f04261e0c368932702da3a54b4786590212093c12b83a50b9e05ac227954c9c5720847154ee7a13640448898ef5223d38ae36e80c92f5e0014773900b1c5644aa773c3e70192006425b87cb1da73a54762c253049e095c2f697cf0dae1a32007c0091d8a003a767d35d289e5ffa429c12f2019003e01b884710a61054bea800f2a153b1642996a09ca32ea41e591609c9b620c01745d59ed6071c2ea87489c7b07e4100918a9c730f44b8a46018c0241e2716d00b0dca4052529c46517521b945294e2b98e6294a714c1f91be938960fe8df49c0753a40b24daba692218c84d4d658f961d24cac868d03460b92682c047008a42a267ec04500823e4a664d18f03f648ea639c47108da3212472c4652692427c47290a0983b07e410091149413010c5044c1b809a) (ReplayFast.packedGroup 6 0x33fc1b68bb92b0533fe2c2805d116e16b40a386ef0dba332467f8c8e916f16140b68d0100ba1df4ac1852d0a561d5c2b5836d1e3237fc0c387b729aa443487692092366420445b91d89a03149c02e8cffa7a2076a67ecaa714f2157454c4beb8aba2faa553ca6d154e15845444cef86c20b42676c0e91b9933967ad8f7f0dca3dda671c58503b5325603580670a6131a68cb8c6927de32548224ccd8b5a59ca664c3eb0b5232c69e18530992b421c372907a89ab428c26a9012991f4a9c90486e52579320eb198fba924f0fac24b41db83b6249c5ab855f169531ce03f80170ca6007c172930097f318fc03f4937926e37745fc91f298d34cb4899461f8dae1f2c1558c51018e19dc01396eb1ae6187a631c55f273500e60978038983b08bc5664c0d812202e2603d31f29220bc238bc717269d30061fd963910c51ae600c86b88e2f1c5c1754bf984e646ba5f2ceb9269d2f8e3b6876f0ed6339245bc0f9116d2eee9a782eb0e8a09620d9c1b3005d00e617f8038975b639c4b3432782920c9a504c07d2d0d26969bb8bb89337084c044461f8dae187a49bcddf1bb923fe1fc98e290a700940e24685894a639cb3d9a248ce719cc3428260900719dcabf48018ce266222dbce8d0b6d0c0630e86131a9506260c483008d73597c219460187ce0eb22f1d68f0db2668a0e3c19b038d07a6348874f2e165c4202ec05d06ee07a402e8371301d16de3b09555005d154e3b096a283d3206c0f443c59d1e11720f4c1e900ba051c2db829f2ce654541f3807d2fbe0f14400899b0a0e0de41b895e50dae574c3e580050aea2ee44fd985f018e1144a7185e328b21ae4218829903961a3c58c884b0c021dbc58d884b0e9a1e3c4bc8973282220ecc9585532b960d2c5dd460198ca31ac6318ab518cd178e2b58bb900320014b138171196e00a408481e70ec246b44018a53141231a20f4c05d028e16dc1b88379078a20044cd829f2ba659cca8a83e707c201f403597df0a0e001436b95e517ca1174710856b0d160fe4a6e829d03d2200c8d68a530bc50f1602e81470b6e20044cd85070c020de440d83712ce65f7c03e83e72a2a001407095e501421ad44fd85751772031caa8985f1c92563c0f383c50052059447f8b19109649bc429923305fa438a47fc56b10072c644018c8f08d232b2401cbf919122f1c97146019036579436b86b500ba051c2db8801133605d42838005053e59ccbef837906e2384c035807d07c20f9ca8a8e3b17ca117405081e927ae15acb3681a7126e294c5d68c6711fe169c496883b134a180430e88032a8924de2b58937198e328c6478cad1bb6325a49bcbe317f232346008c89190e1d3449b4bf988d22dfc64d94bf19292f8e630846916fe33b4a5f8ce2978f323c641855f19092ece85e9211060646da12cc25930792eb681d980321692ea625a94850759212e36e884b0c3a32c252dc29d0d1611724cdc05d06e2603cb0445e39336178c4d24a099336319c47f861d134b41e4bec9232933740ec6fe91de929700cc466c13327f1218e0178e8d0729214e8d090792466480488481f732f9200e2af85631a8520063d686ee8e87605cc0a405d8c2a017230fd6bf1afd1856bce816c8c03366c6d08d948bc7178c1548ae30c3a2efa2f1cc070c3a30322a9cb3f18ee64f4638450582725fda13fc02504fd11e61f793f286030c044298fe688df0fbc32c988f00f20942007c415001d0e460848cb685870b0c954859125490b0e2cb859d25710aae22d83e10721017602e8172854323345c48613170909461f094b6823f0fe422e405d80ba047c410881b000a161c0d5c1490a6201f4193405d823e1ffc3fd88031042017440d87cb000a05b42ba801906f603a4161807b00f204a428f81ab08961154bc184512dd20ae4a7182832bca3b0c65b82ab0c164cdc9ef80f5269a11e412885050aa509469a4825083570b0c28f812900f201ec08f88030ff601741bd80190ffe208440d87cb0a0e001436e82a1047602dc129824f04ae0ae46f1868d089e06ac0f495130ec220020d5c4790dba11bc3059381315206ac2f1855382ee154c441861510d2044c5fc907883574d240d542a186f603a415180190aea574c3e580050dba3b0c16894e30542119422196812bca09ecaf8860b25ba180230ac61f0c4a18546c946018c02198e4d28b788c032c6456a8b1b161218743a142a18dba0dec07482d11d86102c00286b905425d3c23c92dd0cb2198c2f18177110621a40898bad0c02218c1ec83d120d9239666481f90402469a3a1c34b0e85218e0bb888527f200240208f868cc70014ba786dd25ba19649a48a0908f2102c58c866310c63074313913a90c7210c5e98ba911be403c30e839e8cc7198c5d98b128587047c401816d06f601742ba80191042206c3e5800512960b0c02484552f063a6415c94e305060f1c1f795152bca3b0c65b82ab266e03d423c82510a0a154e0c48c728a0b036c5298b0684a311e41bd8ec308165194155800504a2266c47285530a0a218c52d499ba2ba40448ab8e1b2135154e5888b0708e2294a161c6dd1036208408f8803129605b41bd80e900ba15d400c87ff2ba61f2c5e38553047602dc129824f04ae0b0caa884790d1a3b944cd855113c24c6c2378be3078e06ac0c485e318e74fe40bb9697175906aec54800504a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1012233caf328fa2bc21dfc04f2f920efc233461f81de5eba279d6c90dd5135658e8ad516362c243f98aee880b1c5c0e444019d02353a155c4f30bde02e40128742815b2b6c5908af516a22cd45ab834b1b5d01c618e8382802f1ae400b80e900ba01c4a999347055601c402e93470e721cdc39586d7015a1ae400b80e9080a54cc3e586dd09aa1704c3a861f01223034b778257049e5a8c34684011331187e202816c89ab4d1c39b953309aa532430f4017815a101435c805d00e254cc3979347002e0aae155842b17710aae4d29676802f01c402e93470e72248439586d7101e1ae405684050e5e54cc36e82ab07d61354a64835f2f06263c05c816d070665ec5d681491402005c4cc820d0aa50aae038805d268e1ce449095330dba170415596892c4e323caec81da8f57034406e8fba8e5f0a7c07585c0880b017403894c9015a54cc20246b980e20174a9980ad299210140b9461f853e187a202c6d72fbe0aac07080c7004e10146bc428f851e314226ac3eb196111be0fc81f323050e46099812d1ff906be099813920a502b6038805d26f5027e1f5843280e3135402e80710f56027c2bf8a090d721facbc184510afe161406f844b00921f2c36e93df003211bc0b395cf072200141938ad0813f1b7402e84d500e202b41f78ccd0f56006404f89ed283a1e0c0d780b7000a1cbc2bc835f32f51cbe4f686d10f96282423783f90d5e4b742e7d5ed0d1906be3e581090ec2214a04fc0190dba017426a8071015a0fbc3d580910f9606bcc889381049e62bca0e86d10f06173c3b08551013e1cbc19d965e835f1b74038801900ba135405683ef199a1eac04881af017201d414f8de70af250743c18856835f01c405683ef199a13543d586dd00ba02cc0488ac30a525f9c0d74ac380321f2c64a846f2d121d843588783021235f42db4a1d9d720bca42bc7cb06be0e0ccbd83270eca04221c8ccef05a20dfc67f9577064e0f9ccbd827f2b76070c6e940ad8afe1eac038805d0dba0a7c5048391015a0facbef96b70a621b5c5dc8149016e215c40540ad815a201c1c883f900e20174504829f0f561b7422e83e104a233340a480b710af33bc1c140ad80e20e44a32805d0a0e50746c9839707ce333415080ad257a46042ce92ac836b154c0da85b690a715fc23747ab80e21eacbef81728f571ae40388173199a0f9c21946b98afe0e46ae980710dba33242c2800500ba076c35c40718afe01c2079c2ff23b101c63be84d500ba1f2c36e80f307d601c436b85851016214c3d580190721214e26a80f300e2059c02e86dd07d616143be86d7030210b43e591ed070630843ab8d3a872306042169681067a34ea0b2c0cd01a63cba038c58509aa1df4079875700ba0e441f5958306be0014038931930fe1f2c00c810902ca214cb7a8d9490a7006c3d986491c191e9e2b1855d187d19ce6228c350ac230921c8c7570efa01743db8d9b06d205ca054d1f5217646d462b904480e31d5c07983eb0efa135402e87cb0dba0e44038968501521adc36b858523da34ea038c7b3263214b43ab83eb0efa1f2c36e837d100e0d7c002825b0ce60e0c10780ef0f4e153c03847a7821234ec0b280050d62214a1c8c7570efa135402e87cb0f6e0c74191958306d20d9c1af8a1d04b60424bed895b0e9103ce26a83910a5a059c07987a70f660fbc3be805d0f961b7442b835f070603a41098ced000a256cb7d8c7290af059c3d9837e8d73215c953439182e6366c07987a70efa13543e5801902120e4435c85850676001470143918a5a03cc1f783912df618fc5fa4391a6321df407987a709aa1f2c6cd8019100e0174ba2839123da259c69d8d731c410e463be87a70f960064084852d0f66153c39e84c1067600140c382e52a0e007cb1740f380ba1df43ab87b701e6135404887cb2b0a0d7c1b396c102122b0a079c7571b56161402e877d0f6e0c8c26a87cb2b061b5c1af8367196e5b041c880f2996f1edc04f81491dca11746298cb72d8204226d5cd9b00ba1df43ab8da186d21eda6cdc77d00ba560a26ac57f09a92aa689e90a305fe448a4f6c3ef0cae083cc2048b78dca4a0242cc19f03c5198e09581352191169e58d855b95aa0d2c58444d5916e15ac02e87cb0a0e1b743f592c10dae0fe40028171016202dc05a85a7141257ecabd832710b25f7c221844b2d6e10b400c8bb90d1a560c98b82392be233bc0cf92dd0c1611bc26a866305422aa42ad908690b31b742d388b7258253642378a09000a0174193957b0fd621643c18805054249fc92190f3257a0bf459289ed164d216602e88b70b4e1b74a6c846f141205c405a80b707f21b5cac1931719de5e0c22e83e1199a21622d3c8b702e202d400283f90dae15ac02e87cb0efa1d5c295852d2bf64c64bc18d9b08ba1f2c02e8005016a1df43ab852b0a5a57ec6cd850702da1b74b5b8465263257ec3be8757016a02dc05887cb02ea3c6400c87b72d021834a6a82390c16007c7508b111b422c4c2d386911e4d368635e86c115f9366e0278ee528e637cca9c4d959b5a2b526c9d9051772202a6bfc6b704c1359609681392191350e87990bb0dca4392682c6e524fd340e81d91df1b8e47c2680c30305fe4882634d0d921620bec864485990b25844634407180e231ca67fc38106fe03a475a48b782da22dc02e8ccd07ce) (ReplayFast.packedGroup 6 0x2914637868d0472068c520876128561d9c3fa899110762c241a58bb12b022efa637c68f163230763a695ea948b0d4ca68856b0d9a100c0a696d118b2264c4c8893925ca31f430687110d4a1782343c6cd080606a42b386870bc20e1636684030f9a1a941c28c1d0d191a1e0d496d10ace3b9c6379857199653442b586cd10520534522837b0616323462c8993132224e49728c7d0c1a1c443528686991b50fc6fd468798b2264c34389391a5a347c699874f0ee656ca62cc7f52bea1dcc6b646879326264449c92e50d0e1c7c3918c972b662c62522d6d10ace3b9c6379857199653442b586cd105205341a98c590d4a088c3888a450c1a1fd4644c993132224e49728c7c98df158c6378bb186962ec263ecc890e3e1a1c63e4c89992e4e546634c598ace290636684030bc1235e66b8d111aa51a1e9c299ff066d17860b984bb2c4e053c22e456789163a522a8c7692d961e4220dcd3318b225dc68741fb9a322e720d4c2c929a258940d4841b2da208ec36e87cd08061554c6881fb23d6451492c859f0276036492987050886112c930868703fe0f6ca20803320b507ee2b581fb0ac62c2a0fdc14d30ae3b4a0d4d4d1083606a4b6884a530ae1f342018ee90aaa08a456683850aa207ec5d045519dd208a4566838508065b4425287cd0aa207ee25e98d10d9a20a4395874b09760e5c0a78173014602cc71d84650e0a180c0fd8c8708331064a6241fb82fa55140fd8419930e23cc20c45519dd208a456683850f9a100cc6884a5097a1b34414856b30ae1cac25d8397029e05cc05180b31c7611943828603148a28c43f88995132e23cc41e84190b4234f42858d5888370b2420d41a9859206a420dc3810f9a100cc68836487eb5bccba8871083535b44c2b85551dd208a4566838503522e842b18c90870b1d841d2952083533ba41148acd070a1f342a898d10d9a0534414856b2da214cc77b872b0e9612ec1cb814f035205cc2b187d90166321c71d87050c060d44a028c8886a3265449d85db03f732343088c8883531d2c39582190d9a20a4164823b30ae0e5c0a78173014602cc71d84650e0a180c5228a310fe226544c98991127623cc49c92e5171606a41a98e8106f60c2c3c994ef0a1635a20d4c35111ae23642b3869b0bb6106c2f083f503f606a459f86111a6506a619b8a4103513bde25284bc8a9b1afc983854c9c0f381c77b4f25a58a1a9cc5e86770ce21cbca2a81809e47129c25d95751d293c268a892750b3649e2779cef32e493b6e76d8f08864308bc9ee431f86420c7a790d259228a167c9294f1d8e621ce43da4ef79dee3c742ca859725353bde8b791770b26459a703cef71c0d3c7e0cd820b2b713b9e773859b0b3a494278ed2a30b3e4aba784d17b2566165495d4555894a28042aa4f0583fe4fda779d71b22ea16648b64e079de6381c8b84ee98f9a4f8a76dcedb1dd13bde2c685910b1e4592779c59b0b3a4a722f6c0cd0bd93bae0758fae9dd345fc2cd92b49dcf450c2cc9140836755cc0b687470952129c0b982f3012206ca76dc58d0b2245d2769cb4517424c0c5814e8198b20d646994d378d564ef2693c6770cfe1c4a68ccb4500da2cc262ecc5d289234da15bc6cd09023a04037417f856e03640bf4cf99b22349c0368cf899bf01b45934c2d985a337c68c4ecb8d9663d2726c0eb2d9d30ae87090f30bea42c2611c27f12ce040472647a78f4e308c2af8c2a87ff1aa41ff89f49d8b1a8410e84209d733e7413790b09b0b1b342314d8383fe07f491f4cf58aba158c6c18cf51b093a861f783eb0e29027e1f3809e9d03619c22e4e6b8092013c22d4e51a52a5b148ec42c5858a0cbc10e8ad29c931b3408f4e3f96820d6457f47d38fc21f4c3ef4e3d8d9a4bda71cd393280938b63549960863f0c7c03f4e2ba92624aa70dc5a3107a34226f3c56f16e1378e1de802e9bbf0bf48294ddd819a4fd26e6d7351b9a45b42c892aa9b9b163c2ce917e9b8f1a4c9f6480d8f0a203251fccef06b62bca136ca3f04da09c47d84dab81ca249a6cfc38707920ed26cdce8f324121e647483b490c325bc430887885eb07ec10091ad05ea461205ec865017936563a095688e8b1d147354d93819a05e26bec74d2731275e06b89d69a8f036c6a34ab78b3e2ada69ac0d71a691cbe3ae872e9a9f1a647824d0582763baa67fc1352d3533be1aa947c8a5f20a42974ced8d2e3c92666c3c91bdd22260f88888999307bcb1d411d8256047265bc1fd1c79079606c81e49963083cae64c9583de629217cc72705f131ce360959498af1aa476549fd8ed627f24fac74713e9174e06e85d2988b1af4b8c4c3f8f0e3b6a248c81f0921309668292708d0f011c0208fd28cfb19f4343846298435f6c10b4bf58eaa19243db41a18342085a060c271019e0304a2f82b0979347d485d82fd23cd2eb60d0819d042d22de94388b723ed2b4617e82fb21592b0e06b8d9e94b74aac95f920c940350bc2c449ed8db6296a4d2d649071e2ee24ccc04f005e3a341c784c088031eb4aef4301860210024c7d391272e367231ac14f0c6a4dda0bfd88702fd215e7af8413082a488a429c6710cf20a62407cbc90552308a2a9d17d225e1b948b441bb8376154a3f9c0db019a3f5a39bd04121061b9483b472fb17a4bfcb1346b982c2162226ec7730fe24eec26e44058416)) (q (ReplayFast.packedGroup 6 0x31d63b88d0689c313ac2704bf99a0642d2291c63d32011486291852100fd18f631e8bf8956b2dfc6578c6700da31d20b5c16b2129173eb7a820f0d5e173a41cd395156a25cc32f88389a0b16843c784650c1a4b9a67ac91b132e4f220bdc49b0ada05ea675c50b25c5254e3e186c70436254a674c7690e9a3692551c74f15453376748837c8a9b126c2a64c938c26324a51ec5c90d8a28f264dc773193511ce239907a886f123c354843699371dd464d460583c618125d5c21d043e2eaa0f4c61d03d1335ea1f8c5c8c7f1dfc31f81df2f91331e0f0863f320132de41693e6995b1d343c74c9b8ed233a2456c8ad2bf9325e3b4995a926701fc7488df6866724cc6bd433186620cca649d999126633b2646d92705ee131a644d35b1d4a391263ec9330dcd31ee369990098ef1cec3dc4c71a4ba4344266926498df1b3c1608c5990525fea619c60d2b4530b61cb8d4e984b0b547204bff8efe1d54b7844318cfe10c25f5c1fd1ba92f46296852b1d3100e606780388cff19dc33f870c978f1d949a78bbf8e761eda5dbce8f10c510fe21f838c85eb32dc17a919103ee479236fcb7f0dbe5d9a563cc2523e90e4e6b9937707252adea7c94d529452a6e56399ce94eb020c6de4a4583e607f48da4a4182ca032c7d449f783fa033c94242f583fe0bd24b5ca75278d23561c797be8c8b08340e044c9813a1322155c76105550d463228a9b06a1191654d91748c871914321807e916b066cc1b46f988821c0c37c9866915f021c45747af9b060bd490547a98cee19fc388422990522004bfd82288f3f0fa4a6a474b850e0d923a4c2c131291ae63d4879f0e910e5633c86810e210d468bf859322d90ace37c8350822b0bf408c40b397a202cc35a98bd0d5a3c8c9e340b3822a02cc1a38f4a83673a34ab6802e816705b408a87af016606cc8bb817320fa4f6ca98978311aa3f7a0d9c115036605cc0ae81590f9e1ebc25d9849056602d41d3842f074200bc11a96b92ced0ace1a381da836705cc08a8347016e076a0bfc82900e1045608a8765177d045635c8c93016604543a287af228e015c442945124b605fc0d987af228e496c159878b1a0a0e5492a42b3905e49920d9c6dd09022adc92a417f8166045435c87af19261d144fb41158366643c35c87af0166324c3a59177255e04ec02b888528a204544b5878b0a2e519c1ed83cd25064ae4949814f0c624dda08ac057110e22d44429451027608ec36e82c9240e03640bf81150566017c0ff8cad0a2e1d3465786c70aa127de0ed925e92d720bc95d48d78c3a27da3ecc3ed0301152e1bd870106fd10a6214854a8f5f1ae42c4474b995a326c2b08bc68e8b32b463a834b176d1ae605996d11621045615a80d9311102ce0b981151c0e3c940594405b3aa10122f4c2530809000e3ad95c5106e217c001901c8bc300049fc441b819a4fba20cd2b321da133c94a40b3816605b21fac0db27e90d4638182c91dd502ce0b981150166381c0dac42b097502ce0598115036a381a08ac1150b1106d62f08172835317a45f58bca833f0c6c03f40b3822a067c1ca81150166067e2c48e06816704540cf81a90d5602cc35c8edb0e8a373a059c465321e06cc0a685891db61c141b58bff0fb2634c11480a3016612ec522839707ca5a9c3d784bd0e9606d462e83f5185906d60d98c93036908a616486ab12d609849a58229038906d60d998d3061605cc25d80b307ca053c2328173097659e405183972ea25a9ca8784a7097a1d2c0da83f511ae5014643869906a10fd667a8418836b550420d8a311482264c4c8893925ca1e4c2858d1f18662554675419fb21e04542c482c907061bd40cf86ab07ea05640ae9345088206d452243f587ea2ffe3b08bbf92b612f21fac2c907061bd41fa4a45948a12ec1f297ce948b12ec0a78d8487eb1aac4b383f509751f663ec8f088f4727bc5cd47998f461e643a449e980ee27a2520d5410fe1045608a855493df2cb41ab8b40938b0d2c5a3454fa95651dc51f8b4689bb38fc5cd411589ba381c2a78de509ba381c2a78ef3022a4f1c417497d8eb6220249ac2291aaa2b3245dc0cd11751f663ec85950b1a453a3ecd2730b22453214ac29515e51a1e09e89c48bc303ac6064567aa821fd22adcbd72d09137608a839582e65adc25d4115868e045211cc23106ba50a20d1d5250472068c178438587ca0f7c1ca41a98916121441481a886431a844f740958d1a0254a9241a99be61ef40cfc7050e120e0a0becd171ab201b466e411583521294c2b87cd2da20e1435492f92cf653840a6856b30e214fcb2d8481072e0e8405a8ef3159a379425e96790642067c3a58e3b2f060ebc4be97cb0c7618343838e83022a0c2c1b5817d1e4231bc49b8ccb147e2ff20becee7199605f43ec8c470bc20d2c63b961f18f505f65228566822b0dec0a58353022a13747908ccb0ace05f42ad44dd9dce332c2b387d90bc20d2c5ff8c7b18e21b1c28584dc8bc32b8c2ed8935259257d45df4567991231621c2c38503523b0a1c2c3850aa9156e571834b18ed0e160d483850ace3bca1c2c1a908061b342ad83850ace17822adc6872da206a4c2b85671e42332c520836b18de156c5224c6fa4e649b42cf914e948b50fc5a24a4183525b44c2b86870ace3c8466594d10ad61b34201882902be12943e6837b06a6) (q (ReplayFast.packedGroup 6 0xd7c4098b448de70b24a9987cb04fe1324c3c8a9b3236113c379483f86c20d7c579835f16861b140e9836706de0d7c1b68b45262a2cf4c6a8945107e33e479999f5161117e61af89b506ce0d841b7836d1b4226b4b7d85f913b20d2c4d082c9134e00144e449d980ca01a450389d913f22862503c06500d22b044fcc75d0fce579c16849d9843e074c3628cf9115225044e889cb262a63544e145f9a5e627441a585f9140e27647cb8005142d17e61a5877d043e27e43bc81d30d8a33e445489410bf21834a5149f9adf628e44fc95a91f2e23dc55d4da186c20a8c4d689a32df636bc4e34d13951a53e47484ca39e2636825dac76928b6121c30685c50a0e32b2452cbb51945092e3508fdf114a092a67cc37f07060d4ca464cd38096344a642cf61024d240636b91ec91ef52bc00b48db87561efa26dc00519f100269798b4919a600241ccc75d0fce0e265cb81e9800a2c62004c00930ae2d4a004c0090a16681c0028c84801300243568005190d002635f87731c5e1a4430e81e928725c442b8897912e2253448085f10dd20f4406e81f708ea23dc46d80090732045c1c4838709b5334e66d9a070eba1ab466987e719aa15c4285943919b13c8e0e396271e45229e1ad8775114d2106c5b95c310813346a028b8e8cdf3344748871289b3171c30e866e87eb246c41e89052ebe168c2d083f509b13f9eb7293429fbf1a843ee4fb59f6a2e6a21bc3f9086e20b41fc86a90d9a4feca45972f01d2614c294818d280124d649a92c08f3b04c43ce4fd78e9a53da7e5c3ef0cfe5baa7dfc37f18a60e0a7dec74d0c1a53da7dcc57316193ed65b1857316e1363674c8d8c852b0a54a3b8b469f671a7c34c8d4c8b87207424385c29f5f0534aa54fab878654dca12845b0cee01cc6284de386ba0d14a98974d02b205746f18c3c9f472cb49e08afe877b0ef461e41cf8c1a073c1504fa1a76632fa2e1c57f0b853e5e16483829f2b0d9c96d4dd186ba2ac636d8dd088a3172410f8ab08033006422846f380321bca2e7c0190b9d138600c84e09913006464446b980321ae237cc0190df110a600c842885670064159479980321e6215bc019056d3ba600c8ee89a6f006469b409580320252202c0190809308e00c8c229c9b00647264d9580323652147c019051d096600c8258959f00645674f0780323c1a4bdc01912f50a1600c82849f2700647d744f7803213da7c8c019320d115e00c8456952b006454a4e71803239c269dc0191a75289e00c8a269f1b0064c414f8980326192119c0190465288e00c8a229f0f0064c684f8580324f327c1c01930e1391600c8e44821300640844f8180325ec23d2c0190f490ba600c82e89ed70064ba14f6180325ad27afc0192d013d6600c965e9eaf0064b334c518032314239ec0190e79137e00c84de8d1b00643464f558d2617c2663ccc702953d461cb986e9e7f383cb8a4f3d870e0ed279bc3a503853cd6a5f8ade9e67087c10d8ad89e631a9438845fd8d5608ac2fe4d23964a0d6c57c4cf19b0233c40368d229e5b0fcc34987c1335a44a4ac48986991b1d34cd6898512721f0435e8613191a395a64fcc6503a6327a795c6bd332d3c66b9c8b9e9c6b2d0c1ab8b2e8f231da43c84c778e6631da280d66f0a0115362b9854c9b3715c4a5c443f887e116a55bca8d156d06a62c581a89a6739ac6cd4cc7b36238d2520c30b1a6522d60518a40909f032c4274313825e0c4a36ac6d5198d223e12688b48e4715849c993e90e320fcc390888f0a890be639182f897530f9c5d44eb5826a5a6274ec0412e11380e1bb8f188557519415549f5ae9a3a720e3c1c728e917f63e785fc93c720b44f147a785be27d2339c7a70ce50efe39d83be820f041c701431383e60c4a43cc879106d11f6207847c99fb03c41f58eb4954f2a9c67e945d0ac629aa556c34b1559335e27a8124983f083cbcf4c199832335c60f4efd8db63bf2794c06b00ca125a04ac25901293c9e5768ae52b462b5a792cea10a613c8e7b9919d048647d2790c4a52aa63bda784d6fd1ab51186c5f967508c1114622886cd0896619c38946ffa4e2167c93b46f38de61bfa780cc6905fa2eca775c12f0272428a773c1fb17411c3616786810cf23a44321870d07ca4bf2769cb970a162d8a71fc1391c7d3a9674684bc948b2914b6d4e8181da0b4260bc80104b6200c9c481c4982b305c609850b182938fe097813d213937de6fb876f0eea2e7a6fbcb2f0ed22cca6eacc47163936f689a82ff223934068e58d0121b109c61388afe9b0b498c92e859924ad356e38a96930e2505f60be8d5a9b07147c0a545d18ba21f3420196028dbf0c0423486de9ae72b645768ad700da2ba26b6c25b335e098233dc7850cf639c26b4cb5916aa2cd40368b209ab32e5c5968b9b00da2d026aac7692df21e4a69ec1f5093934ce3318f009a5b00cc01b906e97670c0c8df4ad195a22ecc86582ff238122760b28a411e8922260f8826f1112075c44e88b29a3f09b48fa91b504e63eea280c50103c5346633c947a9a2f164c90245019bee07aa01cd0ed23b248f490480391fc112e6280814f09712b465d982fd05f6429a2ffc5ff31bd28465088ad121853446321946498eb1da43ba8c749a1f3fb481383032091340e0198846984304d461044358d521ea421a4c21825e3fba531ca631841) (ReplayFast.packedGroup 6 0xfb4a6a49af8a0e482442c90bb0b1626cc0a08a07226616fc2e2881910165e4cbd280f9135d281e4d9850710b242ec025858b140e58ac90783db142e1314bac94f521fd285e42c971d2175281e42c90bb136605042c585af24060f5c50390ff13f25d624d9c9b30225281e42c90bb0af6557a4d9c5070b1621a444189b3226616fc40c81789367479c4d98f5b0b1621c44889897241e21b444a8859217604fc0738a17140e0fb475f94d503da083c8da918d008a5e64bc8960d0bae47dc11d842b3169281e42c90bb027e162c438891124060f5c5034a1790b242ec09f858b10e2244402d8a078a2627e626281249367162c4388911312e21a4441886d112a26cc4fc805b01a6032c28991331f7616bc223920d099647ea4fcd20f0146216485d858b02f244cc1f6813f01de3afca6a820f236a46344e9cdad2c1926ce438891110da2154283920910b242ec2c592030b8a0f5c209813f0a264c4c4d7c4c5153d255e100849c924305d41c048598316216242dd64730852166899858b208a1e760968cbd2ca106f62238fba82774814906813b217613343ce90448277411409d88591f7504ee9029209241a166c09d80cd037a216cbc948a99d7642ea42cc175020253cc7df481981b60334901844b1f75202e1e6844323f5201609990448de73e4c35298b48db303dcb329772837b16446c9409793a606f44e980968bf307cc5e945c38b865d349ec836d321d170e11580b712ae58b227cc21b055231ca1a8c6c10c2631f4ccc433f8da64ecc34693af10b10b1636c880a84a3016c0bc4153a63e06649b4993082a30cac0a9414b80623a72056c3ef12c601fa050cfb105fe3e7204ac151012a17e41b3836106de0db41a994af1032028403d8073025202b4ac582c504a21cac3b093a5268e52c4c57856b02960d8409393cb0052008c54d80c732360cfc1508fe5221e17b4995433f85aa2d8c5be8b712b4e26ca162d4af05aa005c2948b9716c62df43b782c50ad616144d98b70858b27e49a3425186de0db4128857f0b7d09461b780a106c202b41b386d7295e0db43e582511f12052c03d86d70f96399ccd88c85097e4c9c4029377067e5c0c9e1425186de0d841b380a1015a562c1b694af198e1adc9e184f9140e2c5a056c36d0bf20d44164835306de0d841b3809502a220641af82a3015a1614ae982c505920a8c12886f302d90b16164892084a30b541629417131609446d78b9117265cdc572425196022c0cb9b8ad2815b0b543e59533268e50ec395873b0fce4d3c05685a7058a505c4c582510b8636bc58095811605170e5c895811725094657d8daf16f502862fc836d014209441a8c8130b85094605085f91d22121427c835f2ba622a4050835306de0d841b385f9012a054440c836d05aa0b24748848509f20d44a57835f135e1bbc128843f18a65e0c0b449af85920dbc1b6948f124326bc2d348a9935e2c421a8c4850dae1f2c9a3943b1f961cac1a887e716fe2e0457081db0e9a2ab227cc6d71152161427c40a186de054404a85f906ce0d841b6835301420f8c50388a90b0a2482503c36f295e005c1b685f907c60d4c1b08367012a054440c835f03d2574c0028a0703b605cc07480b705a2169c1099974940f00145868d1b1621028640c82d5172e1dbc05089f98e7627669a78b16814352bc5b193a5268e52c45b8856b16fa3b4c05089b315ce574c5cc834b24b926ce4d995d9173126ce24d8b970abe52fc7208b1716a63af45c340a196c62dc424d8b7d2ba614c43778b9907ce2f5c2af80a11c822e1a40cd4af05aa0a8c3be92f310321d5c54694f91a264e9478582c7002e2e645738aff16fa2dc41a58daf0abe2e3c556915f0ea22e1a490c6d7274a392c27c873907be534cb4248a986de314cc8548138a52149474848098dae642c404892084970d2c5d14151812a0d9c1b0835f102657940a888a905462cbc5788b250abe2c1c4a2824b05922cb43608d7d0c1a184cc8d8b2a91530dbc1b688a905b22c9a454cb2d11522cb41b7836d07c525067b0945682a317e41b3836f02a2250459648a9800a319a125cb2f15e23ccc56b874d0696092cca18b06902722a44098b30935f0d9c1b6982332f522a61b3836f165a22a44a0c77d128122a6596836f06da22a41f1d4af0afe0f8a454c36f11524f4467d48a9965a0dbc1b088a90d2226ba454c8a9135f2cc498a8b2891532cbc5968af10c3a0a8c36086e912ba24e46f094af164502561af8095163d0f8e00b85be85b3121c2bf85c0812b0d9c1b7835f012a0b641f194af18f21df44544941a95e22a600b8d8a87c702541b795a905b20d7ca57801716810b662fc809506de0d9c0a8c77d1a2502561af8095167e0f8c16682c906ce0d845848945323618bc38b409587c60b2436581510f821f441b3836106de0d7c1b687cb05460d4c2f9931d16862bcc4d789b31e662b640e986c519f21a848e19123237e22a416c85a702720c344a083f10eca63544558b3d0c1a1864352984b27f23e2404a816487c705441b3836106be0db41518b4315e62d043498333167e1b443c18b09128a646c305821307c662bc17581bf1e0605ca4a2c2051fcd0cce1999998907f4f2c0b6415186be2d0c1af836f06c220fc59f8af3054625145a29315167a2d0436094af166e5bdc3f58b3b166a3784b808150928b)))) (q (q (ReplayFast.packedGroup 6 0x1ac77a823b002a102c70e401b809e3f540268fb100963e74033806500d201ac7c7810502ca036430b80a900363eb477a823b09c604c400a401b809e3f540258f9d00ce006c03482532dde138c098c40b1c3a3f42082c04b1f3a3e3cc13886d11c621544348033025a05d408e8fc5009e3f540268fb1003e014c69e8fe502f23eb417381bd108607c405483131fa204140268fb103e202a408e8fc5009e3f5400f80690386582c11d8f2f012e04c4c5887b31fb90c4e2f3960b02e506f60278fd500ce01a46f583c907960f347e88fd91fba179c24a8f5882f3012c7ce8f8f304e21b444a8033025a013c7ea804d1f62019c034805303de064c62d81ad0c5a4fdc79785d71fb20f24c468fd082ab609cb1e84c2823b01340258f9d0142055408e8f8e82ab012c7ce8179037a21b40aa41bd809e3f547ec83cb009a012c050899d1f3a134c7f184cf1fba3ec40f9812f00a618b49fb8fa90b5a2934238846b149e39245244179809a012c7ce804f1faa134c7f184cf1fba13147d880670b524df43c58313117e21a40aad8271f1d0476c15811c827713142678fdd0f664df2098c3ed03da04c40f88fc5015203c46e58f9d099e0fb40788dcb2f2e3e72098c3cd03e6014c45a894b1f5104162eb8df081ff1b34b5b40a981fe44cc08290bb0152481409883df208a05549068433099e47ec904817921fe059c22a8f5b02763eec42d920282f303fc8998105217602a4902813107be41140878867289a10cc26791fb02aa483422a867a82ab4114054920501fe44cc08288a8827703fc899810502f102a6904904501fe44cc0de814701524c9408290bb01de0fac74491b5060626b421640a9a3de06f409d80ff2266051c08290bb07be104c7ad80e702ce43fc822932506d20cac095810f0152219c744887f07ce0f840aa91f723f6157470e443381fe44cc08290bb2f2e4112209d203082603fc899813b0b1e483408290bb0866320c024845523f641142168e1d07ce47da219c41301fe44cc0708c82837b479c0de80ff2266051c08290bb208a4cbcc018db310da2f248da8855009a10cc90185371eb6039c2164537814634d4c218dad1d523eea219c0ff226603bc21941bd81fe44cc08290bb07d60f9c1f0920323ee47ec2078e1d208904ee42c89c1027606f490144338a6e01fa216c0ff2266051c03f81ed020a42ec42c812b0cea1e2c6f991e7051f60c499741bd81fe44cc0a3885901de0fac03f81052176411433a85371be6479a09dc859138203fc8998147020a42ec09d91e7037a039c8228db3162246d417580ad269e4c7c10193670e763b9430141bda3de119442c8f5b08262d3437e87eb1afe2e04570834b16222a8459d413b88ca21644e080ff2266051c08290bb02762d34209840f1eb647dc07383e7208a37cc33a413ba3de03fc899885902761fac5c08171016e2b841b4834b1622567c59d413ba3de21644e080ff2266051c08290bb1d5e059c04f84330dfa1fac6bf8b81208a2b841a586751b5a2cec3d9897b162205640ae895881ff05d40b980ff21fe04ec90281bd208a482414792ed2f6a42ec216844b241a16443ce442d8276481407f90ff051e4bb4bda90bb241241149018e6d01b65fb2147c0ff21fe4824822813b240a0a3c9018e6d01b65e4c07b979d21750a3e75781bd2412037cbd5885912424f44147842d03b506f682292091f76033440281bd312248320dec0ff21fe411409d92052f8a42ec7dd80cd002103fe0a680fe827741140de90ff01f204ec40c85652f2506f69048a61208a04ec40c859b2fda53d485d4179a176110c26791fa827748342ca8805135e132c8fd81bd02f2220c43490450a0e04ec49e41bd81b603340de9202935f141c906859510b22d749068859241204ec969980b21fd24f6be390fe91471f944b7480b85fe1eae09696168cf73eec22196130f56480a2b2c59b241100de023803707925c5229bc30b03da01e403e8105217621648228df51bfa1e2c17f91b5041219d4a4b43df820a42ec07b9044820b04fca4f8105240641141ef8137026a48148f383eb0ac90f7e82290ff01f20414901813f009614dc8f39619241e15941f583de8acb43fc8f7932506560da4082920301de04fc025807f06320484081834316110f7e90283db208a0f941ef91f723f6043c433886d11d2238c6f88125098a5d5c3088f3c8a6f411487f80f9020a480c1858537078e0fac1f69205292e5d5c26296088a6f43fc33d886711d2041490180ef027e012c03f853723ee1594bdd84c509da394c8fd4565897614de09f8125127a43fc33d887111b2202c90684a3240a4824b3c956f0a6e163427d87610aca102c0a7480ba1fe24f42629205027e012c082920301de01fc185904501f2202cbab9497041e53548c691b5114608ec0908023309205c249ec13f0096041490180ef00fe5eec2778eaf096e250233dd64520890416082904502ea24f48f38a5521fe631cb04867b09d24814438891109ea47ec1e684c5026a144c2cc92088cf748340258105027e05d449e81210056008c5f288591622163c904410586fa47d48f78a5521fe04fc42c8eaf024258240818105068626bca15867b09ee13bc6eb8d17241926be8fa832b0eca2c2242cc85903162014899485990b242ec4d79205344643fc0a185192be526be4d790449367) (q (ReplayFast.packedGroup 6 0x79414d8827105a2b1214dc82b03ca1244735857b0aee01a425c85f309c620ac03586dd0cae07942b59405132a2534a0886c30b56162c4b6992b0c260a6c6bd86ed0cbe1a543488409150e1ab4540440987961024068847511ea247c2b4950d137d0a6e027804d00920a8c77e829b081209bc4138a18881301240258f9b099e3f6a14dc827150d079673584b909c620ac2b59405132624e44ca894d28221dc42f985b10b56162c027804d007e0124025806900d6145436e86930cae15ec0f4874d12da64acc9386131af638fc3c782a303ca3bf414d83cd1416267c2048db885371d3449c87710c261e3cc9386c30f86131c17b84cf0536428228ace6b0972138c2b594050a2a15ac2bb857b150a29ec9fd939314cd145673584b909c61b0c27d8d1d0aee20b454844fb939213969fd89b689c720844168ac9000a291a25cc4b9138d130e0028a42897339ac2d5804f009a269c3698fa70c151256033806500d201ac70a89d48923209c565446180ce0194034806b1396275403689ac88af146466944518d7255f2220c1612fc90cfeb3c956f097613ec3b0814e844b1da4b878abc841340945cc40c3abc20fbc9d982090f0e1b4cc8684a3044a050c03f833f08b6030c719433f894608940a195e10a3a1e1c369990d07de4ecc104807f091657dcaef867d0ec204ea146c73f0e6257849d986d3323e4f0c1fc86af08c61a34146833e8867533c3e283f304364dfa0d1caa103450fd61fa898888430fe400283b1084110b605b88fe885301240278e6b2e063ca2210d4650b9e4b72209c77b02f7157c0bd43df880653443e698e52aae24d421443b1816e27721c3cbaf069631aa1a0d3e7144e110411c43138ade24644ca8d0b0a890b9e3e583611c26089c15c84570bc60972118c529097507d6c5e86ad075907be0fe82010dd105bed03816e83872c940368b72837b1bfc8aa419f87fa0f120b7c75d25c21fa4c5e86a7033e139428d819b02de187c0de419b8eba4b8435386790ce21f24397819a83834eccaf089e929a906f63ae92ff317a4b84338867708ba589c0b8419f8eba55ba0cdcf5f1c41065e25184b882f368343f6413b928213bcabd41318a3a005a055d40d0fb9025e00f93d1104a025a00fc01f0262025c5888b8301562cec4e08b2706ca01b45bf88290eb20c74295852d19b904c600f8b83012e02ac59d813119be2dfa098c2c113821d5c4148b11063a4b1c038837d0e76328a00fcb81012e2c9c588801f16f204ec4e085eb16fe1d340558b3b04c62b841a582d502622bec1aa8aad03b607441d594592cae256a09dc9c10bd6098c3b284a52da24dc40e8881f0b0659cc21d401fabca04ec5a68b810d322c4459380970d9602ac59d87c713822dac1f9817906962b8440f86ab059206e4c7b95232a7a0fb400f860d06c22bec0cb8b7b0d8a11420cbc7832a66110ca87417996d61d440558b3b0fc625fc986817882772c443b28b27012e1b2c3e58b8101562704354813b0336065c5ae84a30f0a39c469d942d0f4d066e0558b3b13820d2c2488ae0832f171c0558b3b0f8e1dec16a875116d6126c394941702f312ac0988afa82772e043a8869901562cec59382d5012e1b2c4e092c11446053410c893515c20d2c2104131903e2dac16094c9298215ac5ae94b500de2d3204bc09716f902ae0558b10823b0fcc2a640ab800a2df43cb8b8105b604740b08b2702623d245bc87512ab2669ca988b8301562bea098cb27000a2df43cb8b8115c21a8416d82f31542182408e816102ba05643e789c12b6e54c418d8b7f15f61d343b781310386066c4a88b831f0602aa098c7970d4a06dca2c8e8d005e076c1d295992b72141c7de411d823a2c44acf82db000a53b4c9a8aa12d622df411896290f2e2bec5938b812b6e0d7c18d8b7f170651643a680aa823b27041a340ab97022d340ed8752812f0014588400380860344001401f86fa46640cf40159f9204747e280151f52025c0b38f9f015600547d48097003e059c08e8fc5136a0da4acf40ab86560da47e7401f802a3ea404b81671fc23e3c0268fb100963e740558ef51f5a0d04034801f0382576405b8a431452158c2b08a2d14561d84bf285ad1ded02ae00a8fa9023a3f1400f823b0c8a3eb4120813a812f3cbc7c7809700963e740268fb11f1e04c47d680151f5204747e2801f004201a4035982710da21540bc81c3075a08ec20580ab01aa04ea0bccf8f00963e74c13886d009a3ec40988fad023a3f1409580151f52013c7ea80530bce3f940fa83cf264604ea04bc04b1f3a01347d88f2f026200547d4811d1f8a025c122813b86e602a204bc04f1faa3f441e4804b1f3a04ac797811d304e219c436887111d221544718911012e04ec7ee84cf08c2145479e81971be104ee0278fd5070e0f240258f9d023a3f140268fb100ce16d41d897b702763f92098c2471de904162eb801bad56043a00ac17502e6006c00a8fad068201a400f81c1009a3ec412980a903e203647c7804b1f3a013c7ea81051a5e3f42082c04f1faa012c7ce85e71e1e3f9200ac04b1f3a04b40278fd5009a3ec40338069006a07bc00a8fd1020a3e3c77a9827047621b4271862d1fb104160268fb1009604147ce4015809a3ec40258f9d002a041679782471dea3e3a00acf8f009a3ec40258f9d009e3f54033806500d2) (ReplayFast.packedGroup 6 0xfc08f801d15062a1c53d94050abe4e4c4c88b49275220ec5f687d315020d2c1d889ea826300844da95b7134d013604b801d0262100c02685710002008401f89c7280a26544c8893b25ca20eca6884a5300e11240a68161136a38144d081cd0dba0b2427d8c591a42270a0e6c021000201940358497134e1d5c18e8005098207441758aaf072e069c77d412d8ae23154668404d823e26f2010c11f137a025c4e5801d0ae21dcc08f806700024df43f78065009e0134034806b0a1604b4a688449140205840e68021092e62f4a8c882f0cb2181c8eb89c6804300743f7811f29a2280400098570902008400e87ef08c1073600e800108ca168405e892b0d7e4b243fa89c9039a26d2096c50b003a15c43b9800108ca04b42d080bd125a24ac33286c70d7e4ea496489610fea283c5488353092904b6000812d0716142c00e8571023e019c000937d0fde0194034806b154e4fec4178a911e2a366ca1c844908422a2a1c5c01d023e00042af855d00122a9c240850b003a15c408f806700024df43f7882f158a3c546cd9439089210845594009b17a0022110ce2b0b41047e110811f026304c44e84221823e681c4e841e5892a286208fc11f08ae047ca6880970fa2013c025811f09fa141c00e800108ca0194026804900d608840f2849707f24ecc23186bb138e1dc470580bc83cb007411087d1009e012c08f84fd0a0e0004232804d27664fec55385a125ea0792110c56f137d079600e800108ca5014547866114dd04c6000812d80ca01ac098411f825a62f408f857b03ca00743f78e27105d047e035857b03ca4bb402693b300d2047c71386570442382c04b4221809e013472889c683cb0004240812c839b00741a98359092a268a096c57b00023ca40e6812d13a10736412811e82631d743f386b3092d04b62b5801d009a26dc2c093b3137e38e44e3411f80021fac3ae87e71e5102f698487f0811715c42b78a7a807f1b4c027804d2b5d0086553816114ca295c2b18a5c803b0ff400e804f00925bec40a8821103e206c2148e4b0b0e025c4e389c9137a27444e58e0b19d5007600e83fd1b624f44b7d800108ca121c72789d1138e272c4d689a313921a4c1a8401d87fa5bec3e5800100ca01a4035801d0dae52bc01f849718862b045628a87002e10840108ab2807f0074c2b89d0803b007404b40218ca6183c248401da95e26f4000804f00920074725804b21da013c94a84d308ca133c2d0892d10765514262806700064df409896fb00ca0134034806b139212040108a8f1516190472840218cc226da00ec7d1098a0004033855f003a4df4098937b0b0a2a9c9fd8a90803b157c027804b00424384874859b2dc2142c00e90a28043157c3e8802109a6133c95a96fb0f96013c026806900d61b5c2c28aa7151e4fec8eb8a910842194a010c04f00964a442c6859b0a164a5ca81801d8b0a2a4c3be87571c063c2a001c04f00961062000c02113920794024804b002a00740008003007e428c87286171b925134440839102ed00fe00e8001000607940248015007e013c02680490096268c77e8367155226b201fc6171e224dca001c04f009a01241b68efd1345000600e81e5023e39ac2b58049002a019c032804f009a01a40358409000247448ea89d501a20f2c74b86c106a61f0c9fe899513224db4a088003015209ac37286e312ea4b341c5808b017a0eca001c35305460db413a9123044211da000c40903ca012400a804f009a012c13780a906da0d9c000916322da2aa489e83cb03e604bc001400183ca012400a804f007e185c096817711762204000875b039a0bfc9fc922b079648d2204c1e500920054027804d007e012c87290b121c23ae406883cb01520db41b390a3219235940f985e11175007600e811f07f9007622e8049009e38840f2811f00ca130c71d89ad009a013c00e835b2396074c4e386d313ea182c204877f1395130e22e89a288ef04b445d411f80420794027804908b6272423b8587002e025c027804b0dae047c4de89b708d24a3c87284cf25411246027804d00964a648eb84cf185511de2bf8e6a88bb013c024865c80430794010849108ee139420584c328e252649e7856b0b0a11744de44c380ce0194027804900d201ac1c689f313aa268c1ad89ac88ef00840f2906900420794938804f24d60f2c024801501a2012c86c84910dba609c43688ed08f611dc2b1927a89230794b4189d08043013c02480210ad6116a010c02103ca013c02486cd276e02541fec06700ca01a403589d480430794010968313a20d4c9fd8049009e0e3420196830d9a4edc71083fd2bea1d344c8883b0986124455395b50592279a248c049009e38841a995f5132624e424844c3932220ec4c989392b024e4c544849183162ed21feca9314e64e4ca0287f50ece2afa010d3fb009e1fbc0f28021009201ac21f8641075a52541fe411f809e012408f445d939626dca5f89be83cb11740f2881b139507960f283fc88eb0014515445d88ea079473584910fa21e2c41787ff0e9a15ac02780490b0a161c22e83f9154e130ccd68989107a131c5368a89297e29f2263d6fb098e29bc6758b48898f11a462299ef1505130e5388a91297e2a1225cca59149625dc5074495809a0124a25449183ca207c1fe447590462742204c49513590a6e2618ac483cb))) (q (ReplayFast.packedGroup 6 0x2e5ca0c86c3165a51fc3fc89951326504449c98d529de0c2c5508c0a842f615c3568b868337065c979941918ea615c356864f317a1d74d0387c90a0e04ec0cd873b09ce54c46278217172e2e3c596947f05861fe44ca89931322265ca0888b912724ea441e82f509d631246a68aab1b1222ac0e999e50aba186c30c8727017a168c184846b2fa113ae308874f330e1e5487742f59aee635461d42c38782379c6b84217b0ae50640cb819b0e7654c4627850725e631d43569a07042e0f0435a8d23271e26549b68be929ca2db210bc19b09ce1cec275851b042e1ad400298570d5a065cd0392f30c9e62f49e892c506de0dc41b586710cee1ebc74a96bf01921cdc91885531d6a37d442582c2842f17dc96d419b8f921d7409d851f0a36141c25186ad2856391417186051cb215ac0b7833b0d6a175435a819725e6506463a98570d5a193cc5e9a0727a2066c0b9817506f2061cc3e83770042085c0e592f30c9e0bd4a0c80970c7a20445cb8b8f14be2e1a31ecbf930b639f45de4605894662f4356814f1981100611b815d277d0f062b78096832f065cc5e93d10d6a0de476141978f921d7420084a30f0e50ac17182e10d5a62f4c2b92f3258a19c430283c100f6146c09081968c0b1004356985725e601f403c81c087831e1c32c95a10c06078c1e0835d2bba0d12200d3d10eba1ab4c2b9a0725e64f543af92c50ce20024c3096b10fda0d1439d837101662824200860480134f54d038f4b25e65064c2b814d0012326c04b8b1727d22c3c4c883f30aba67e2206cabd132a24ec3b485c70d221d3c30e96cd2d865b742ee82a3034e4e8cd0398bd101e11a42068c3525a22f8230fc6411e61183e3a68388834755ec09381251cce12f425d802b00f655c204ec765094a288c9609371013a07940d146098abe1f4a146c6d10f961e1c2c383c3018638cca12828d1f55160e18e8383258e1cec2c145fd90564c3a2f9c5852b6117b6584806d160d17ae369891681fb009c01180af01f9178ea9183ed31ed14de2c2986c8973207ca91449389261b2425c80750a6d124e36484931b89178668c850d2e7509e6a08936d0d9a1dc4361821b06b6074ca1188ab04f209d41d7860d01760a8c710871081870f0c06145cf8286101a2e1c82d058232dc38a938710a516de363942086735e5419c86ea8b5720b40c294008b43157c3a6883887bf0254a0e400180020f7a056c0010159160e0008d128aef000440945698002328a2b2c0010b8515360008d8c8a6f0004337452f8002378a291c0010bf914860008cfc8a2b0004386450d800258621e2c001078913ee0008ea489f3000429144f3800218f2272c0011a21138e0008520898f00045e844c38002322225cc001126512ce0008bb6895b000432141b3800206ca18fc001063d02ce00080b2892b000461143ff80020ffa248c00117c911de0008a1c88eb00044314463800216da230c001180111760008f06830b00040c2445780023832224c0011edd10a6000852e88430004789441980023b8a204c0011465101e0008e6285df00041774403800260921fec0011b810fee0008c8087ef000432643a38002101a1c8c00109590e2e0008e5e868f00042f542f98002278a131c00104c50b1e0008832853700041d1422180023b7a0f7c0010ca107960008c5683ab000434141cd800212ca0cac001310905ae000834682630004566412d80023aca08fc0011d5503f60008ea681170004751407f80024b7a035c0010f4d01a60008e9880cf0004163406580023a4a027c00112d101360008e9080970004747404980020fea01fc0011d1900be000802e8043000403f401f800237ca00ec01d13ca36f200ec16b212d005600a95d3166100564d489ab0dae1f040108b2f003e2c8c2c3980f295e007400a8b2b27662a74583401d803e2c8c3c2801d2652025a00fc01f003a025c410801f003a025c2bf84c5002e20242dd8b2508fe1584590401f80422cbc3a686930f821f444d489ab0dae1f6c4c389851272012400a803f16562bc4b4795330f060d4c27c8ad70096208400f404b965e1d349ca8de10c1a2ca45288b0680930084597874d0d261f6c4c4883d12fe4e744c2893912061db42b5857f0b0a025c59293950a1605ec4b0975f0c2618942d1879301fa0fdc70782f8807f008459787c1135226ac36b801515722caa00ec55f003a16145924021903652bc00b95a9160d00762b1855f164259ec59240158e9a1a4c3ed89851272261c4a694110b921af43098e5725c61dac6bd9927002a07bc373813d07e262ac4a7889904d206540ea40158d7a184c795971f0dcd000e35f84f28003005401f8003000211fc2438021003a272439189b6807f2744d0380028043047c00e80150ae626f200ac9bf25d6000e08f801d009a025c04581cd000600743b981310652025c026802125e6000401f846500ce0194024806900d62a6454786c3280a26444cb883b107a11d4548882927f600545358aa71a4202f42d28a8b0a1a17b463784b8800700740e687730936000c02593fb00424bcc14d404b8262025c01092f3003a00047948a792996246c4cb8d0925ae0d4c0f24003839a025c2af800108ca007424d8773292624ac2d282210a1a141c010803f009e01240258003105204b448a85ed1fa6133c7cc41cd8262025c026802125e6) (q (ReplayFast.packedGroup 6 0x8440d6889f1d61055eb0484c5027e05046fc803300823a7c0328ecd01ba172c2e485c703fe0f6437285470c523b444a3859311d23b5c1da8cd71d9105060328ecd00823a7c2e485c7028204fcb0495630206055c47c8895035a3b640ff83d90dca18a20d6c023005200ac6d382111d6212440fe81ad30f639e20abc1412ac6040cb04813f024e38dc6fc8da710da055c76c8211318e3ac2108c4af0d7211446e982e90f0e60820abc90d028258242628df90066010474f80651d9a037420681ff07b2151c2898ed08283010474f840d1caa050444382b48283019476685cb11c20504abd84c509da6034764414180ca3b3476883d7112a23e4476812700823a7c06e8da70282131473399b12e3a3ac423d81fd0b4606b436e8edd1db239e43cc964e82833b446fc97591c6d049e6fc803300823a7c0328ecd01ba103452a94f52f3a4f2c72a8eb11da213142cf81fd07ae0444487890d112e249431693f7035a168c76480451cf23b64745808983325daa032cda700ca02247684123835a39e2044c4b7027501961f280411d3e10340448e5501b2019403f8df90246050475881fd042210ac0938ec908863b5c2ca84052f8639e41ed88d51db1049e0fe80d9008e0f340ab93f7098a21b46cb8126842302240b941578b9617241e6887882470084a4f80eb02d101fe0198df880cb07b403c8075011239541f280411d3e17342e5949f0242049471b802301ea13146fc806500663ac42048e891db23a2c1ed804500fe21dc6ec8087106102261f280411d3e10342e685cb027e3afc52a80ef03da38dcb049563098a008c07a8df90066019475884091d123b6474583db008a01fc6ec80cf010e4b0a03fc5cd088e0edc7644065804617242e380651db2083c4d98e791d1628bc133826f018e3762032cdf91c6e168c4a488693135010602083e501123ac40328e55027e3afc09681ed04163b6473c807f1da2168c4a48891035901fe09f8da702ae048cbef87a51db9019602080891d6201946fc807f1da2173cbda81ed041638dc1ee8e7880ff01040448eb100ca37e410884051cf23b74385846b124a168c76c807f2c9e1e2c128446b9bf221bcc4d8423a79638da202c1f9035a58f4c64407f80fe37e2128c40d0b96172428b890728a223a444283b31b263b24109c4471bb1019602080891d620f940ab8ed100ca08462cd8ed482af03c40a185cf025a306c1058ed91d16055c73c408984221812032c4c500ca04441ed80891db10446206851281130c2c6fc804100ff369c2e685c7079a3b2403f963f1cf101fe1c784450bce5efc211840480cb141c262840d121e241ca288897124a23a444285a31db209440ba80410b96172404483b500b2034c76481ad1b760e3c0888e788083019403f8041098a39547668ed10b3e0f5c06d80899da2395420694628083019472a8ecd00fe3b442cf80db081a17342e58df90066084c6ec804108d603d40808e37010e0222235c2131bb201046fc803300ca3954766807f1da2167c1eb80db09d63ac42069461081a369cc4c88471db207e40f98e79050a3a2a109cdf900ca3954766807f1da20f5c06d84eb1d62049c01980292d1a3a2c02281f311990226418998e80ff019472a84eb1d623b3420685cd0b96050c1f380891db2084c4cd807f1bb203a40208dbb0062020c235812301ea004c6fc446b8b9613142768ec90c422194c0640898286036c20685cd0b9608041ec846b1cf2082c010808901d237646dd804100625a740418547106203d4091446b840200d42a397b51c6e37e41eec89f035901961ee8ed107ce0ff403285491db2082c7458e792af6055e2e3846b02ae23ba1eec0ed027e13ac7588ecd081a17342e483d707ba306c0108e8b03da084c10580451db239e42d18035128e24a449280611132211406881d71b763764133978087bb0f5c09f85cb0b920fa41ee8ed91d92168c4a388e913f20ed2302c3e501e2372a0d6c5cd0b8e06b22fbc21300fd175676885a58b96171c9c545a38b92171c3c6820107b618aa2a9c5cb0b8e0e6a2a4c20500c9151e2768ec9008e103423583cf306913ae1ba8edc88d7172c2e484c509da3b241e783b4873b050c2e585c707360e741328df1078e0f542058ecd1d923b642da80ef30fa13b41fb9672881b103472a81331bf1103620683771db9103675881351bf10c263e78dd686030d7c26142f58b6e233c2a342a197be1692006c04303f2575cc13964d10da003445042178d22235a0cdc4212e75004e0099772800715bc2348002832f0fe454a41799f722c3a004c217032e4f44002800902f1065e0cb92f3283231d435698bd340e4f5410b86bf03362dfcb3f87f1132a50444a68b8905421a445bf8c752dda367466d8d530546568c9d08c29039637420cdd2f32832681c10b86bf032e31d435698bd03360bd43f889952822253418483011b0e33dcccc8c412b5a329a180d2f32832681c63a86bf0fe2265c41e8991275226544a688f3317a615c18096ed19aa352cad18c272b5a321a180d8bd06021b7c34a83f30aba169420e854902ea028c33543099a7e35bc6ba86132dd90bd61e08b6c8337085cd039419033615ac1e0852f05e9066e10b941903361d7450183970f7d0bd6a0c8d230819085e0cb92f3283231d4c2b8217340e0b0c5c782f52b5a2c5a17ad2f330ae) (ReplayFast.packedGroup 6 0x47bc09e813f00365c4c2eb92570bd204b48cd99751c51016e12b8087242e0a2c042910520c203e492e805123de626c4388911019204fc770805b24ae361406898971f92499c1f4899a80b716bc21582b32c6d0146830805100b627dc06e81ac810b49740428f710516441483080f9010e485c09e80bf249e011c1e6884903fa07e40c091ef2336493408285e8817f0a2c88280f904ae039c0439217027a04fc22a824f00a621240f682011d06499a042c087242e497409e828b220a095c09f8085249e093cc2780f520c2110c92b812708224934108818110910216043921724ba04f41e68031008e02149fb886d05164414b229060810b0a2c8828085010e485c12b813f03fa08040c091ef24ce09bc0969256810f095c09f8ee1017e470c1b48087249102fe27b87650e661cac278820729e6335c22880293039021e1428fc9051644140438257019e014c77084f70eca1ccc09f84f104e60ba405f885f1bfe114492e906124ce04dc1ed8d02819f033c15a42e984ae07c415ac37323dd0a2e52a8256850b095cb04825709d2497427a924f079a131452a910504b25d64830426fad16493212cc44b1b09095e8a482591bfe095c92e426588aa3f2212cd149038a09648304181a42e07e40c04259aaca45220c0c1812335095e2cd926284a304b4933424f87ae06562219256811f485c44a8f71006203bc05480d503fa255c9fb926707920f34926925d028e06543cf820f2386274c8cd4037811e037c06382130152589c06f824f0d621aac223924f0896499401b96372ea200ac931825122924fc42df80d931fa418451d90d084a3162c0b385b520c2441492e83cd09965d6201bc24f2c4e1aac06f924d006e452425d85b5124d00de12782130152023c99d919b03ee589c355844b24ca111c9278037012e36ac2ca925c806f02a406c858b006e04cc830424fac4e089c7708f808427589c770824f04ae3e020c0d2171dc207cc0fe8201238647bc0c092668423011c0298455249d075e06b80cb0359071606d80cd035b495c2258fc88303231cc11828482af09542f29566828305041b9921682830ff492e813d06160f4c07a802300560664105906109225d3c0e282530bae3dc40a0841524c50506b3e839e824f2b0cb22412386322134178411182920c7c29840ff8d5e1d841d5974b28ca0fe45d38439274e03ac1f68657004214b425d40b9881632c203fc02d1e6d019621583e501d603fc37996b68083128c19f401380263b4405c80411c3237e407b811b10ea010470c98291bf1004e00980651bb2048c76480411c3237e42e585c908963b5c26983b911e221f44b7406580ca36ec0208e191bf203dc03f80430221048e0328dbb008238646fc80f700fe004c02184471bb204460658083035901960208e191bf203dc0328ec700260f942068da7085603ac0a0818101fe1bcc05786ab021e048c4338ed911d2049c764814f02222fda0a0c1411daa004c6fc80411c3216d42d48e551dae134c51d8ec9019a084a0a0c0411c325e5c6fc4127879e0502091c01300ca3b1cc24823b01d637e40208e191b4e1bc473c8eef0b9a171c64a98ad1d163a1c758411181d610ac1c7981f088a10f412c8f928173004c0208e19099a133c76b84431d91004e6fc8ed50082386407b80131caa3b3406d88fa8027010470c8043081a17342e581231c6e03ec0098dbb0062021441888672c8a37e2009cdf900ca3b1c0888ed11daa0f9c20180e7008238640918e3701f63b34021840d0b9a172c019810f002621c4040808711b2376409384c502ae3b5c2c784d3154a3b24205814f017218d40dd415780ca3b1c1f3840301ce16b45048a012632031a093c0412f2e3862091c12302223b440328ec71daa010470c8df901ee051c1f38ecd008610342e685c901ae216c0878dd910ce0384ba288990042099c0f681d710923a2c1ec879f1db1048e0b38dba8223049c72a8ecd1bf2010470c8043006603dc0ab8ed70222048c6ec80d1035a020c0438dbb02ce38da0d6c5cd0b96537a088c0411c320f5c4b7887d122204442cc8ed482af010470c80f707ae13342c9828a824f3b3406d859f1bf20104bf68e188247010470c84cf08aa3b22032c0650baa01942e585c70736055c76683eb035a39540a380ef004207b41ea83c9024e3b64764889b2ce2224409141ad808238646fc80f700ca172c2e381ad0b165e4c02d839a835b37e40ab8ecd07d6010470c81ad1d62052433a87b11db906b66fc8065008238642e585c7073637c4c01979707aa3b2417f84c51db24d4c745415780ca172c2e382648283172c2e483b2824f010470c85c907a60f441ea83c91da23b3476c8ec9028e03bc4d9850d2ce23a2c7588cc91cf10196473887100823864c138df8808337e40328a551c6e03e40208ec7081a1724b0484c5024e23ac6cf8ec909da3b44b3e85a4824f01940208ec711be16941ce8ed080cb395403286151da101960328df900823b1c20683d30aa6237c473890910e2144cbe384c5084501966fc80411d8e17240328ed107a616542a98ed711ba239c47488712f8e630471b80f5279639942628f3d1d9101966fc80411d8e10342e394572af613b407a801b1d9101060328ecd0282010472a859f0b2e3b446ff8ed68083049c71b8df900823a7c6d3813f2c12558c08181571db2))))) (q (q (q (ReplayFast.packedGroup 6 0x5e14bc4411badca13448e5410586f24f42081c0f506e60db41bc922081eb03b41b9836d06f203d4082811b0036049c52a95630046040c0638343237e440c7e2832b04e62bca093c37906da0dcc07a810502362ecc864411bacde4c6cba6941d021f28fc14a410586f2006c160837306da0de4082934f15421cec162810b800a1e8a082c0f505720dcc1b68379020a1fbc07c8ad52e9a0d14c5981672326091c7b3410586f20ae458e95772ba6169a07ac37306da0de417e80f505720214082810b15425d341a298b302ce2b54086d0a5048e3d02085c37906e603d404282b902164c5c39d934f27a2169a085c0f505821e8c00280f8820b2954b048e1f068a530407ccb0906ae2c7207ac2fb05fa0dcc1b6837901ea2a84ba68c472cde2c74afc8a55216103d61b9836d06f203e41aa8cef283a2bbc98d80f481f30dcc1b683791612251407ace1f18d1039607280f506e60de417d905281cb03941bc902e81cb0db41bc906901ca0dcc70f80e706f2006c0728a55200a0cac1b9836d179a4efc1758b0881eb0db41bc906881cf5b9415c974e81cb0db41bc906906f23ff41b983791bbd035e68780d720520bfc7f840d785fa0bec7f44037942200da067c3fd025a16ea044c08921b102fe91092770f1a49fa047c34305c6558a044c2ff2395021e32387bc810b0de400d40619036529202dc76906b222b4cad4051a5ce20ba027c5ad0b6a35e2023c7350e7e13fa01bd1c71422435417f921a80670fbca6a401b809e497400d90d1008e31c4267924f04ca013c92e801b21a2011c267924f18e2014400d90d120c203dc095810f009e497400d90d1008e133c927806100b6495c2c9926507ae4184095803300863b8443693f7006e485c36c81f303fa08048cd91c323de499c0cc85ff08a6055c227827b0d1900de00d90d100864184019812b009e497402d925707ae21b49fb8047099e493c2628061291e0dcc05481ff03e200dc933405b80b6006c027925d21a2021c92784cf1f9241840428860810f013c00d90d120c2110c6389796810b0184027925d20c2006c86885092f2d016e030804f24ba021c932859324ae02141e6805a810b013c92e8061010e49942c9925701ca16548a4801b18e2434483080f7025600cc0218447249e0224729924d010a20dc439811a8113006c868906101ee04acb20408587ca0212043c061009e0962042c1ed030205140104061808e013c92e801b21a2418407b804318e2133c92780612f720652030c01b21a2418407b812b021e21c4488804f24ba133c927805f0a2e01848a49803061a485c1b980a903e207fc0fb91c324ce02248cd404f8022013c8a480850b16018600d90d12fda4182027c18b0023006c868906101ee04ac087806124ae0044932801b21a2025c2cb9149009e051c830886710e625bc26284d30ae2493c1f0853126f62c72027c14700364344008926500c2495c83098272f2e219c43684c509a621cc927978707c214c40279217178e0bfc01b401180c2495c00d90d120c203dc0958087011e0044ba281671f923dc442d9262811f021c03092570036434483080f70256043c433944d220a05c4bc198c51f91021e008814704ce018492b801b21a2418407b812b0086043c433886d289a238c04381671ee2035cb1a92631f92038422a924f079637bc424924d03da0f9c01040878036434483080f70256043c43688e310ce5134bcb84c50022051c133806124ae44140438fc924c6115492783cb1bde49341f3867526322802043c0d1127d0046030925700364344830914901b60042027c01b21a2418409580330086013c3d980a924ce03741ec8f0480c301840b683eb20c2006c868814701de19d400f921707d603bc0a3801b21a2418433a80871b66470a043c78b242e008483082031c52466a030c061098a011a030c3eb0036434483080f7025600cc0218061017e051cb3980ef02ce00847b88087003e07b408781d7249e21b424e8251011d02fe00d90d120c203dc0959149038a5fd2030d26500364344030924f09a6011a030c061010f0fac0a3967301de00843ab89a50726111431f84f90daa504a030d26320c2006c86891490b225fb40668060808f418400d979721a100de9a991c28037011c8a4801b20c200dc0859105010e4f2a01bc0bf008e452406d80d3019a495c7b88fc9036a00da05fc01b010e011c8a497b520c20434882401b808e452400d80bf24c9021606d808524ad021e02391490036499404380bf8b22498a043c097008e006c9f8408581b2034c06691ef1ee23f2423f821280c3111c7e4405b888e493a023c18b008e497400d926524c6163404b404783163b84c0084c509da13bc927956301ea040c7ac9061249a011c90b8135021e219c4748e52808f3b84c0084ef2ac6040c7ac924d008e3d841f58ebf09da493c10a820d040e499c8cd91c3314e17642fa87611709011e00d980109da493c92b83cb14aa011c27784c51dc2515c0819061006602141b680a901ba3d649268e5311e20da490b805b026a0182042d26524ae492440683431bae163c931401b9bfe006a02dd21703e607f410081f90302470c8f7926723360504926401b810a006c0eb8f708037021402d801b249d016e22a8fc900a303440ca401b80b6493412b8087242e0a2c042910520c203e492e926300a2) (q (ReplayFast.packedGroup 6 0x62f4ae9815330ae355a0a9d5d3000a324209fd2f30731041606a824517d501fe2af83f50fb5018e35192d080af0c9402b80630636346417d99ca80c70c9402b85c500fe0b6c18d87152772018c0828de90165041619280570b8a03b418d87150eca19541f4834680c70c9418d87150d4a018c256407f864a0c6c68c835f26b5015e18d8ea101da0b6c19287151a4e1d943e7934f27720524010805706ae0a7a02bc3250b8203b416d934f064a0c6c38a93b9027e56b43708d1912a214642c58ea10292008406486dd0652114c03f810513b612d42528455030a015c054917b22da456c8918fa9081e1ff202bd56500ae220c44388d111da054c1a790810ac211ca0a9d05b20b2054c82b413fab5a1b84192831b1a32254428c82db0e2a4ee4750934f029203b403f87390d9a182c6ad407f85b64ee4179876503ee130409f838b00fe59621abc4df09c252f21a3c7bf01650c6e16d8765269e0bcc7ca831b0a2a223a19fcaed15ae0d6c569430d861a00ba192c48b090a2a8418fc31b06320082186c07f2b710bee16d850329ea2a8211ac68b046e08d423a42e987ee1c5216fc353024d0b666e685c1012d0b4e596861d16510ad630885a0852b0fcc2ae8469082e0c4a145c985132654aa142d74d182d0a0e0f19369231109ee58a8aef163a568c58342798eae1ed20fec1fd03e646c2139c5571f6909be84290f1248239748ed426594aa05ca12cc6a907ce0fbc21842578a3e146c0264251812a22c2127c01d14a6167401b424b806e2cb20d6c429035908a606e80d51eed084e417801a84231b3499941ff95da2b7c2b98adc83ef1e2472241d786ae0b543ba8840838b1dcc24d949312fe1f8432d865f2a1906d687897b5256906165b68b7716b61dcc366848731ee2b7c34e81b5038a2dd43a881d70e2a183431d86370c722dcc0c285c50152141c656897912e624ec41d85dd04823f7a0ebc487001a15dc2e241c58f2e2c3a0dacb6f0d9a121cc7b8adf0ad650144ca899128224b9441d8b2504f22be416085c31f6e0d4c1ae8b75102e2ce20cdcef30b8a025a0ccc6cd18a105fe414831d010a0e0c0938e7f00e2099c1b282db0336140a076c08502fd01c6038842100e252641b4806080e306643be882927ca15aca4c83531e2e0d1c98c92f300e203b40da8537038a0b5410881ff03ae2d5c57a81f7169d08463be858727c907fe5af8b6715ee07de3a899b883af4bcc1a38f170efa20a49f2856b033201c40da8537038a4c64a4c835301da075c5818b750956126ca0f94b283af4bcc98c83471e2e1df441493e529320d4c0cc807101da15ac0da8537038a0b540eb87510b062c4a0ebc69f2db252d410f8af8838b2cd45a28b3912ca2cf46c78b36836b06643be882927ca4bcc67181ad9052149ca0140ed8ad61df45988af116422c7c594821f01da15842b18b250af2025a076c7510d3e39dcb6c897f0e4e0b4c9ce94b30e7a2c92038c1ad0d963c5c042882925e601c41c185a71d96663407680eb07f506b63be8829064a2a320ccc829010a01ba0cac0f72d5d06063998bbe82af306462e415387a211f2076c31d01d9051616f83fe811f1d8404741418e9e4c2a09fc82d092504f601685ea8277080c0a94137903a0b6209ac6cb097104b63498fb28187030cb8b412786fa00341bf411b896e2ea2082c61f1e1103b6164822881cb1d1c73d40a181423f12042c2cf059a021405fc52b0a5a0082042c829010a618c6f2408590520b3c00f864b0a563c743ab8085064a0b3425f885d074e0b24006843f0e926502042c2cf090a007a006c37306f2039404280bf001a2cc205fc37901ca060c05f81050036003407641138fa2032a082c00d160e0034164810280131d8c0044103800a2cb207acb3101db2c7c1a58ad681cf0a5458f835915e103960068b0681970e1c62f40bf8eca0dcc1b683792e9a56b4aa1935b05b61a241788e810a2a60da047c3a9095a4bf2042cd39010902267808d00810b4c54cfa8716801b03941b9836d06f203d40428aa12e9a021c00d92210cc643646808bcd2cde0a0c07393bf1f9e46740b38f7331e6032c006408794aa023a042c0bf010a060c03482bd01ea0394076837306da0de491081350206021c58c8e1f21b202249978c0710de18cc462927f04020c5a043d2211de2191c3aa808702760f9c772808902a617ba081c37306f2006c04282bd057202fc08187170b4d040e1b98379262a4bcc08140bf810a060c03482bd01ea0394076837306da0de408980bf07ce3b94203922124e249a493581350209044e0c18085057a03d407280ed06e60db41bc83fd025a17dc74189ff24e249a49358105822621b44718ccd24f5040e38b8b18810b041407a837306da0de49108379003603d41b9836d06f202140938b08810b039409a808501ea0db41bc8103023604dcb72966f233a00a40c881f92ac64364997886d10de225446298ad062e08ec0368cca826f04d48e5808903e6074c52a9609220e631c43788c5062e01b47d0411ba83a4c6c8e581d31629040e07a837306da0de4093408581ea03941b9836d06f2040c08280850236049e4a28e1f0111046e09a8af303160db41bc8c0f180a281412581830592019c60583c702360c340368c1117a650742388c0924e2184c096927e82370d2c08d919d03f233fc45f88691122) (ReplayFast.packedGroup 6 0x6ce39d8430822302243c28017165a04443be835f06e606ac09341118f0a005c044881f165902263c1877d0f0a1ce439d835f2a624b6cba683432b1a07ac345823702b200bc0d987fb01120444b3c424f87025d1468f41b38e760d7c1a192db046e1a2cba687832a6207ac3c2958d08621df439c872b11624e0cba68159005e093c08883771c0e0e14ab981b333ae125a127c1592e9a093caa984fa849f0dec127958b0ab64df40d94111853e06ac4d88110887f0edc09f83b9073a324c1e844338366336a1a8c6a30865074e3c2873b03a60d44b188bd508630d7caa843518e760d8c0e98351144a5d021a8c3510f061df43c28af716c22d946498b6286a31e1459141d388621e0c3be87850ece1cec1af9551087e111456b8bdd17b22f6c0e983631749074e309869333320d440e994111cae25e42cc8cac888b1df421f8389086210fc1af87830f0a1cec395874d088a359c00b953125b65d341a18c31043208dc0a6816102b21b042278d5c888b10c43a6843f06be1e1439d844508a2304c67386c10552184c1a1939902c2157c6704451886210fc222835f0f0a1cec96d974d0686086411b814d02c205645b1874d0f0a1cac00b86bd192630bc227c55f1e5a06cc5a444458e760d8a21fc3730f0a2c32218c78507ad0dce1af935b103e0c9468c805706e6049a215c56f0abe3692214d673001a3a821a4c6490362628a184c34913024efc1a18681046e0b8c61f4007800e0c22211d70d000d106647290cd2496494c7b69213025e275a20bc3cb082b025c5c7812d172e10546a68d41189a168220acb970eda56042b1897f1fae4e7462694cf1aed0e665f38bf10abe0e62208c2e91e49051612d8f751b5a2f3a02fc05f1bea143cab24105a4823df408290f081631aa49a782ef0e82051405886f51f1a05c2207c82d0b8910361648e9482930fbc0a4802084271ee428687b480130024109405180120142065c009019503d600480f4841300241044409801222920bec00902f9101e00485a682af00240ab41a9801206a20fdc00903f510160048744880700245e543ff801219ca1fec00909a9076e00481da87f7002456743f7801237ea1fac00919950fb6004943087d3002496543e3801228c21eec009139d0f6e00489cc87b3002441743d780122d9a1e8c00916050f3e0048b30879b00245ba43cb8012330a1e4c00917410efe0048b44877300245c943b780122e621dac0091ad50ece0048b1a875300245e0439f80122d5a1cec00915d50e6e0048bf2873300245fd438f80122e2a1c5c2e3005d0e1e3e684b129090be60c582c905f21b3ca41437f80123b9a1bec00932110de637b87011f190db641083e28487090c1b68f5304823d1a1b6c247048a461a121d19523d2090c7b44105825e04121acc3f11f5d0d5e2e38aa2868f1cec3d0934e859749dc93e859522a905be36598f7026a178c0b78f9705960c7a0b7c18312c605ba18dc3ef024e02544b1845685f75ab418a42958d2a0a52004da070011033e2e085bb1a4e19fc0a380ce85bf215c9179224844b0894159c00516390896159822505a7001458742258d7e37dc0f4874d0d261f4436e822506a605ac17d8d692cf654642b582d30fe215444ca830b129a0b7c6ce882f0b624f1217dc563063508960b581e90e9a0bec169834704490b4e36e861d05a601b459e43479bee1afc9c78995129a1a4c1a385f085f737dc35f938f132a253434981e90e9a547c17d860d0be208941a3c59906374bac04b42fb83d21f4417d80050b4d0bee52885ec856707a43a686930fb625fc96499950ad60acca688b392baa2c92159c97f25922af41a999950ad610646919593161d0a761df8602827f04fc5ce426588fe67da0fac2531e05070605b8170830b09940b8416f87da03bc010415395ce098c5c3414f874200ba020c041034504ce45f8316822b094c10584251e060acc7b5870308563c7a083c7f322d203447d2410382921ecc377407781f6045203ac1330fca5e1a004c00900ea01dc2f6813e80eb00243cb80770fde04fc26d80770f2e04fc03a806d020501d600280750d5a1e5c66785571a5604fc3a7876525c21a3c33886ad0d6a648c3cb8077094a5b449b88cc10a0e27bc1cb814f03ea24c40168995132658a449d89390e76176c0a0860d0c062e3a03ac1070d6a648c03b87970fde04fc3b48005199e2f1467886a30ade0fcc2ae93d1258a1ab403a86710cf234ac1bb836b06ea171c74a817312a6037c14e8af2820f648c3cb8107000a3452083d92300ee1e5c09f806d000a336203cc12b0ba501de03b95d3340e32bcae980770d5a32e403b95d30d6a2f0c03c813f02a611a4a0c95d300ee1ab463f87c70eba4bcc10e81072dba0e5c0b78c991bb64ec4652416f8d2a1b7497687bf194a147c28d83f303824eb426c41078c3a1d743e48923127625744bc86231bc232fc64c84a325da1e1ca1580c3020e05ba03cd85700ee574c6624077aba6054c20592f30eca1e5c00286b5142a364435693d11a1a01dc38b934f00ea01f403c93db0aba14c49768d8080ef00143cb95d3027e50640a986ad1b32343496286790ce24f443a786b51a62102c1bb81851d2a141c03b896a80eb1c5c175807504063a5470f8371006d06163b7830b06ee0dac1ba879302e605b44b99627029a4b9414e866c82a7))) (q (ReplayFast.packedGroup 6 0x528a085c18b06be03bcb048371001a01e4097826f021504be1af818b0865042e8f19041217246c40fe8a6881df15ac2208f4a81c320a420840ad80f2051c1b880ad178d030603c814700660bac09d82031dc9021e097812b209d01e60c5807901de0fac1bb801f2ce652bc0a3807906ee148407783eb1d120da428680210182141c00f831f2ce6004404384471a3e1194af092ed15fa2bc43bc8097160a0f4457c86c30abe15bc05e40c180220fac18f820d0a42214c5588250810f1434c538377015208340f680ef01c251e404395971a3e2bf46158f0d04822bc418180c11f6103861bb820d0a1a03bc93f926b264246742fa8241032622247e797832b2e4d2c20340898b123d2c52d407984120224b3983e706ee042c0708149001a1c541b4830b0356001403c84dd1772130a03cd67307ce34b400680a9054a01e2044c3230111042e104801706d20ddca0e80e10292003438a810b2af2347c57f410bae8a5e0c0b840e1841200341bb814906d20384a0e82c50e761df4b398a0903560f9c156821081c300341bb80a90412052438a836901c259cc1f38d2d04ce0c2c0d580792b5a042a070c31d06ee00440a3800d02920da4118829710a60384191802115620f9c10a82508463081c044c187017d01e6044927124fe41a4021807884230854179420984120c74108800d06ee05241b4830b0462093ca57854f0549093e1c8959f2af2093a152c00d0e2a141c5638b9717360edc363874d1aa908c638a94af04622b1c57f42318eca119c3e7959f26b60b6c26f84e12e8a624a104c21102920ddc00683690a0e061c118820700220824a5780a90e2a2bfc563949d28f2021c6a1830317f90826103820d0e2a05d468f824f2f06565c974980f269636b4a3c840508120fd45638399041108460c3821106ee53040a4800d0e2a0da4118820d040e0c8c4298ab1001209464f884068463138c1934211828e0c6410880e10a36008210aca3531fd084618c8147001a05241b48297030e3b94b7f82ac835306a4118839a829308540c38148841315bc70d41ad80320f220a5c32500ae003468c935b06d22a8206dc1ad016a1d341048561298625fc9ce818b22f6162c24385c1254e15ac06d94b3093e5e4c8404137804e062c09b874d04122d643b484870e2a17040cd860d0af6141c5a4878f12e24beca444137835a04dc05ac82d173e08445b280b502962d0c0c58057163102d61048573038a15845aa8a97016a14fc3068c2d1711084641682508413082497582110316015c58742119672121c1088adf0696006a13bc34b1d89094624399f684134bac1e6414b827e0ca41a58b1905f22ba20a0c3c90d8e048e0a58123073a006402783d101520a94153837f02820c2c55083b282830f3c00c804f06fe0f441e4835b027e1da49c78993117205040c5809700360f6c1ee82090e3e1d3c182838f25de0df2104c06d1aaa143c288884711a60d3a0a5c1230032013c1bf800d0283015c1d9412387a200641e483cf06b6013c1bf839d043604fc3b483b7041210fc9c886970152263c4ca800d2b16189c312936d129a257c13b86eb03960ecc16d81231e060504185836707223dcc1eb8089022e052a0a0c3cf07b60f747048aa91aca561a081c16b0799013e1d9810307a205fc0274103863a1d940818141098e00141c183470ad20eda0f2c1cb18f60df2081c103024d05060818c77258e0eca081c31d0765033e25180c280330ecc00c804f800a0eda00cc071019e0f5c1e7877b06a20efc16a95e5079a126c01387c5012e04fc28581e50772172400c838f0e9e222c4b881408033079408183d1009e1b2c3e586a5103e4d941608361003253aa0f2c10319520f42081c0cf07ae0f3c3bd8351077e0b54af283cd0936009c027856b0f8a025c3e58071103e04fc2858103071e171c3a7835711fa0e7c48286a907f2135c1d782b68207207c352810307be4bba081c81f06a20efc1e7835504ce009caf280cf07ae0f3404b83b906fa1b1408180952636472a081c06f288e0e7c30694cf28da1dda067c587009f009c04b986d027e033c285804e819f0eccc36813f06a20efcaf283cd004e025c36583cf05aa033c1c7883507ae0d5c1cf881f17de09446b081e51c01033e41a83d707661a94af283cd004e025c36584c50ada207c5f78251256a1c3c39d8103269d013e41a83d6804f208418386cb0afe52c4243804f0e56033c013802b005a2664a5e40418af61464020878088e31a4cc28894d12762c4c30e8a031cb663a47aa8d9d072e2b540d38465054650f2235c0051619114e14093612d620d92201d0cf242a0bf4923423188a6100a05ac3ab193a08c405a84e4842716e41094457923a262c3044453835215845f0445190762fb21d2c7df0fc21c64a94422d87ea01b406541bfaaba06fc9c683a5045a11da227c573038911163bf84f30f6d10ce0b58588809f15fc6df8487026e16ec067804e86e71614a05430182220c021a8c11128350a169d4883b0c1101ae960815f00d5074e5b8856116a506ceaa1934b050904461af807fac1e01fc04b4089a4425c7486c407f811206cc56b811103a61e0c3be87850e761cac03f850b1a0e0d7c0b5953125b65d341a18cf3182a08dc0ac8351086501fe56b81d30efa1d9c39d835f068605841e78b2f164a1a843a6856d00fd) (q (ReplayFast.packedGroup 6 0x59cc03c800f024e061c01081ed0f16004403e8f4b2af600ac82e9215219e100c61082fb304d00ae008818b006e59cc0a381870042001c41497af00fa3d2c20581ed0f16003c0068079005a413c83290411ff2021c17e8315117a22fc439944500563ce40b38077200500b6008818b006e59cc0a381870042001c41497af00fa3d2c20587ad03da1e2c007800d00f237d490e90c523c648fcc13886710da21fc42a88e300563d940b396b72202489c0a883d5267d00ae06a8eb6800f061c0a38037004200ac003818b2ce61d5c36a83930086116a003c02b0022062c01b9673028e061c010804300fa3d2c00680e103da1e2c03c80070066080c016957b0022062c01b9673028e061c010807d1e9607b43c5800f001a01e40448167196a00e412d8398811302246fa9065208209c47c54089a43a3f0c8f188af220100b69188df50e6d001e0158011031600dcb398147030e0084021807d1e961d5c0078079024e1e6c3d68007005a32ec2ba402da856129c0444007800e3bb2015c187005627ec063402b801e00dc0c381470042062cb39802d008600343ab86d5072634cc36d84592cee00ac254868b09820a649ba8600805b061c0a380370042003c0068025005a031c0ee822f31fd00b60c58187006e59cc0a3802100861d5c01681df0726116a016c037001e062cb398079005a010c093879b0f5a0226b29845a80fb1d5c34281cd281e19dc1a440438316051c01b96730eae061c0108011001e003403c95091402057c0ad81270f361eb439e8bad1332062c0a380370022280400796732a12057c0ad8079001a061c01081270f5a1e6c39e8bad008605ac070846105ca00145a940438316051c01b800f2ce6542403c80111402049c3cd873d0f5a1d5c25284c102ce05acabd800d030e0384010840b008601f41c3818b006e59cc007818700f20014060824a80fb062c01b967300f2003c093879b028e05ac006818701c200840f687570f1600441c3800501821e8c59680d714a637d47ae40438c0204c40d881a080733de493c9207247243ac83e85fb24bd00de008800f031601e4295803707b2049a01bc3e107d60fbc008818b001a1ea401b98070b1238f201bc52b0316061c0a3808f001a0fbc1f5839507ce01f4008800f00f2059caaf84351aa215d438b81c925b635cc1218dd7080e10641bf85631ad100460c580370a56004440f8428806f003c0c580792ce6206c0934011802e1f2c007818b001a01e403e83ef07ce0f842959515172e00440b3809f0aea4d3c5f180370ec257940c58507082e358c6b383b51abe157c02140378aea2ee4aaf8f21021200dc11a92da806f2cb413f81e70e862b4401b825b0235004600b852b172e54541f383ef00fa061c0c5807900721d1c252934f02e20aac0084043972e04b420a87bb1fad00e60c583e7002e14ac5cb951509821d84b358011812e00645b18b71171e0ad45c3400f808614ac044809b100e010c03896090efa0d843e58187015a003c08583710316003403c814700421d5c0308ab717ea1114a39820f020a045c00889271c7605c4260857507f602bc25481a50965004600b8361085a05c4bc180110072046e20284090abe0f2a08bc11b1eb205c421781c1084e3652082c7570e7a0e1c96096f30ae9026e02180890efa617a044c0430f16003c1b8818b001a02a40448a011c4a5f947a590848113003c1b8818b00f20222021c00d03160dc4007814726fa1bbc021967307ce10a403c857513b1022650097e51e964902021c0170aaa0222007c10b06e2061c0c5800d00f2051c0b3955f020a010cb39937d0dde10a41e383e7013e46b42ba934f025604bc16f8b49013643245838117001e2d4a04dc09b218504be099812f191e3dd464541339eea3182097c12f16320c3c0078c8b0ac60f2a007cce5116e02a4114800e825f2ad400b8caa8257062c1b88010813746ec8268f6323c229d406a82451f8253ec13381f10562026c45940438f160414aaf818b028e059c1b88187001a01e452280a9002204bc0a280d5048a04ec40084f900863ff486486632c9604ca021c801100602a400881450062291402181491d82414c8df812b14ea3f14a7d82672a4e5804ca78c1f124e490c2e992348293091406a8a41051e40bc53a82ff1f1e0c54a7d88c304ce51ba0a2cf4f1e763d0472e8f668277061c056818b06e200440858406825f062c1b88011001a061c05681670216096c20341058316051c0b3810b06e20d4c0c3800d00f205d4019812f06c20a44149810502b604ec05681810e7a14ac05f877f134a080c0ee825b039a15ac0cf84650a0e00441fa840530b2159a09dc105025e0d840c381470066062c0b3810b06e20034b39937d08520f9c1f0809f1e4200247ba8bb92a3a05f43b28b35263e096c5d84105825e061c0a380330216062c13f81052ce628241f383e103ce2ee4a8e4105825e0d840c58f4b0b12099caaf816706e2003403c878b01520414008412f830e051c019818b02160dc403c83650276202413f410b86e2061c0c5800d00f2051c1ae835f01de042c019813b2d62059c097814900f2062c1b8835d0216061c0a3803302765ac40b081672dca0d7c006967326fa10a41f3809f011205120a4c13b0322141c3c580bf03da21acb728cb5036a42140aa91a88277078c0f58a090efe) (ReplayFast.packedGroup 6 0xac00896e500fa00d40f9820100b200c4015802500220dbc8ee8f4f30fe475401d8fb126e6020c44194453026029c05c91cc80770dbc03e803503e600ac10091dd1d36004410580e305a262840cc4035806200ac012836f00fa004401a82ff2dca3d3c0698086806b00c4012800d06de01f47758035113a00ec188403580fa0dbc6298311117a230443988850f564d747a14031805600341b7801106ce008c006836f002201f401881f32dca448a018c00d06de01f40ca901680570094006836f00fa3bac008801b06ce099c1ae8281050e00c401580231e8a448c7d481f3062200f445e402b9dd600ac05080f480633bac8518f9d1e82020c50d402b81ea286c17f80831e9d0096006836f00fa3bac1b38031004a099c144827d05020a1c01a80a1019a015c01582ff1436002c9f0902e8057014c0068eeb216243940f98e31019a05dc50d8887010260e401590da80af3bac02f8e3100ad017e17f8e9b00af286c0408e4c804b00c4008807d06de0d9c03b807f004a015cb7280a100ea51ac02f4075819a01d417f8087a6e6220c434932f205d01d6029800d1dd642c487281f300ea439435282af21b6179c9e94057802201dc03f802506de00c403e80571f3a38c4066805f2dfa3f3485881f3290e439403ac59d21d9015e0088077006201f41b7802500ae024403a987f00be612439692fc80eb0034775861700ea4dcc4be8f8e80af015c02f861727ea01d4802405fb0fe045202bcdeb1bba391a012c367295a60dc01282ef2ddd00c6006836f00220d9c8518023006200d61b7801b06ba03d2018c00d06de004403e836700ee405c2f480f72d5e08040f99181224618bc7e64023ada62aa2008c05f00fa0dbc00d800d0046023c04a836706a60a8c00883a917862ebc0578775065208b458c8085177a1a4c4c7860d0f7a02541b78367001a0d9415f82bd0502138cabd8aa880230ecc008836f003600340119117048e3d1473a808f06ce01fc7d480d122da101c1ae8057010e2aa4583401186de006c1a5800d0046445c1248035011e02541b38353054600c41fa80cb14421dd4ce2836518f20a044c78aa90c1a18540084031801a008c1b791170036091c7a280e900fa023c04a836706a60a8c1ae917b02d600b40188c6d194a32bc2b08c91086e0994ac58bd7024a306c55440318036445c11e81f922f61f5c1248e731cde00c4044877515de4f0496889930a7214d4a2982f71c2102266fe90168063319460186c7278226549b682750396327c55493b3107d00b62af8b0e804701f41b7801b0046017c01881f90272023c04a8353054605dc44188851122230418883170ede2c741d98ad5080e1f0c350874d047a0d7457780c10d8e4f04bcc82f7132a264c4c880450b8e175ca29894f107605840168539161d00c61b7808f012a0d9c06480d30062314c143874b00fe031c22983290f9e37b404c86f9089661fc223844d0a0607bc7be8f7f187a181c16d818104e605e478c4087884a08145e68f6b1e05017e1b382ea8063023c1b7801b06ce00c4006836f113a023c30b8425019a37ac064807d004602541b3835d00ae61fc7ce8fe500be114c7cf8fb10142202c0ec887a80bf37ac19e833b1ed60bc45eb958b160e306c050405786ba1094022833d293e3dacac54045801a05b2011c08f06de006c1b3802306ba00c6175840680470dbc056918300fa11bc044808f012a00341b2809b01760b3c02b80230062429417f8b0680630dbc006809b015a460c022807d0272408c043979d234a017c2fc40238dba01147428c5300fe1be406390f91e9a468c0118f1b006242944859457234902ee1a982a32b1602ec7d680e318a6031c87c80231e36048485240bb81760384852949f010d0386022813905fe0f3c5968b3313521414350876901ce4fe2056c36f00fa04e40478205050259bc05696b118a63eb40708f031d9e3d32070c28106ce25140e58089012a0d4c0428b190546030658e8aef192e1b1c06040ad85020d9c4a281cb011201f409c808f06de006c04a835305460fd40658775015a021458c822d15e61b1ccad80c184364daa056c20503960a8c4ef8f0305a23eb47a680f1010608fc8d18a1b1a8e3842044c36f011e006c04a8367015a0ca4060820505024d0c1168b19010a277c781902302ca2144044409b819a026c03f8fac81830dbc03e846f015a0ca4047807d06de006c04a836705d6408c1168df4815b01f41b78139020a006a047c07d06de0d9c006823b011e0ca405680af01c20302082d023069a5f8446940e78c4a263a070c3290476006c1a688d111065aea060c01b1f5a0d344698893315a58340c899cf1f6102be00d9117069a234c44998ad2c1a0644ce79122815b003404fcc5300fe05a204dd11701a63d32047c2b9012a0d92044cfad1b463d32043d0f91f5a106c811407d86de0d9c006913d00fa3d9c03f8fc5019a3ab4829407f850e5e0a03ec36706de028c006807f00fa05a203fc36f06ce003489e81af1d9d01f66298fc480ef082c0fa4043a9ce49aa01cc6dd07b100de03f956a8067043c073402d86421f6a015cf9132210086a688d28802344f48ba86872301003e1618b9a800f001c0c58147006e59cc0c380210022003c0068079024e1e6c41487ad2f5e00aca848a0102d6056c39e806b14c500ae0c58147006e)))) (q (q (ReplayFast.packedGroup 6 0x2e1c3a8847f00622d040c595011872141c2948525007e2e5c2a6830b2b223e8a01dc0210a660edc0e98b5300622d045cd800f165a00ec5cb874d2a921d4c5b18aff007b15ec297403b801e149c0c595010912120c00f803e80630ca40078031007611fc0c58c391ab100ee1948b9b001e008429983b716a6356459687a300821dd47da95bc80630ca4007882b1ab100a60078aff1c9e2e6a007c029004214cc018800f012e603c1a984a30ad6030c5c794af0f0a0edc2af8b2d2ac20d7c40d8aff16822e5c58b82d50e9a15f4556815280630edc010809700620a144c8855f005200ec3ef897f273a00f45cd92f1280a4c141a98b8f029a1e8c1848028807b00f4a9d8b40807b0edc0108457282e603c1b08b2d09562bfa018c3b70042025c2af8029007601144c3897f273a00f45cd804716a61a7ca40953b16820cb4c07836115fe28f40188b8e808f1b5c3c287cb004214cc1db953b16820d2c58b8ae70eca1adc69d81c0808b00841db8bed298a011201ec3b70042157c9ce92c9260a4bc4a02814d06560d4c5c78309168100ee0148021076e1d343a88b97162e2e1c28e831d007a56a45ff8b53173638e45c7402980420edc5b180970ada157c0238b4100762e6c50981c50ea20d2c014403b96c6025c0238b41076e00842af856d093600ec5cb876d297e2d4c01e8b87184a2cb201dc757103600ec0308f0b06362c5a023c09716c60edc01080471736284c30795b7162d011e1808b1680430084af28b708043011c6ac8021008f05ac5b84021804217cc5b8403b863a2c5a010c02125d62dc2014c153162d00865a08b9b012e2cb416a87a316e2011c1db8555029a00849f588c913224b9419b8049007600a45d54049965a2dc402383b70aaa053401093eb132220ec4bb804900022d4c6908cb300523122010c56b004101261318b16808f4bb45b8404596a600f45c34043829a09da01fc3830016049a01ec03525ba519410783ab0d5e0fe407f83b127be10e40e886d32bda1cfc7ab403b98f20d2c5de4035a5ba06dca32820f07561abc0e884bb0e7e12a401f804927be10e40758093017e4d0423c40318b0e033a015c11106be560a014c31d094a1f343b296d1000e149cbcd92c7068e13040b9982302be01ac16e83a32d6e266423186db313e2eec06f83fa804b025ccd6855f05a5008e05a813e803b011400e8749059a0b3c005800d006a00ec0268d830046007412b8749006200ec0148025001a0dd47794025809a04a4006800b059e0b341608035004a1314164870b0902110c21e8c0d0596011c7b595ed007900a601d804d0252003400582cf059a0b0400e802304ae1d2401a80310b16009426282c91c46385c39a873b0f7e00a4ba692db316638ec3858065005600f619f801b021a5e5c7c78f3b1d9e405a014c2c9003a095c018800d00160b3c16682c100461d2401a84fd0b02385c3df8e230e6a00ec0268025099209fc4b38f8331660eb46c1984b06ea1c2401481bc8077007400682cf0e920b2424283bb071a0fe46068172806b00f408086cd0076372c2c084f52e8e152c1e295e3006900f603d949e806300c404b403b8d9a04046e597470a96117ca1a9729009600d6ba684948063007412b82cf001a103c247840c804b207ca38401d80160b340428023004a00c42bb82c1059e0034193957b2e8e00d4ba6816b01de565cb378589020e0624583801d1cd2035a01ac085059a002c0188ab50016003404282cd064e152cba382c1059e00d42118198806b002c0068085059a0c9cba3957b00620b241608189080e00cc7e390cb248a415489f80d12ff100c640f8327024d00ae8aa906921b2227402188a28053055c00d85df0225009616482cd059e002c0068e95097659e41d3984d0b5602ca011c2c9059a0b3c006802306ea1c0438386f730464d3c05882eb0e8206741868f9306f205a2011c2cf0016049c18f80230a420f9425d4023859e002c093831f001a0b2401182591b85008e006800b05920b3c093831f1942370a008caed138a06b2005c00b00220dbc04a836700465e74080802506765f6c63b8028804b002c0088367269e00941298184804b00341b780230036101c1ae809f0049008e008836f00360d9c006816904a6008c9a784072d6262ca011c00d00160d9c008816904a6008c105836f012a546c63b8aa1005367140028d58804b0094005949f00e60044014825300ee250c6064029830a002a012c00b020200447328185012a0d940ae836f00ee390cb7740238286515c70480293165002e0158011004a094c15c823b001a0dbc03e8eeb06ce008c44e800b1e8a213c7d4400b84a608ec9b9888100163cbc3ad82ff0069002e4419445110221cc052800b01060464b7280a0804700ac008802504a60ae403e836f0046016401880d32dca3d3c17f81951e7500c61b78011004a094c0068023125e093412a8e751f0245b2011cc53005600440128253057208ec03e836f06ce003401880231e8a43dc07d9779286e0462018c0311e863c6c01ad6e51e9d00c69b98883288a220443980a52ef6002c08c82ff2dca43ea015c011004a094c11d800d06de01f477590a31e82034c0bb8883288a0294bbd8083211a314c7ce402580fa0dbc015800d214600947a080d31dd605dc441886900623b3c7ce403198a64234c638ffc8057) (q (ReplayFast.packedGroup 6 0x4ed46d4856b07822c3458780292a62058c1de802a805303e45834009800600b4589875100122c249bc8b068013025c0048b19005200d40018097005a2c4ca4d897f25921d440048b190782284ca028b0d162a01e49e48b06805b025c0048b19005202ec35f8003160e00b458481d72bfe158c018402d960e1dd401480bb0d7e000c0168ad5130600d6a038b0e805b1ac422e402980062bbc0148035162600b458598bb12fe4b249e08b06806b000c3498751114e2c1a016c7ef2a6a5194306827a8053000c58393c1132220eca4d98bb162601ec5854009812e000c004801d006a2bbc36380290d321a7c3508b1316162b549ec8b09053600b402d4035801200d401486c3162a17b400d8065068a0d7422e9531080205640358044806b000c34f86a100632c2cac78ad480531da4001874d2e6215ac1e094d1161d00263c587ef001100660ea807e80070ecc0018031000a0242001c019003a000c1cf8329079e06b41d983ed019600a41c7808928ca30cc1dc402980320ecc065832907da0f3c001839f0052264c49c89952822024409f8059003a1d3cc6a83b900be37a4025804907ae01343069395012d00a602c81ad2782065c1e840198766000c1cf8019005204fc19481ad079e1dd416d83ed006a0d6ccad8217071d00a6415804e80330ecc0d683cf00520fa49e489952822000c1cf87cf065256b41f6801904561adc7a4838f319a4d041dc402980065b1c1cf4019835a0f3c1e8835b129a4db435f8019073a048c676895f007218340f2400382d600a434a81ad0d7e102c1e7877507ba0f6c1e683f3007a025c0ed83e908d20c4c14a8003279202f4479894d132e0f4c20e96ed107a0354150403db44200a420581ad079e1dd40a68161079a04741eb807d007a0f441ad995b132a5044020813f333228341dc403d879e00a40a6816100fa06b41e6811d007a0f5a03ec3cd035a025c1f48cf5288500a60d683cf0142013405f83d106b601f41ce816b081606b41e681db07d200a203ec1ad079e02fc1e8835b0eea0284026840b0f9e08ac03e80b301360f340ed83e906b102fead683b2814302841f981028143035c1c7869b003a102c1e781ad017e19c433c805d073a036c1a9835b26b60f440e380a12c4e36b206dc0bf00ba0e7433880d7071e171c00e8329035a0f3c3ba92d107a20fb41ae8f23014102fe06b838f0b8e007405481ad079e1dd43e18019017e0f44363835b0282656c115826131b62654bc196e5129e09ac1348fb081af00740d68057010202fc1f181231e920eca048c075009d005600e8063009a0242007c015001d00d636e803481a704dc0074027804e003a068c0db001d033e0a5800e803b007400740cd82de003a065c325001d002636e800880e301c400740c982fe003a063c135001d030636e828c813b027400740bf8682003a05dcc6f001d02e64b2800e816b03b400740b38a46003a058c6dd0fb102be68c800e815b140400740a79a0a003a052c395001d028611c800e813f3ba4007409b9a6e003a04cce2d001d0236046800e812b549c0074093a756003a048c9db001d023e16b800e8113088c0074087858e003a042c221001d020e15d800e81034bbc007407f9f0e003a03ecf85001d01ee77f800e80f32634007406f80de003a03bc62f001d01d6414800e80e71c14007406b8df6003a032c6cf001d018e366800e80c31b2c007405f8d92003a02ec6ab001d0166354800e80af1a940074053903e003a026c82d001d012e389800e80931c4400740378e1e003a017c715001d005e3a68b18801b0d440064015880200744148381024e061c0c1842100f2178408f82e933b23c7496d838500550036007835f301e005c0889969006e2404b18800d0fde1004ba6804902b2014c01781ad03d2005457e8c8d15ed00be01783ff074212ea024c35f2b3e00dc0068aee806f003c1b187330e8e572400b84bc80570b841c5400d806e00ac1af84012e9a0034007805d02e605b425d93db01d20564218814f181900de1af81112ad60d7c01b802b04ce5d340078049055204440258343277e0b8c11b802f009a04f40f5404d806e0d7c13381872b2e0132025c35f04ce061cacb804b2e9a20840ac816102ba00bc02981eb126e06a41d0805d0975014e0ac974d02ba00bc088813c809710c402e93da806f0d7cba68111006e55ac133800f009224040f487ef035a1d34bc182a906f6005422a830b036661e4a828ae4806f012c01b804d8056003c02482a9104224dc2c287ef035a025c0ed855f0602159456f404b8506081c1bd40498092001400740498056208400c8097001e1a4c133811106be24040f4974d0e9a603ccb4801506662c3c2af87db130a240c58a9879075e5884586404786d2001c3dc40458e760a72001c695000500fe3b088da807716d4109402380460e22018c1fb035900a61f986c70fee26449d485450e4a1c840314021829a0702007c00f00420edc3e0803b00621fbc410960f0a7658c4a588dbf1b620d4c5b18b41165a1d9c5c78b9709360b542e4874d00526474446821f0d8a232c4c2894f066e14f43ed403b801e0edc34f869916a6536c5c3403180622d8c58b99eb001d00c61db800f007620ac5cb803116822e6c01085332a92074cb9594db162e4dbc16d943280772e6c007803b04ca2d8c3b983b729b6) (ReplayFast.packedGroup 6 0xbb2007c77d1036362a004c5f3000f002458e80018012001c0008b4702d60024003800500022d1cad68b05019237dc5bb80970006157c00480cf000656b458280c9173e1d3406582db003a2a849b7830b1b9e0294576860d273e56d2000c009000e2ccc002801d012e000c19482d5001e01d45cf8df70e9a0044582803300022ddc2af8aad15da0174a9e826303722e340f195450afa05ec5ca93b316d10006001874d05aa002404b8029029a255413b941715da262c000958116b100460018009000e00140078075173e1d3459982d5003a00443e68013005205340ad827715da54f400c4029894a5b44bf298070aaa139c1d14013800619dc02e980700862bb2008c00700120014007807500062e7c3a68b3305aa007404b8b770abe004402e805900ae2bb413b8aad029a0d4c429805526a2589c6db82ea8023025c0018009000e2ddc2af8329000a003c03a801d0026004413182272b1e097404a8b8d16b2069c05186991a420fcc53f89870c1a23ccc9f80508027025c0018009000e2ddc2af8005001e01d45cf874d1bee2ccc16a87c12bfa004c4c2897f1312222c49c883d093200a42a080a70a0e55ca014c097000600240038b770abe00140078075173e57f44bf87c116660b546fb874d0026222c24c817b16d24c349ce801d0662566c19a827706a615ac10c8aed0106030ccce400f8652001c002801d0012025c001801b00220174a9e80fd010a2d642b1800f0cd202344f88b8d0c1a54b2007c01b0022017400e80a9160a0d94056826d259e0e02003c00f012e003400280070f06024c029801d010201840018b3d019a2b64014855f07ee027459c4029803602a4120953314fe18344f08443005d003e0078005000e1e0c02995330006033400d834b017215ac56e8053003a000c03793a51e6a2b6a007c00d000a01c400387830126014ca0e8353003a02040018b43165e2e2458082d50d321d44055834b019a2ba2003c0050172003c002807100a6003400e8097000601bc0038b4316ca2d5416a877b0ac657945b9849b18c639041a58b89037e2ba2003c00500a60074037800f001a025c001874d0ede001c5b08b3f16a20b54a62817b2bca2dba003c003000a014c00e806f001e018400680970052183430880c7006e015c59e8ae3169e2d7c1a58c63000e2db2014c053003a01bc001802916921684af28b4a80531dbc001874d003a014c054869f0ac653147eb8987130a2624287850b0a22504449c883d137226ec4558af71a92532406c80dd0919003e002806100e2014c00e809700062cac597874d001e00a4591939512e601bc41d9581164100a600280b8801f1834308803700ae2ca2004c00f000a0022003d6d10056001c21d400f801e00243b28029094a5b44015826325da3c840e8843a8053003c00487cd0eca1294b68802b25da3c842609371053e28240b996e3063e1c5c0318bba801f003c0048029164a01b40158b7280530ca40168009012e000c3f7855f0782113c14284570052075c4c89417130a2c8c2db8667280a00ac00284a315e20d4c71a8b2b003637dc00e80c3262257841e1808f00e6196c30689ed1652353ca0a80c5072e0392016c00f001200ac0e1800900061fbc194834b005635cc1318df7012e157c1e0802d165e2ca43a6869925b20cac60e402d800601b49f58b8908a22642007c009001e00ae18e8765000a4d3c03a80b50e76049c51b8046801f002404b80030fde003c59c8b25044a2dccad68af900562d6c0168de916dd00b600195ad15f24f044c8883b2b022d2c16d89fd2b465b9c5b6402b80064f044c8883b2b022d2c4c989390e9a00749ca860d0131003e00480970006157c1e0802b001e2d0caa48b36801f000c2af87ef1bee56b4007814d25b256743a69690801f000c3f78df70062157c00780cb05b60074acf96b10a060294057836b05e2559c044808b03ed00ae3f78df7000600ac0168031a9da550c0a683532b3900b6ad680030abe003c3f78df71bd200b43a8874d17125a4407f8d4516a900b606595ad05b60074001855f0fde4b640a6959f0a060d4c05285590c1a1a847938ad28057000c2af800f0fde37dc58f8b430e9a0a2c491893900562b6435095b5183a25fc08792c9280a2cfccde93b3011e0784306871706161e42015c01d0006157c3f7805d037e2cf434c8d25183a66f4087860d31da27c2014c55f07820a144c883a4804311947a8400f800633a40f440098012003c0b58b0e801f003c04b87ef1baa000c2af87ef1a8a4bc4585899110762fb45898b0728ca1dd4306827b0c6201dc00b842a8013003c577809700061fbc58483fd28f20024587855f0782351417a8021161500260018009001e1fbca3c809707fa2c24577802b0052158c0008b0a8057087c36380030f821c6438d871f0faa656c4ca8991129e4b941f88ef9270900a60018b070bda1d4caa38b19161601d4043400f80121fbc04b800300522c540078407044e563c5838b0b01f2158c6a28b0f0056551c04f402b844e000c3a88b130d621742007c09700060d741a28b07029a501c3ba8b0f0abe0f046e392d9001e005a014c6c30012025c001802913224ea441d802b080e089cac78b0b298a348438e8b1333ca1ac41198b0e8057025c001834508ba0534347816b161e157c1e0891280531b0c04b87ef280a))) (q (ReplayFast.packedGroup 4 0x16f2005c00125d60024001800b00461d5c2938041034600345ad8b230ac21c8c876856b0bfa16ec0c6818f090600ec00f969529ae48f43cf80f2801b0004004800303161afc34985fd187215ac23284830912312c00f899514ee535a005c76900061d3400080090d7e1a4c2c5818b001615ac9f885bf05b2141c294844903da00342b08c372c3a45ec7eb89b91376261c4c28625129a24e47078338801b1e2c00482250005002e00480030f161c8c11240098002000c00e804d002a034406940078316000600080070012002c00684071632206c00d400b800e00340008009080e025c001874d160e2c2456a82d51fbe087413b897f029a4c3419784ab06a62bbc2a18373161a104c58740098012001c00080970006002c063860d017257945878b0d0b422c62005c097001207a4007850b0a0e001c0008003002e002c4c39411160e2c340088b130c3a150c0608aef11562c52008c4a3000600fc585856308d2311412f8b14801f001c00080030012005c0058985127207a4583876f2e2232b4589860d0c261ac43b096a503762c5417381e33235002e00195e5004900260038071103623dc003881b0efa09e400380090002206c04b800300e22c3c0078db506d2157c005823b0022025c76d819b089602c47f0884f1ef5004635b80b71ada) (q (ReplayFast.packedGroup 3 0x342002c001000e002425080048013000497582d300110016004800b0ae6664c4ca8001000e11fca6d80090d7e000c0c58005001a11c4011400d905630e2005c46b0011001e0038009000a2c2a003c0010012000c005882b044a0004005882b00461da4001874d25d6002435f86930b161f042b08c370e460fccb0e856b130e2614479894d1272107c00399390c4e189430e81cf0ec200344dd800f0b7a141c29285290f26004423686e500263984896894f00d2019c57b821b03fd004e001874d0002162c79f4011a2ce287c375400f8006000441580230e9a58744c388f308ca16ccc3783970975003628c87bf0042) (ReplayFast.packedGroup 1 0x40c5800500060db400040058002009c001c003000a00540004005800a0aca001c00516b20acc0008003009a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39574 : (runProg 6 (evenMask 217) (s39574,get4 s39574 0) p39574).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4191 := (m.poolC true [22, 25] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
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
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h64 h74 h78 h79 h91 h94 h96 h103 h106 h110
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39574 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3246,(R Z7062 u74 74),(R u1 Z4 1)⟩,⟨(R u4 Z990 4),(R Z4189 u26 26),Z7676,(R u4 Z990 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5196 u26 26),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2659,(R Z6146 u74 74),Z2659,Z2659⟩⟩,⟨⟨Z175,Z3469,(R (R (R Z7169 u64 64) u74 74) u110 110),Z175⟩,⟨Z1160,Z4600,(R Z7807 u64 64),Z1160⟩,⟨(R u103 Z2059 103),(R Z5354 u26 26),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2745 117),Z6394,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3716,Z7350,(R u65 Z424 65)⟩,⟨Z1353,(R (R Z4934 u15 15) u79 79),Z1353,Z1353⟩,⟨Z2239,(R Z5496 u91 91),Z2239,Z2239⟩,⟨Z2900,Z6656,Z2900,Z2900⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z3874,(R Z7488 u64 64),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R (R Z5040 u15 15) u79 79),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u103 Z2438 103),Z5834,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R u121 Z3028 121),(R Z6888 u74 74),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z3300 96),(R Z7093 u74 74),(R u65 Z27 65)⟩,⟨(R u53 Z1039 53),(R Z4259 u26 26),(R Z7704 u64 64),(R u53 Z1039 53)⟩,⟨Z1950,Z5234,Z1950,Z1950⟩,⟨Z2679,Z6206,Z2679,Z2679⟩⟩,⟨⟨Z225,Z3505,Z7200,Z225⟩,⟨Z1181,Z4658,(R Z7836 u64 64),Z1181⟩,⟨(R Z2105 u42 42),(R Z5393 u26 26),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u53 Z2762 53),Z6458,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z3746,Z7421,(R (R Z540 u79 79) u91 91)⟩,⟨Z1436,(R (R (R Z4954 u15 15) u79 79) u91 91),Z1436,Z1436⟩,⟨Z2276,Z5559,Z2276,Z2276⟩,⟨(R u57 Z2921 57),Z6704,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4052 u15 15) u79 79),Z7555,(R u65 Z851 65)⟩,⟨(R u106 Z1743 106),(R (R Z5056 u15 15) u79 79),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2475 u64 64),Z5866,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3088,Z6934,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3341,(R Z7115 u74 74),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1087,(R Z4307 u26 26),(R Z7731 u64 64),Z1087⟩,⟨(R u103 Z2007 103),Z5292,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2703,(R Z6278 u110 110),Z2703,Z2703⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3583,Z7242,(R (R Z306 u15 15) u39 39)⟩,⟨(R u96 Z1217 96),Z4704,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),(R Z5412 u26 26),(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨(R u53 Z2810 53),(R Z6532 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3787,(R Z7447 u94 94),(R u68 Z580 68)⟩,⟨(R Z1495 u94 94),(R (R Z4975 u15 15) u79 79),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2308,Z5683,Z2308,Z2308⟩,⟨(R u121 Z2941 121),(R Z6763 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z911,(R (R Z4096 u15 15) u79 79),(R Z7588 u94 94),Z911⟩,⟨Z1805,(R Z5086 u26 26),Z1805,Z1805⟩,⟨(R Z2504 u110 110),Z6002,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6988 u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3386,(R (R (R Z7136 u64 64) u74 74) u94 94),(R u4 Z158 4)⟩,⟨(R Z1126 u94 94),Z4400,(R (R Z7764 u94 94) u110 110),(R Z1126 u94 94)⟩,⟨(R u103 Z2028 103),(R (R Z5315 u26 26) u91 91),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2725 53),(R Z6333 u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3635,(R Z7277 u64 64),(R u68 Z365 68)⟩,⟨(R u121 Z1279 121),(R (R Z4914 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2217,(R Z5473 u91 91),Z2217,Z2217⟩,⟨Z2871,(R (R Z6568 u64 64) u94 94),Z2871,Z2871⟩⟩,⟨⟨(R u78 Z635 78),Z3830,Z7472,(R u78 Z635 78)⟩,⟨(R u96 Z1588 96),(R (R Z5024 u15 15) u79 79),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2356,Z5794,Z2356,Z2356⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6833,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z950,(R Z4128 u26 26),(R Z7639 u110 110),Z950⟩,⟨(R u68 Z1853 68),Z5165,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2585,Z6078,Z2585,Z2585⟩,⟨(R Z3182 u64 64),(R (R Z7033 u64 64) u110 110),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3258,(R Z7069 u74 74),(R u1 Z11 1)⟩,⟨(R u68 Z1006 68),(R Z4196 u91 91),(R (R Z7684 u64 64) u110 110),(R u68 Z1006 68)⟩,⟨(R u117 Z1917 117),(R Z5203 u26 26),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2663,(R Z6160 u74 74),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z187 1),Z3475,Z7176,(R u1 Z187 1)⟩,⟨Z1164,Z4624,Z7818,Z1164⟩,⟨(R u103 Z2065 103),(R Z5358 u26 26),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 Z2750 117),Z6406,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3726,Z7386,(R u65 Z431 65)⟩,⟨Z1367,(R (R (R Z4938 u15 15) u26 26) u79 79),Z1367,Z1367⟩,⟨Z2247,(R Z5501 u91 91),Z2247,Z2247⟩,⟨Z2904,Z6664,Z2904,Z2904⟩⟩,⟨⟨(R u78 Z799 78),Z3878,Z7509,(R u78 Z799 78)⟩,⟨(R u1 Z1668 1),(R (R Z5044 u15 15) u79 79),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2450 u79 79),Z5839,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R Z3050 u91 91),(R Z6895 u74 74),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z3308 96),(R Z7098 u74 74),(R u65 Z31 65)⟩,⟨(R u117 Z1056 117),(R Z4268 u26 26),Z7712,(R u117 Z1056 117)⟩,⟨Z1962,Z5255,Z1962,Z1962⟩,⟨Z2689,Z6222,Z2689,Z2689⟩⟩,⟨⟨(R Z253 u14 14),Z3539,Z7220,(R Z253 u14 14)⟩,⟨Z1186,Z4676,Z7840,Z1186⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5398 u26 26),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u117 Z2782 117),Z6484,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z546,Z3756,Z7425,Z546⟩,⟨Z1447,(R (R (R Z4960 u15 15) u79 79) u91 91),Z1447,Z1447⟩,⟨(R u106 Z2281 106),Z5571,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u57 Z2929 57),(R Z6713 u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z885 u26 26),(R (R (R Z4061 u15 15) u79 79) u91 91),(R Z7565 u64 64),(R Z885 u26 26)⟩,⟨(R u106 Z1752 106),Z5066,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2485,Z5954,Z2485,Z2485⟩,⟨Z3093,(R Z6945 u64 64),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3355,(R Z7119 u74 74),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1094,(R Z4324 u91 91),(R (R Z7740 u64 64) u94 94),Z1094⟩,⟨(R u103 Z2011 103),Z5299,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2707,Z6294,Z2707,Z2707⟩⟩,⟨⟨Z334,Z3591,(R Z7247 u64 64),Z334⟩,⟨(R u96 Z1223 96),Z4720,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2193,(R Z5416 u26 26),Z2193,Z2193⟩,⟨(R u117 Z2833 117),(R Z6541 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3794,(R (R Z7452 u64 64) u94 94),(R u68 Z592 68)⟩,⟨Z1499,(R (R Z4993 u15 15) u79 79),Z1499,Z1499⟩,⟨Z2319,Z5691,Z2319,Z2319⟩,⟨(R u121 Z2945 121),Z6800,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z916,(R (R Z4108 u15 15) u79 79),Z7603,Z916⟩,⟨(R u4 Z1822 4),Z5130,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6026 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7000 u64 64) u94 94),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3413,(R (R Z7144 u64 64) u74 74),(R u68 Z162 68)⟩,⟨Z1130,Z4482,(R Z7775 u64 64),Z1130⟩,⟨Z2044,(R (R Z5324 u26 26) u91 91),Z2044,Z2044⟩,⟨(R u53 Z2731 53),Z6340,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3642,(R Z7286 u64 64),(R u68 Z372 68)⟩,⟨Z1329,(R (R Z4918 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2222,(R Z5478 u91 91),Z2222,Z2222⟩,⟨(R Z2881 u64 64),Z6584,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u94 94),Z3839,Z7476,(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨(R u96 Z1638 96),(R (R Z5028 u15 15) u79 79),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2374 u14 14) u42 42),Z5809,(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨(R u57 Z3000 57),(R Z6839 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z968 u91 91),Z4153,(R Z7643 u94 94),(R Z968 u91 91)⟩,⟨(R u68 Z1860 68),Z5169,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2605,(R Z6098 u64 64),Z2605,Z2605⟩,⟨(R (R Z3207 u94 94) u110 110),(R Z7040 u74 74),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3263,(R Z7076 u74 74),(R u1 Z15 1)⟩,⟨(R u68 Z1013 68),Z4228,(R Z7688 u94 94),(R u68 Z1013 68)⟩,⟨Z1937,(R Z5207 u26 26),Z1937,Z1937⟩,⟨Z2668,(R (R Z6168 u64 64) u74 74),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z206 65),Z3489,Z7189,(R u65 Z206 65)⟩,⟨Z1172,Z4636,(R Z7826 u64 64),Z1172⟩,⟨Z2072,(R Z5362 u26 26),Z2072,Z2072⟩,⟨(R u53 Z2754 53),Z6426,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),Z3732,Z7399,(R (R (R Z465 u14 14) u26 26) u42 42)⟩,⟨(R (R Z1415 u26 26) u32 32),(R (R (R Z4945 u15 15) u26 26) u79 79),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2261,(R Z5507 u91 91),Z2261,Z2261⟩,⟨Z2908,Z6680,Z2908,Z2908⟩⟩,⟨⟨Z811,Z3882,Z7520,Z811⟩,⟨(R u65 Z1692 65),(R (R Z5048 u15 15) u79 79),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2458,Z5849,Z2458,Z2458⟩,⟨(R Z3074 u64 64),Z6902,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3317,(R Z7107 u74 74),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4290 u26 26),Z7720,(R u117 Z1064 117)⟩,⟨(R Z1971 u110 110),Z5280,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2694,(R Z6232 u64 64),Z2694,Z2694⟩⟩,⟨⟨(R u78 Z263 78),Z3546,(R Z7226 u64 64),(R u78 Z263 78)⟩,⟨(R Z1203 u32 32),Z4685,(R Z7844 u110 110),(R Z1203 u32 32)⟩,⟨(R u121 Z2126 121),(R Z5403 u26 26),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2786 117),(R Z6493 u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3762,Z7432,(R u4 Z555 4)⟩,⟨Z1470,(R (R (R Z4964 u15 15) u79 79) u91 91),Z1470,Z1470⟩,⟨Z2293,Z5583,Z2293,Z2293⟩,⟨(R u121 Z2933 121),(R Z6731 u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z894,(R (R Z4066 u15 15) u79 79),Z7575,Z894⟩,⟨(R Z1787 u39 39),(R Z5076 u26 26),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2490,Z5970,Z2490,Z2490⟩,⟨Z3097,(R Z6970 u64 64),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3373,(R Z7126 u74 74),(R u4 Z144 4)⟩,⟨Z1108,(R Z4359 u91 91),(R Z7754 u94 94),Z1108⟩,⟨(R u103 Z2018 103),Z5305,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2714,Z6303,Z2714,Z2714⟩⟩,⟨⟨(R u4 Z341 4),Z3599,(R (R Z7256 u64 64) u94 94),(R u4 Z341 4)⟩,⟨Z1231,Z4732,Z1231,Z1231⟩,⟨Z2202,(R Z5429 u91 91),Z2202,Z2202⟩,⟨(R u117 Z2843 117),(R Z6549 u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z619,Z3801,Z7458,Z619⟩,⟨(R (R (R Z1526 u14 14) u26 26) u32 32),(R (R Z4997 u15 15) u79 79),(R (R (R Z1526 u14 14) u26 26) u32 32),(R (R (R Z1526 u14 14) u26 26) u32 32)⟩,⟨Z2336,Z5696,Z2336,Z2336⟩,⟨(R u57 Z2951 57),Z6818,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z932,(R (R Z4116 u15 15) u79 79),(R Z7617 u64 64),Z932⟩,⟨(R u4 Z1831 4),Z5136,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6046,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3158,(R Z7015 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3420,(R Z7152 u74 74),(R u68 Z167 68)⟩,⟨Z1137,Z4500,(R Z7786 u64 64),Z1137⟩,⟨Z2050,(R Z5331 u26 26),Z2050,Z2050⟩,⟨(R u117 Z2737 117),(R Z6346 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3651,(R Z7291 u64 64),(R u68 Z379 68)⟩,⟨(R Z1338 u74 74),(R (R (R Z4922 u15 15) u79 79) u91 91),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2228,(R Z5484 u91 91),Z2228,Z2228⟩,⟨Z2891,(R Z6600 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R (R (R u78 (R Z703 u74 74) 78) u94 94) u110 110),Z3858,Z7480,(R (R (R u78 (R Z703 u74 74) 78) u94 94) u110 110)⟩,⟨(R u96 Z1642 96),(R (R Z5032 u15 15) u79 79),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2407,Z5819,Z2407,Z2407⟩,⟨(R u57 Z3010 57),(R (R Z6847 u64 64) u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z976 4),Z4164,Z7654,(R u4 Z976 4)⟩,⟨Z1871,Z5174,Z1871,Z1871⟩,⟨Z2611,(R Z6114 u74 74),Z2611,Z2611⟩,⟨(R Z3232 u64 64),(R Z7044 u74 74),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3296,(R Z7082 u74 74),(R u65 Z22 65)⟩,⟨Z1023,Z4248,Z7699,Z1023⟩,⟨Z1946,(R Z5220 u91 91),Z1946,Z1946⟩,⟨Z2674,(R Z6193 u94 94),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z213 65),Z3498,Z7194,(R u65 Z213 65)⟩,⟨Z1177,Z4644,(R Z7832 u64 64),Z1177⟩,⟨Z2083,(R Z5389 u26 26),Z2083,Z2083⟩,⟨(R u53 Z2758 53),(R Z6446 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3738,Z7411,(R Z514 u15 15)⟩,⟨(R u96 Z1431 96),(R (R (R Z4949 u15 15) u26 26) u79 79),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u106 Z2269 106),Z5531,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z2914 57),(R Z6692 u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z840 65),Z3886,(R Z7528 u94 94),(R u65 Z840 65)⟩,⟨(R Z1734 u42 42),(R (R Z5052 u15 15) u79 79),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2465,Z5859,Z2465,Z2465⟩,⟨Z3083,(R Z6913 u110 110),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3325,(R Z7111 u74 74),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1070,(R Z4296 u26 26),(R Z7727 u110 110),Z1070⟩,⟨(R Z1975 u110 110),Z5287,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2698,Z6266,Z2698,Z2698⟩⟩,⟨⟨Z277,Z3575,Z7235,Z277⟩,⟨(R u96 Z1210 96),Z4695,(R Z7849 u110 110),(R u96 Z1210 96)⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z5407 u26 26),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z2805,(R Z6518 u110 110),Z2805,Z2805⟩⟩,⟨⟨(R u4 Z563 4),Z3778,Z7438,(R u4 Z563 4)⟩,⟨Z1484,(R (R Z4971 u15 15) u79 79),Z1484,Z1484⟩,⟨Z2300,Z5674,Z2300,Z2300⟩,⟨(R u121 Z2937 121),(R Z6745 u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z901,(R (R Z4085 u15 15) u79 79),Z7582,Z901⟩,⟨(R Z1791 u39 39),(R Z5082 u26 26),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2500,Z5986,Z2500,Z2500⟩,⟨Z3101,Z6980,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3380,(R (R Z7131 u74 74) u94 94),(R u4 Z153 4)⟩,⟨Z1121,Z4392,(R (R Z7759 u94 94) u110 110),Z1121⟩,⟨(R u103 Z2024 103),Z5310,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2718,Z6322,Z2718,Z2718⟩⟩,⟨⟨(R u4 Z351 4),Z3613,(R Z7264 u64 64),(R u4 Z351 4)⟩,⟨(R u57 Z1254 57),(R (R Z4907 u15 15) u79 79),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2212,(R Z5450 u91 91),Z2212,Z2212⟩,⟨(R u117 Z2847 117),(R Z6561 u94 94),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z631 78),Z3826,Z7466,(R u78 Z631 78)⟩,⟨Z1568,(R (R Z5001 u15 15) u79 79),Z1568,Z1568⟩,⟨(R Z2346 u110 110),Z5705,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u121 Z2976 121),Z6827,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z941,Z4124,(R (R Z7629 u64 64) u110 110),Z941⟩,⟨(R u4 Z1837 4),Z5160,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2576,(R Z6061 u94 94),Z2576,Z2576⟩,⟨Z3178,(R Z7026 u64 64),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3427,(R Z7161 u74 74),(R u68 Z171 68)⟩,⟨Z1155,Z4508,(R Z7791 u110 110),Z1155⟩,⟨(R Z2054 u39 39),(R Z5336 u26 26),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u117 Z2741 117),(R Z6361 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3692,(R Z7319 u64 64),(R u1 Z392 1)⟩,⟨Z1344,(R (R Z4929 u15 15) u79 79),Z1344,Z1344⟩,⟨Z2235,(R Z5490 u91 91),Z2235,Z2235⟩,⟨Z2895,Z6642,Z2895,Z2895⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z3862,(R Z7484 u110 110),(R (R Z780 u14 14) u15 15)⟩,⟨(R u96 Z1652 96),(R (R Z5036 u15 15) u79 79),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2430,Z5826,Z2430,Z2430⟩,⟨(R u57 Z3014 57),(R Z6878 u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z984 4),Z4172,Z7667,(R u4 Z984 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5186,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2635,(R (R Z6129 u74 74) u94 94),Z2635,Z2635⟩,⟨Z3237,(R Z7050 u74 74),Z3237,Z3237⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3247,(R Z7065 u74 74),(R u1 Z5 1)⟩,⟨(R u68 Z999 68),(R Z4190 u26 26),(R Z7677 u64 64),(R u68 Z999 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5200 u26 26),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2660,(R Z6148 u74 74),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z176 1),Z3470,(R Z7170 u74 74),(R u1 Z176 1)⟩,⟨Z1161,Z4604,(R Z7812 u110 110),Z1161⟩,⟨(R u103 Z2061 103),(R Z5355 u26 26),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2747 117),(R Z6398 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3719,(R Z7352 u64 64),(R u65 Z427 65)⟩,⟨Z1358,(R (R Z4935 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2240,(R Z5497 u91 91),Z2240,Z2240⟩,⟨Z2901,(R Z6658 u110 110),Z2901,Z2901⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z3875,(R Z7500 u64 64),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 (R Z1658 u94 94) 96),(R (R Z5041 u15 15) u79 79),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2439,Z5835,Z2439,Z2439⟩,⟨(R u121 Z3036 121),(R Z6889 u74 74),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z3303 96),(R (R Z7094 u64 64) u74 74),(R u65 Z28 65)⟩,⟨(R u53 Z1041 53),(R Z4265 u26 26),Z7706,(R u53 Z1041 53)⟩,⟨Z1951,Z5250,Z1951,Z1951⟩,⟨Z2681,Z6210,Z2681,Z2681⟩⟩,⟨⟨Z228,Z3506,(R Z7201 u64 64),Z228⟩,⟨Z1182,Z4660,(R Z7837 u110 110),Z1182⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5395 u26 26),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u53 Z2763 53),Z6466,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z543 u91 91),Z3749,(R Z7422 u64 64),(R Z543 u91 91)⟩,⟨(R u96 Z1438 96),(R (R (R Z4957 u15 15) u79 79) u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2278,Z5562,Z2278,Z2278⟩,⟨(R u57 Z2922 57),(R Z6708 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4056 u15 15) u79 79),(R Z7556 u64 64),(R u65 Z854 65)⟩,⟨Z1744,(R Z5057 u26 26),Z1744,Z1744⟩,⟨(R Z2477 u64 64),Z5867,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3089,Z6940,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3351,(R Z7116 u74 74),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,(R Z4308 u26 26),(R Z7732 u64 64),Z1088⟩,⟨(R u103 Z2008 103),Z5294,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2704,Z6282,Z2704,Z2704⟩⟩,⟨⟨(R u103 Z317 103),Z3585,(R Z7244 u110 110),(R u103 Z317 103)⟩,⟨(R u96 Z1219 96),Z4708,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u110 110),(R Z5413 u26 26),(R (R u106 (R Z2188 u74 74) 106) u110 110),(R (R u106 (R Z2188 u74 74) 106) u110 110)⟩,⟨(R u53 Z2817 53),(R Z6534 u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3789,(R Z7448 u94 94),(R u68 Z581 68)⟩,⟨(R Z1496 u94 94),(R (R Z4976 u15 15) u79 79),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2313,Z5684,Z2313,Z2313⟩,⟨(R u121 Z2942 121),(R Z6778 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z913,(R (R Z4100 u15 15) u79 79),(R (R Z7596 u64 64) u94 94),Z913⟩,⟨(R u103 Z1808 103),(R Z5087 u26 26),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2505,(R Z6014 u110 110),Z2505,Z2505⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6989,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3388,(R Z7139 u74 74),(R u68 Z159 68)⟩,⟨(R Z1127 u94 94),Z4411,(R (R (R Z7765 u64 64) u94 94) u110 110),(R Z1127 u94 94)⟩,⟨(R u103 Z2029 103),(R (R Z5318 u26 26) u91 91),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2726 53),(R Z6334 u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3637,Z7281,(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),(R (R Z4915 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2219,(R Z5474 u91 91),Z2219,Z2219⟩,⟨Z2875,Z6574,Z2875,Z2875⟩⟩,⟨⟨Z645,Z3833,(R Z7473 u64 64),Z645⟩,⟨Z1594,(R (R Z5025 u15 15) u79 79),Z1594,Z1594⟩,⟨Z2362,Z5798,Z2362,Z2362⟩,⟨(R u121 Z2981 121),(R Z6835 u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z964 u91 91),Z4141,Z7640,(R Z964 u91 91)⟩,⟨(R u68 Z1854 68),Z5166,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2598,(R Z6086 u110 110),Z2598,Z2598⟩,⟨Z3183,(R Z7035 u64 64),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3259,(R Z7070 u74 74),(R u1 Z12 1)⟩,⟨(R u68 Z1008 68),Z4220,Z7685,(R u68 Z1008 68)⟩,⟨Z1924,(R Z5204 u26 26),Z1924,Z1924⟩,⟨Z2665,(R Z6162 u74 74),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z188 1),Z3479,Z7186,(R u1 Z188 1)⟩,⟨Z1165,Z4626,(R Z7819 u110 110),Z1165⟩,⟨(R u103 Z2066 103),(R Z5359 u26 26),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2751 117),(R Z6409 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z436 u74 74),Z3727,(R Z7387 u64 64),(R Z436 u74 74)⟩,⟨Z1394,(R (R (R Z4940 u15 15) u26 26) u79 79),Z1394,Z1394⟩,⟨Z2248,(R Z5502 u91 91),Z2248,Z2248⟩,⟨Z2905,Z6666,Z2905,Z2905⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z3879,Z7510,(R u96 (R u78 Z800 78) 96)⟩,⟨(R u1 Z1672 1),(R (R Z5045 u15 15) u79 79),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,Z5841,Z2454,Z2454⟩,⟨Z3052,(R Z6898 u74 74),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z3309 96),(R Z7101 u74 74),(R u65 Z32 65)⟩,⟨(R u117 Z1058 117),(R Z4284 u26 26),(R Z7717 u64 64),(R u117 Z1058 117)⟩,⟨Z1963,Z5256,Z1963,Z1963⟩,⟨Z2690,Z6224,Z2690,Z2690⟩⟩,⟨⟨(R Z254 u14 14),Z3540,Z7221,(R Z254 u14 14)⟩,⟨Z1189,Z4677,(R Z7841 u64 64),Z1189⟩,⟨(R u121 Z2121 121),(R Z5399 u26 26),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2783 117),Z6486,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3758,Z7428,(R u4 Z548 4)⟩,⟨Z1450,(R (R (R Z4961 u15 15) u79 79) u91 91),Z1450,Z1450⟩,⟨(R u106 Z2282 106),Z5573,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 Z2930 121),Z6719,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z887,(R (R (R Z4063 u15 15) u79 79) u91 91),(R Z7566 u64 64),Z887⟩,⟨(R u106 Z1755 106),Z5069,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2486,(R Z5958 u74 74),Z2486,Z2486⟩,⟨Z3094,Z6947,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3357,(R Z7122 u74 74),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1098,(R Z4340 u91 91),(R (R Z7744 u94 94) u110 110),Z1098⟩,⟨(R u103 Z2012 103),Z5301,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2709,Z6298,Z2709,Z2709⟩⟩,⟨⟨(R u4 Z335 4),Z3593,(R Z7248 u94 94),(R u4 Z335 4)⟩,⟨Z1224,Z4724,Z1224,Z1224⟩,⟨Z2194,(R Z5417 u26 26),Z2194,Z2194⟩,⟨(R u117 Z2834 117),(R Z6542 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z595 u74 74),Z3797,Z7455,(R Z595 u74 74)⟩,⟨Z1509,(R (R Z4994 u15 15) u79 79),Z1509,Z1509⟩,⟨Z2320,Z5693,Z2320,Z2320⟩,⟨Z2946,Z6803,Z2946,Z2946⟩⟩,⟨⟨Z917,(R (R Z4112 u15 15) u79 79),(R Z7604 u64 64),Z917⟩,⟨(R u4 Z1825 4),Z5131,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6030 u74 74),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7003,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3415,(R Z7146 u74 74),(R u68 Z163 68)⟩,⟨Z1132,Z4484,(R Z7781 u64 64),Z1132⟩,⟨Z2045,(R (R Z5325 u26 26) u91 91),Z2045,Z2045⟩,⟨(R u53 Z2732 53),Z6342,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3644,(R Z7287 u110 110),(R u68 Z373 68)⟩,⟨(R (R Z1335 u74 74) u94 94),(R (R Z4919 u15 15) u79 79),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨Z2223,(R Z5479 u91 91),Z2223,Z2223⟩,⟨(R Z2883 u64 64),(R Z6588 u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),Z3840,Z7477,(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨(R u96 Z1639 96),(R (R Z5029 u15 15) u79 79),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2401,Z5812,Z2401,Z2401⟩,⟨(R u57 Z3001 57),(R Z6842 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z969 u91 91),Z4156,(R (R Z7648 u94 94) u110 110),(R Z969 u91 91)⟩,⟨(R u68 Z1862 68),Z5170,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2607,(R Z6100 u64 64),Z2607,Z2607⟩,⟨(R (R Z3208 u94 94) u110 110),(R Z7041 u74 74),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3292,(R Z7079 u74 74),(R u1 Z18 1)⟩,⟨(R u68 Z1015 68),Z4232,(R (R Z7693 u94 94) u110 110),(R u68 Z1015 68)⟩,⟨Z1939,(R Z5213 u91 91),Z1939,Z1939⟩,⟨Z2671,Z6174,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z207 65),Z3491,Z7190,(R u65 Z207 65)⟩,⟨Z1173,Z4640,(R Z7827 u110 110),Z1173⟩,⟨Z2073,(R Z5382 u26 26),Z2073,Z2073⟩,⟨(R u53 Z2755 53),(R Z6434 u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),Z3733,Z7405,(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨(R Z1418 u26 26),(R (R (R Z4946 u15 15) u26 26) u79 79),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2264 u42 42),(R Z5508 u91 91),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z2909,(R Z6686 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u1 Z814 1),Z3883,(R Z7521 u64 64),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R (R Z5049 u15 15) u79 79),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2459,Z5854,Z2459,Z2459⟩,⟨(R Z3075 u64 64),Z6904,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3319,(R (R Z7108 u74 74) u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4291 u26 26),Z7721,(R u117 Z1065 117)⟩,⟨(R Z1972 u110 110),Z5283,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2695,Z6234,Z2695,Z2695⟩⟩,⟨⟨(R u78 Z268 78),Z3547,Z7227,(R u78 Z268 78)⟩,⟨(R Z1206 u32 32),Z4688,(R (R Z7845 u64 64) u110 110),(R Z1206 u32 32)⟩,⟨(R u121 Z2128 121),(R Z5404 u26 26),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2787 117),Z6506,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3763,(R Z7433 u64 64),(R u4 Z557 4)⟩,⟨Z1471,(R (R (R Z4965 u15 15) u79 79) u91 91),Z1471,Z1471⟩,⟨Z2295,Z5584,Z2295,Z2295⟩,⟨(R u121 Z2934 121),(R Z6736 u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z895,(R (R Z4067 u15 15) u79 79),Z7576,Z895⟩,⟨(R Z1788 u39 39),(R Z5079 u26 26),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2497,Z5974,Z2497,Z2497⟩,⟨Z3098,Z6974,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3375,(R (R Z7127 u64 64) u74 74),(R u4 Z145 4)⟩,⟨Z1114,(R Z4364 u91 91),(R (R Z7755 u94 94) u110 110),Z1114⟩,⟨(R u103 Z2020 103),Z5306,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2715,Z6306,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z345 4),Z3601,Z7259,(R u4 Z345 4)⟩,⟨Z1235,(R (R Z4904 u15 15) u79 79),Z1235,Z1235⟩,⟨Z2207,(R Z5447 u91 91),Z2207,Z2207⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6552 u94 94),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3803,Z7459,(R (R Z620 u14 14) u15 15)⟩,⟨Z1553,(R (R Z4998 u15 15) u79 79),Z1553,Z1553⟩,⟨(R Z2342 u110 110),Z5699,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u121 Z2973 121),Z6820,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z935,(R (R Z4117 u15 15) u79 79),Z7621,Z935⟩,⟨(R u4 Z1833 4),Z5157,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6050,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3175,(R Z7018 u110 110),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3422,(R Z7156 u74 74),(R u68 Z168 68)⟩,⟨Z1146,Z4504,(R Z7787 u110 110),Z1146⟩,⟨(R Z2051 u39 39),(R Z5332 u26 26),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u117 Z2738 117),(R Z6347 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z384,Z3675,(R Z7292 u64 64),Z384⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R Z4923 u15 15) u79 79),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2230,(R Z5485 u91 91),Z2230,Z2230⟩,⟨Z2892,(R Z6628 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R (R (R u78 (R Z704 u74 74) 78) u94 94) u110 110),Z3859,Z7481,(R (R (R u78 (R Z704 u74 74) 78) u94 94) u110 110)⟩,⟨(R u96 Z1649 96),(R (R Z5033 u15 15) u79 79),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2413,Z5821,Z2413,Z2413⟩,⟨(R u57 Z3011 57),(R Z6855 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z978 4),Z4165,(R Z7656 u110 110),(R u4 Z978 4)⟩,⟨(R u53 Z1879 53),Z5176,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2613,(R Z6118 u74 74),Z2613,Z2613⟩,⟨(R Z3233 u64 64),(R Z7047 u74 74),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u96 Z3297 96),(R Z7084 u74 74),(R u65 Z24 65)⟩,⟨(R u53 Z1027 53),Z4252,(R Z7701 u110 110),(R u53 Z1027 53)⟩,⟨Z1947,(R Z5221 u91 91),Z1947,Z1947⟩,⟨Z2675,(R Z6194 u94 94),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z214 65),Z3500,Z7196,(R u65 Z214 65)⟩,⟨Z1178,Z4650,(R Z7833 u110 110),Z1178⟩,⟨(R u57 Z2095 57),(R Z5390 u26 26),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2759 53),(R Z6448 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3739,Z7412,(R Z515 u15 15)⟩,⟨(R u96 Z1432 96),(R (R (R Z4950 u15 15) u26 26) u79 79),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u106 Z2270 106),Z5551,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z2916 57),(R Z6694 u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z3898 u15 15) u79 79),(R (R Z7530 u64 64) u94 94),(R u65 Z843 65)⟩,⟨(R Z1736 u42 42),(R (R Z5053 u15 15) u79 79),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2467,Z5860,Z2467,Z2467⟩,⟨Z3084,Z6915,Z3084,Z3084⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3331,(R Z7112 u74 74),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1076,(R Z4303 u26 26),(R Z7728 u110 110),Z1076⟩,⟨(R Z1976 u110 110),Z5288,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2699,Z6270,Z2699,Z2699⟩⟩,⟨⟨Z281,Z3577,(R Z7237 u64 64),Z281⟩,⟨Z1212,Z4696,(R (R Z7850 u64 64) u110 110),Z1212⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u110 110),(R Z5408 u26 26),(R (R u106 (R Z2184 u74 74) 106) u110 110),(R (R u106 (R Z2184 u74 74) 106) u110 110)⟩,⟨Z2806,Z6524,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z564 4),Z3780,Z7442,(R u4 Z564 4)⟩,⟨Z1485,(R (R Z4972 u15 15) u79 79),Z1485,Z1485⟩,⟨Z2302,Z5676,Z2302,Z2302⟩,⟨(R u121 Z2938 121),(R (R Z6747 u64 64) u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z903,(R (R Z4087 u15 15) u79 79),(R Z7584 u110 110),Z903⟩,⟨(R u103 Z1796 103),(R Z5083 u26 26),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2501 u110 110),(R Z5989 u94 94),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3102,(R Z6981 u64 64),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3382,(R (R (R Z7133 u74 74) u94 94) u110 110),(R u4 Z154 4)⟩,⟨(R Z1123 u94 94),Z4393,(R Z7760 u94 94),(R Z1123 u94 94)⟩,⟨(R u103 Z2025 103),Z5311,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2721 53),Z6326,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3620,(R Z7271 u64 64),(R u4 Z352 4)⟩,⟨(R u121 Z1268 121),(R (R Z4909 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2213,(R Z5451 u91 91),Z2213,Z2213⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z6562 u94 94),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u78 Z632 78),Z3827,(R Z7467 u64 64),(R u78 Z632 78)⟩,⟨Z1571,(R (R Z5021 u15 15) u79 79),Z1571,Z1571⟩,⟨Z2347,Z5707,Z2347,Z2347⟩,⟨(R u121 Z2977 121),(R Z6828 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z942,(R Z4125 u26 26),(R Z7631 u64 64),Z942⟩,⟨(R u4 Z1838 4),Z5161,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2581,(R Z6062 u94 94),Z2581,Z2581⟩,⟨(R Z3179 u64 64),Z7029,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3428,(R (R Z7162 u64 64) u74 74),(R u68 Z172 68)⟩,⟨Z1156,Z4592,(R (R Z7793 u64 64) u110 110),Z1156⟩,⟨(R Z2055 u39 39),(R Z5337 u26 26),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2742 117),Z6378,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3696,(R Z7331 u64 64),(R u1 Z398 1)⟩,⟨Z1346,(R (R Z4930 u15 15) u79 79),Z1346,Z1346⟩,⟨Z2236,(R Z5492 u91 91),Z2236,Z2236⟩,⟨Z2896,Z6646,Z2896,Z2896⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z3866,(R (R Z7485 u64 64) u110 110),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5037 u15 15) u79 79),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u103 Z2432 103),Z5829,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R u57 Z3015 57),(R (R Z6880 u64 64) u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z986 4),Z4175,(R Z7672 u64 64),(R u4 Z986 4)⟩,⟨(R u117 Z1903 117),Z5188,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2639,(R Z6134 u74 74),Z2639,Z2639⟩,⟨Z3243,(R Z7051 u74 74),Z3243,Z3243⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3256,(R (R Z7067 u64 64) u74 74),(R u1 Z8 1)⟩,⟨(R u68 Z1002 68),(R Z4191 u26 26),(R Z7681 u64 64),(R u68 Z1002 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5201 u26 26),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2661,(R (R Z6154 u74 74) u110 110),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z180 1),Z3471,(R (R Z7171 u64 64) u74 74),(R u1 Z180 1)⟩,⟨Z1162,Z4608,(R (R Z7814 u64 64) u110 110),Z1162⟩,⟨(R u103 Z2062 103),(R Z5356 u26 26),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2748 117),(R Z6400 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3722,(R (R Z7361 u64 64) u94 94),(R u65 Z428 65)⟩,⟨Z1363,(R (R Z4936 u15 15) u79 79),Z1363,Z1363⟩,⟨Z2241,(R Z5498 u91 91),Z2241,Z2241⟩,⟨Z2902,(R Z6660 u110 110),Z2902,Z2902⟩⟩,⟨⟨(R u78 Z797 78),Z3876,Z7501,(R u78 Z797 78)⟩,⟨Z1659,(R (R Z5042 u15 15) u79 79),Z1659,Z1659⟩,⟨(R u103 Z2441 103),Z5837,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R u121 Z3037 121),(R Z6890 u74 74),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 Z3305 96),(R Z7095 u74 74),(R u65 Z29 65)⟩,⟨(R u53 Z1043 53),(R Z4266 u26 26),(R Z7708 u110 110),(R u53 Z1043 53)⟩,⟨Z1954,Z5251,Z1954,Z1954⟩,⟨Z2683,Z6212,Z2683,Z2683⟩⟩,⟨⟨(R Z249 u14 14),Z3534,(R Z7214 u64 64),(R Z249 u14 14)⟩,⟨Z1183,Z4665,(R Z7838 u110 110),Z1183⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5396 u26 26),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u117 Z2780 117),Z6470,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z3750,Z7423,(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 Z1439 96),(R (R (R Z4958 u15 15) u79 79) u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u106 Z2279 106),Z5564,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 Z2926 57),(R Z6710 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z859,(R (R (R Z4058 u15 15) u26 26) u79 79),(R Z7560 u64 64),Z859⟩,⟨(R u106 Z1746 106),Z5064,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2478 u64 64),Z5868,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3090,Z6943,Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3352,(R (R Z7117 u64 64) u74 74),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1090,(R Z4310 u26 26),(R Z7735 u94 94),Z1090⟩,⟨(R u103 Z2009 103),Z5296,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2705,Z6286,Z2705,Z2705⟩⟩,⟨⟨(R u103 Z323 103),Z3586,Z7245,(R u103 Z323 103)⟩,⟨Z1221,Z4716,Z1221,Z1221⟩,⟨Z2189,(R Z5414 u26 26),Z2189,Z2189⟩,⟨(R u53 Z2819 53),(R Z6536 u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3792,(R (R Z7449 u94 94) u110 110),(R u68 Z589 68)⟩,⟨(R Z1497 u94 94),(R (R Z4977 u15 15) u79 79),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2316,Z5687,Z2316,Z2316⟩,⟨(R u121 Z2943 121),(R Z6792 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z914,(R (R Z4101 u15 15) u79 79),Z7599,Z914⟩,⟨Z1815,Z5111,Z1815,Z1815⟩,⟨(R Z2506 u110 110),Z6018,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6991 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3390,(R Z7142 u74 74),(R u68 Z160 68)⟩,⟨(R Z1128 u94 94),Z4416,(R (R Z7767 u64 64) u94 94),(R Z1128 u94 94)⟩,⟨Z2030,(R (R Z5319 u26 26) u91 91),Z2030,Z2030⟩,⟨(R u53 Z2728 53),(R Z6336 u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3639,(R Z7282 u64 64),(R u68 Z367 68)⟩,⟨(R Z1282 u91 91),(R (R Z4916 u15 15) u79 79),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2220,(R Z5476 u91 91),Z2220,Z2220⟩,⟨Z2878,Z6578,Z2878,Z2878⟩⟩,⟨⟨(R Z651 u79 79),Z3835,Z7474,(R Z651 u79 79)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z5026 u15 15) u79 79),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R (R Z2370 u14 14) u42 42),Z5803,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6836,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z966,Z4143,Z7641,Z966⟩,⟨(R u68 Z1857 68),Z5167,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2599,Z6090,Z2599,Z2599⟩,⟨(R Z3205 u110 110),(R Z7036 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3260,(R Z7071 u74 74),(R u1 Z13 1)⟩,⟨(R u68 Z1010 68),Z4222,(R Z7686 u64 64),(R u68 Z1010 68)⟩,⟨Z1925,(R Z5205 u26 26),Z1925,Z1925⟩,⟨Z2666,(R Z6164 u74 74),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z193 1),Z3481,(R Z7187 u64 64),(R u1 Z193 1)⟩,⟨Z1167,Z4628,Z7820,Z1167⟩,⟨Z2068,(R Z5360 u26 26),Z2068,Z2068⟩,⟨(R u117 Z2752 117),Z6414,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z3729,(R (R Z7394 u64 64) u110 110),(R (R Z461 u14 14) u26 26)⟩,⟨Z1403,(R (R (R Z4943 u15 15) u26 26) u79 79),Z1403,Z1403⟩,⟨Z2249,(R Z5505 u91 91),Z2249,Z2249⟩,⟨Z2906,(R Z6670 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u96 Z803 96),Z3880,(R Z7511 u64 64),(R u96 Z803 96)⟩,⟨(R u1 Z1677 1),(R (R Z5046 u15 15) u79 79),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2455,Z5843,Z2455,Z2455⟩,⟨Z3072,(R Z6899 u74 74),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u96 Z3310 96),(R Z7105 u74 74),(R u65 Z33 65)⟩,⟨(R u117 Z1059 117),(R Z4288 u26 26),Z7718,(R u117 Z1059 117)⟩,⟨Z1966,Z5257,Z1966,Z1966⟩,⟨Z2691,Z6226,Z2691,Z2691⟩⟩,⟨⟨(R u78 Z256 78),Z3543,(R Z7223 u110 110),(R u78 Z256 78)⟩,⟨Z1192,Z4679,(R Z7842 u64 64),Z1192⟩,⟨(R u121 Z2123 121),(R Z5401 u26 26),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2784 117),(R Z6490 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3759,(R Z7430 u110 110),(R u4 Z551 4)⟩,⟨Z1455,(R (R (R Z4962 u15 15) u79 79) u91 91),Z1455,Z1455⟩,⟨(R u106 Z2284 106),Z5575,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 Z2931 121),Z6720,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z888 u26 26),(R (R (R Z4064 u15 15) u79 79) u91 91),Z7567,(R Z888 u26 26)⟩,⟨Z1761,Z5071,Z1761,Z1761⟩,⟨Z2487,Z5962,Z2487,Z2487⟩,⟨Z3095,(R Z6958 u64 64),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3359,(R (R Z7124 u74 74) u110 110),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1103,(R Z4344 u91 91),(R (R Z7747 u64 64) u94 94),Z1103⟩,⟨(R u103 Z2013 103),Z5302,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2710,Z6301,Z2710,Z2710⟩⟩,⟨⟨(R u4 Z339 4),Z3594,(R (R Z7253 u94 94) u110 110),(R u4 Z339 4)⟩,⟨(R u96 Z1226 96),Z4727,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2196,(R Z5424 u91 91),Z2196,Z2196⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z6545 u94 94),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨Z599,Z3799,Z7456,Z599⟩,⟨(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R Z4995 u15 15) u79 79),(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R (R Z1521 u14 14) u26 26) u32 32)⟩,⟨Z2321,Z5694,Z2321,Z2321⟩,⟨(R u57 Z2947 57),(R Z6805 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z922,(R (R Z4113 u15 15) u79 79),(R Z7611 u64 64),Z922⟩,⟨(R u4 Z1827 4),Z5132,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6034,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7005 u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3417,(R Z7150 u74 74),(R u68 Z165 68)⟩,⟨Z1134,Z4488,(R Z7783 u110 110),Z1134⟩,⟨Z2046,(R (R Z5326 u26 26) u91 91),Z2046,Z2046⟩,⟨(R u53 Z2735 53),Z6344,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3647,(R (R Z7289 u64 64) u110 110),(R u68 Z377 68)⟩,⟨(R Z1336 u94 94),(R (R Z4920 u15 15) u79 79),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2224,(R Z5481 u91 91),Z2224,Z2224⟩,⟨(R Z2884 u64 64),Z6592,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R (R (R u78 (R Z701 u74 74) 78) u94 94) u110 110),Z3841,(R Z7478 u64 64),(R (R (R u78 (R Z701 u74 74) 78) u94 94) u110 110)⟩,⟨(R u96 Z1640 96),(R (R Z5030 u15 15) u79 79),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2402,Z5814,Z2402,Z2402⟩,⟨(R u57 Z3002 57),(R (R Z6844 u94 94) u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z970,Z4161,(R Z7649 u94 94),Z970⟩,⟨(R u68 Z1863 68),Z5172,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2608,(R Z6102 u74 74),Z2608,Z2608⟩,⟨(R (R Z3209 u94 94) u110 110),(R Z7042 u74 74),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u96 Z3294 96),(R Z7080 u74 74),(R u65 Z20 65)⟩,⟨(R u68 Z1016 68),Z4236,(R Z7694 u94 94),(R u68 Z1016 68)⟩,⟨Z1942,(R Z5215 u91 91),Z1942,Z1942⟩,⟨Z2672,Z6186,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z208 65),Z3493,Z7191,(R u65 Z208 65)⟩,⟨Z1174,Z4641,(R (R Z7829 u64 64) u110 110),Z1174⟩,⟨Z2076,(R Z5383 u26 26),Z2076,Z2076⟩,⟨(R u53 Z2756 53),Z6442,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z493,Z3735,Z7409,Z493⟩,⟨(R Z1419 u32 32),(R (R (R Z4947 u15 15) u26 26) u79 79),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2266 u42 42),Z5528,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z2910,(R Z6688 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u1 Z823 1),Z3884,(R Z7522 u94 94),(R u1 Z823 1)⟩,⟨Z1706,(R (R Z5050 u15 15) u79 79),Z1706,Z1706⟩,⟨Z2461,Z5855,Z2461,Z2461⟩,⟨Z3076,Z6905,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3321,(R Z7109 u74 74),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4292 u26 26),(R Z7722 u64 64),(R u117 Z1067 117)⟩,⟨Z1973,Z5285,Z1973,Z1973⟩,⟨Z2696,Z6246,Z2696,Z2696⟩⟩,⟨⟨(R u78 Z269 78),Z3548,Z7232,(R u78 Z269 78)⟩,⟨(R Z1207 u32 32),Z4690,(R Z7847 u64 64),(R Z1207 u32 32)⟩,⟨(R u106 Z2164 106),(R Z5405 u26 26),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u117 Z2788 117),Z6510,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3775,Z7435,(R u4 Z560 4)⟩,⟨Z1472,(R (R Z4967 u15 15) u79 79),Z1472,Z1472⟩,⟨Z2297,Z5585,Z2297,Z2297⟩,⟨(R u121 Z2935 121),(R Z6737 u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z897,(R (R Z4068 u15 15) u79 79),(R Z7577 u64 64),Z897⟩,⟨Z1789,(R Z5080 u26 26),Z1789,Z1789⟩,⟨Z2498,Z5978,Z2498,Z2498⟩,⟨Z3099,Z6976,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3376,(R (R Z7128 u74 74) u94 94),(R u4 Z147 4)⟩,⟨Z1115,(R Z4368 u91 91),(R Z7756 u94 94),Z1115⟩,⟨(R u103 Z2021 103),Z5308,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2716,(R Z6309 u94 94),Z2716,Z2716⟩⟩,⟨⟨(R u4 Z346 4),Z3603,(R Z7261 u110 110),(R u4 Z346 4)⟩,⟨(R u57 Z1248 57),(R (R (R Z4905 u15 15) u26 26) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2208,(R Z5448 u91 91),Z2208,Z2208⟩,⟨(R u117 Z2845 117),(R (R Z6553 u94 94) u110 110),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3806,(R Z7460 u64 64),(R (R Z622 u14 14) u15 15)⟩,⟨Z1564,(R (R Z4999 u15 15) u79 79),Z1564,Z1564⟩,⟨(R Z2344 u110 110),Z5703,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u121 Z2974 121),Z6823,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z938,(R (R Z4118 u15 15) u79 79),(R Z7622 u64 64),Z938⟩,⟨(R u4 Z1834 4),Z5158,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6054,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3176,(R Z7021 u64 64),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3424,(R (R Z7159 u74 74) u110 110),(R u68 Z169 68)⟩,⟨Z1151,Z4505,Z7788,Z1151⟩,⟨(R Z2052 u39 39),(R Z5333 u26 26),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2739 117),(R Z6348 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z387,Z3690,Z7295,Z387⟩,⟨(R (R Z1340 u74 74) u94 94),(R (R Z4925 u15 15) u79 79),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2233,(R Z5486 u91 91),Z2233,Z2233⟩,⟨Z2893,Z6630,Z2893,Z2893⟩⟩,⟨⟨Z758,Z3860,(R Z7482 u64 64),Z758⟩,⟨(R u96 Z1650 96),(R (R Z5034 u15 15) u79 79),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2425 u15 15) u39 39),Z5823,(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨(R u57 Z3012 57),(R Z6862 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z980 4),Z4167,(R Z7659 u64 64),(R u4 Z980 4)⟩,⟨(R u53 Z1881 53),Z5179,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2623,(R Z6122 u74 74),Z2623,Z2623⟩,⟨(R Z3234 u64 64),(R Z7048 u74 74),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3298,(R Z7087 u74 74),(R u65 Z25 65)⟩,⟨(R u53 Z1032 53),(R (R Z4254 u26 26) u91 91),Z7702,(R u53 Z1032 53)⟩,⟨Z1948,Z5228,Z1948,Z1948⟩,⟨Z2677,Z6198,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z218 65),Z3501,Z7197,(R u65 Z218 65)⟩,⟨Z1179,Z4652,Z7834,Z1179⟩,⟨(R u57 Z2100 57),(R Z5391 u26 26),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2760 53),Z6450,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z517,Z3741,Z7414,Z517⟩,⟨(R u96 Z1433 96),(R (R (R Z4951 u15 15) u26 26) u79 79),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u106 Z2271 106),Z5552,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 Z2917 57),(R (R Z6700 u64 64) u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z3914 u91 91),(R Z7538 u64 64),(R u65 Z845 65)⟩,⟨(R Z1737 u42 42),(R (R Z5054 u15 15) u79 79),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2469,Z5861,Z2469,Z2469⟩,⟨Z3086,(R Z6916 u64 64),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3337,(R Z7113 u74 74),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1081,(R Z4305 u26 26),(R (R Z7729 u64 64) u110 110),Z1081⟩,⟨(R u103 Z2004 103),Z5289,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2700,Z6272,Z2700,Z2700⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3581,(R Z7238 u94 94),(R (R Z303 u15 15) u39 39)⟩,⟨(R u96 Z1213 96),Z4699,(R (R Z7851 u64 64) u110 110),(R u96 Z1213 96)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u110 110),(R Z5409 u26 26),(R (R u106 (R Z2185 u74 74) 106) u110 110),(R (R u106 (R Z2185 u74 74) 106) u110 110)⟩,⟨(R u53 Z2807 53),Z6526,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3784,(R Z7443 u64 64),(R u4 Z566 4)⟩,⟨Z1487,(R (R Z4973 u15 15) u79 79),Z1487,Z1487⟩,⟨Z2304,Z5678,Z2304,Z2304⟩,⟨(R u121 Z2939 121),Z6751,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z905,(R (R Z4088 u15 15) u79 79),Z7586,Z905⟩,⟨(R u103 Z1802 103),(R Z5084 u26 26),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R Z2502 u110 110),(R Z5990 u94 94),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3103,Z6983,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3384,(R (R Z7134 u74 74) u94 94),(R u4 Z156 4)⟩,⟨(R Z1124 u94 94),Z4396,(R (R Z7762 u64 64) u94 94),(R Z1124 u94 94)⟩,⟨(R u103 Z2026 103),Z5312,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2722 53),Z6328,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3632,Z7272,(R u4 Z353 4)⟩,⟨(R u121 Z1270 121),(R (R Z4912 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2214,(R Z5452 u91 91),Z2214,Z2214⟩,⟨Z2859,(R (R Z6565 u64 64) u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z633 78),Z3828,Z7468,(R u78 Z633 78)⟩,⟨(R u96 Z1581 96),(R (R Z5022 u15 15) u79 79),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2350,Z5791,Z2350,Z2350⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6830,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z944,(R Z4126 u26 26),(R Z7632 u64 64),Z944⟩,⟨(R u68 Z1848 68),Z5162,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2582,Z6066,Z2582,Z2582⟩,⟨(R Z3180 u64 64),(R Z7030 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3430,(R (R Z7167 u74 74) u110 110),(R u68 Z173 68)⟩,⟨Z1157,Z4596,(R Z7795 u64 64),Z1157⟩,⟨Z2056,(R Z5338 u26 26),Z2056,Z2056⟩,⟨(R u117 Z2743 117),(R Z6386 u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3697,Z7337,(R u1 Z404 1)⟩,⟨Z1347,(R (R Z4932 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2237,(R Z5493 u91 91),Z2237,Z2237⟩,⟨Z2897,(R Z6650 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z3868,Z7486,(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u96 (R Z1654 u94 94) 96),(R (R Z5038 u15 15) u79 79),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2433,Z5830,Z2433,Z2433⟩,⟨(R u121 Z3026 121),(R Z6882 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z987 4),Z4181,(R Z7674 u110 110),(R u4 Z987 4)⟩,⟨(R u117 Z1905 117),(R (R Z5193 u26 26) u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2646,(R Z6136 u74 74),Z2646,Z2646⟩,⟨Z3244,(R (R Z7052 u64 64) u74 74),Z3244,Z3244⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3257,(R Z7068 u74 74),(R u1 Z9 1)⟩,⟨(R u68 Z1004 68),(R Z4192 u26 26),(R Z7682 u110 110),(R u68 Z1004 68)⟩,⟨(R u117 Z1914 117),(R Z5202 u26 26),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2662,(R Z6158 u74 74),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z186 1),Z3472,(R (R Z7172 u64 64) u74 74),(R u1 Z186 1)⟩,⟨Z1163,Z4616,(R Z7817 u64 64),Z1163⟩,⟨(R u103 Z2064 103),(R Z5357 u26 26),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2749 117),Z6402,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3725,(R Z7369 u64 64),(R u65 Z430 65)⟩,⟨Z1364,(R (R (R (R Z4937 u15 15) u26 26) u79 79) u91 91),Z1364,Z1364⟩,⟨Z2242,(R Z5500 u91 91),Z2242,Z2242⟩,⟨Z2903,Z6662,Z2903,Z2903⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z3877,Z7503,(R u96 (R u78 Z798 78) 96)⟩,⟨(R u1 Z1663 1),(R (R Z5043 u15 15) u79 79),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u103 Z2444 103),Z5838,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R u121 Z3039 121),(R Z6893 u74 74),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u96 Z3306 96),(R Z7096 u74 74),(R u65 Z30 65)⟩,⟨(R u117 Z1053 117),(R Z4267 u26 26),Z7709,(R u117 Z1053 117)⟩,⟨Z1957,Z5252,Z1957,Z1957⟩,⟨Z2684,(R Z6218 u110 110),Z2684,Z2684⟩⟩,⟨⟨(R Z250 u14 14),Z3538,(R Z7217 u94 94),(R Z250 u14 14)⟩,⟨Z1185,Z4668,(R (R Z7839 u64 64) u110 110),Z1185⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5397 u26 26),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u117 Z2781 117),Z6482,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z3754,(R Z7424 u94 94),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1444 u91 91),(R (R (R Z4959 u15 15) u79 79) u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u106 Z2280 106),Z5568,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u57 Z2928 57),(R Z6712 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z864,(R (R (R Z4060 u15 15) u26 26) u79 79),(R Z7562 u110 110),Z864⟩,⟨(R u106 Z1749 106),Z5065,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2479 u64 64),(R Z5914 u94 94),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3092,Z6944,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3353,(R (R Z7118 u74 74) u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1093,(R Z4312 u26 26),(R Z7738 u94 94),Z1093⟩,⟨(R u103 Z2010 103),Z5297,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2706,(R Z6292 u64 64),Z2706,Z2706⟩⟩,⟨⟨(R Z328 u79 79),Z3589,Z7246,(R Z328 u79 79)⟩,⟨(R u96 Z1222 96),Z4718,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2191,(R Z5415 u26 26),Z2191,Z2191⟩,⟨(R u53 Z2821 53),(R Z6537 u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3793,(R Z7450 u94 94),(R u68 Z590 68)⟩,⟨(R Z1498 u94 94),(R (R Z4978 u15 15) u79 79),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2318,Z5689,Z2318,Z2318⟩,⟨(R u121 Z2944 121),Z6797,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z915,(R (R Z4104 u15 15) u79 79),(R Z7601 u110 110),Z915⟩,⟨Z1818,Z5129,Z1818,Z1818⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6022,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6992 u94 94),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3412,(R Z7143 u74 74),(R u68 Z161 68)⟩,⟨Z1129,Z4480,(R (R Z7768 u64 64) u94 94),Z1129⟩,⟨Z2042,(R (R Z5320 u26 26) u91 91),Z2042,Z2042⟩,⟨(R u53 Z2729 53),Z6338,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3641,Z7285,(R u68 Z371 68)⟩,⟨Z1316,(R (R Z4917 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2221,(R Z5477 u91 91),Z2221,Z2221⟩,⟨(R Z2880 u64 64),Z6580,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z680 78),Z3837,(R Z7475 u110 110),(R u78 Z680 78)⟩,⟨(R u96 Z1637 96),(R (R Z5027 u15 15) u79 79),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2373 u14 14) u42 42),Z5807,(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩,⟨Z2999,(R Z6838 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z967 u91 91),Z4144,(R Z7642 u64 64),(R Z967 u91 91)⟩,⟨(R u68 Z1859 68),Z5168,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2602,Z6094,Z2602,Z2602⟩,⟨(R Z3206 u94 94),(R Z7038 u74 74),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3261,(R Z7074 u74 74),(R u1 Z14 1)⟩,⟨(R u68 Z1012 68),Z4224,(R Z7687 u64 64),(R u68 Z1012 68)⟩,⟨Z1935,(R Z5206 u26 26),Z1935,Z1935⟩,⟨Z2667,(R (R Z6166 u64 64) u74 74),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z202 65),Z3488,Z7188,(R u65 Z202 65)⟩,⟨Z1169,Z4632,(R Z7822 u64 64),Z1169⟩,⟨Z2070,(R Z5361 u26 26),Z2070,Z2070⟩,⟨Z2753,Z6422,Z2753,Z2753⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3730,(R Z7397 u64 64),(R (R Z462 u14 14) u42 42)⟩,⟨Z1404,(R (R (R Z4944 u15 15) u26 26) u79 79),Z1404,Z1404⟩,⟨Z2259,(R Z5506 u91 91),Z2259,Z2259⟩,⟨Z2907,(R Z6672 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u96 Z804 96),Z3881,(R Z7518 u110 110),(R u96 Z804 96)⟩,⟨(R u65 Z1689 65),(R (R Z5047 u15 15) u79 79),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2456,Z5845,Z2456,Z2456⟩,⟨(R Z3073 u64 64),(R (R Z6900 u64 64) u74 74),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3311,(R (R Z7106 u64 64) u74 74),(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),(R Z4289 u26 26),(R Z7719 u110 110),(R u117 Z1062 117)⟩,⟨Z1969,Z5277,Z1969,Z1969⟩,⟨Z2693,(R Z6230 u64 64),Z2693,Z2693⟩⟩,⟨⟨(R u78 Z262 78),Z3545,Z7225,(R u78 Z262 78)⟩,⟨Z1198,Z4680,(R Z7843 u110 110),Z1198⟩,⟨(R u121 Z2125 121),(R Z5402 u26 26),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2785 117),(R Z6492 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3761,Z7431,(R u4 Z554 4)⟩,⟨Z1469,(R (R (R Z4963 u15 15) u79 79) u91 91),Z1469,Z1469⟩,⟨Z2285,Z5576,Z2285,Z2285⟩,⟨(R u121 Z2932 121),(R Z6730 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z890 u26 26),(R (R Z4065 u15 15) u79 79),(R Z7574 u110 110),(R Z890 u26 26)⟩,⟨Z1765,(R (R Z5073 u26 26) u91 91),Z1765,Z1765⟩,⟨Z2489,Z5966,Z2489,Z2489⟩,⟨Z3096,(R Z6967 u110 110),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3372,(R Z7125 u74 74),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1105,(R Z4356 u91 91),(R (R Z7753 u64 64) u94 94),Z1105⟩,⟨(R u103 Z2014 103),Z5303,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2713,Z6302,Z2713,Z2713⟩⟩,⟨⟨(R u4 Z340 4),Z3596,(R Z7254 u94 94),(R u4 Z340 4)⟩,⟨(R u96 Z1228 96),Z4728,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2198,(R Z5427 u91 91),Z2198,Z2198⟩,⟨(R u117 Z2836 117),(R Z6548 u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z618,Z3800,(R Z7457 u110 110),Z618⟩,⟨(R (R (R Z1523 u14 14) u26 26) u32 32),(R (R Z4996 u15 15) u79 79),(R (R (R Z1523 u14 14) u26 26) u32 32),(R (R (R Z1523 u14 14) u26 26) u32 32)⟩,⟨Z2334,Z5695,Z2334,Z2334⟩,⟨(R u57 Z2948 57),(R Z6817 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z928,(R (R Z4115 u15 15) u79 79),Z7616,Z928⟩,⟨(R u4 Z1828 4),Z5134,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6042,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7008 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3418,(R (R Z7151 u64 64) u74 74),(R u68 Z166 68)⟩,⟨Z1135,Z4496,Z7785,Z1135⟩,⟨Z2047,(R Z5328 u26 26),Z2047,Z2047⟩,⟨(R u53 Z2736 53),(R Z6345 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3649,Z7290,(R u68 Z378 68)⟩,⟨(R (R Z1337 u74 74) u94 94),(R (R (R Z4921 u15 15) u26 26) u79 79),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2225,(R Z5482 u91 91),Z2225,Z2225⟩,⟨(R Z2885 u64 64),Z6594,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z3854,(R Z7479 u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u96 Z1641 96),(R (R Z5031 u15 15) u79 79),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2404,Z5817,Z2404,Z2404⟩,⟨(R u57 Z3003 57),(R Z6845 u94 94),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z973 4),Z4162,(R (R Z7651 u64 64) u94 94),(R u4 Z973 4)⟩,⟨(R u68 Z1864 68),Z5173,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2610,(R Z6110 u74 74),Z2610,Z2610⟩,⟨Z3211,(R (R Z7043 u74 74) u94 94),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3295,(R (R Z7081 u64 64) u74 74),(R u65 Z21 65)⟩,⟨Z1018,Z4240,(R (R Z7696 u64 64) u94 94),Z1018⟩,⟨Z1945,(R Z5219 u91 91),Z1945,Z1945⟩,⟨Z2673,Z6190,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z212 65),Z3495,Z7193,(R u65 Z212 65)⟩,⟨Z1176,Z4642,(R Z7831 u64 64),Z1176⟩,⟨Z2082,(R Z5388 u26 26),Z2082,Z2082⟩,⟨(R u53 Z2757 53),(R Z6445 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z503,Z3737,(R Z7410 u64 64),Z503⟩,⟨(R (R Z1420 u26 26) u32 32),(R (R (R Z4948 u15 15) u26 26) u79 79),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R Z2268 u42 42),Z5530,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z2911,(R Z6690 u110 110),Z2911,Z2911⟩⟩,⟨⟨Z833,Z3885,(R Z7525 u94 94),Z833⟩,⟨Z1712,(R (R Z5051 u15 15) u79 79),Z1712,Z1712⟩,⟨Z2463,Z5856,Z2463,Z2463⟩,⟨(R Z3077 u64 64),Z6911,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3323,(R Z7110 u74 74),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4294 u26 26),(R Z7726 u64 64),(R u117 Z1069 117)⟩,⟨(R Z1974 u110 110),Z5286,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2697,(R Z6253 u94 94),Z2697,Z2697⟩⟩,⟨⟨(R u78 Z274 78),Z3550,(R Z7234 u110 110),(R u78 Z274 78)⟩,⟨(R Z1208 u32 32),Z4692,(R Z7848 u64 64),(R Z1208 u32 32)⟩,⟨(R u106 Z2176 106),(R Z5406 u26 26),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u117 Z2789 117),Z6512,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3776,Z7436,(R u4 Z561 4)⟩,⟨Z1473,(R (R Z4970 u15 15) u79 79),Z1473,Z1473⟩,⟨Z2299,Z5586,Z2299,Z2299⟩,⟨(R u121 Z2936 121),(R Z6742 u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z899,(R (R Z4076 u15 15) u79 79),(R Z7578 u94 94),Z899⟩,⟨(R Z1790 u39 39),(R Z5081 u26 26),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2499,Z5982,Z2499,Z2499⟩,⟨Z3100,(R Z6978 u110 110),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3378,(R (R Z7129 u74 74) u94 94),(R u4 Z152 4)⟩,⟨Z1118,Z4376,(R (R Z7758 u64 64) u94 94),Z1118⟩,⟨(R u103 Z2023 103),Z5309,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2717,Z6314,Z2717,Z2717⟩⟩,⟨⟨(R u4 Z347 4),Z3604,Z7263,(R u4 Z347 4)⟩,⟨(R u57 Z1253 57),(R (R (R Z4906 u15 15) u79 79) u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2210,(R Z5449 u91 91),Z2210,Z2210⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z6557 u94 94),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3823,Z7462,(R (R Z623 u14 14) u15 15)⟩,⟨Z1566,(R (R Z5000 u15 15) u79 79),Z1566,Z1566⟩,⟨(R Z2345 u110 110),Z5704,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6826,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z940,(R (R Z4120 u15 15) u79 79),(R Z7626 u64 64),Z940⟩,⟨(R u4 Z1836 4),Z5159,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2560,Z6058,Z2560,Z2560⟩,⟨Z3177,Z7024,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3425,(R Z7160 u74 74),(R u68 Z170 68)⟩,⟨Z1153,Z4506,(R Z7790 u64 64),Z1153⟩,⟨(R Z2053 u39 39),(R Z5334 u26 26),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2740 117),Z6350,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3691,(R Z7306 u64 64),(R u1 Z389 1)⟩,⟨Z1343,(R (R Z4928 u15 15) u79 79),Z1343,Z1343⟩,⟨Z2234,(R Z5488 u91 91),Z2234,Z2234⟩,⟨Z2894,(R Z6638 u110 110),Z2894,Z2894⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z3861,(R Z7483 u110 110),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1651 96),(R (R Z5035 u15 15) u79 79),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u103 Z2429 103),Z5824,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R u57 Z3013 57),(R Z6873 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z982 4),Z4168,(R Z7666 u64 64),(R u4 Z982 4)⟩,⟨(R u53 Z1888 53),Z5181,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2634,(R Z6126 u74 74),Z2634,Z2634⟩,⟨(R Z3235 u64 64),(R (R Z7049 u74 74) u110 110),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u96 Z3299 96),(R Z7089 u74 74),(R u65 Z26 65)⟩,⟨(R u53 Z1038 53),(R Z4258 u26 26),Z7703,(R u53 Z1038 53)⟩,⟨Z1949,Z5233,Z1949,Z1949⟩,⟨Z2678,Z6200,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z219 65),Z3503,(R Z7198 u110 110),(R u65 Z219 65)⟩,⟨Z1180,Z4656,Z7835,Z1180⟩,⟨(R u57 Z2102 57),(R Z5392 u26 26),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2761 53),(R Z6453 u94 94),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z518 u15 15),Z3743,Z7417,(R Z518 u15 15)⟩,⟨Z1435,(R (R (R Z4952 u15 15) u79 79) u91 91),Z1435,Z1435⟩,⟨(R u106 Z2272 106),Z5557,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 Z2918 57),Z6702,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z849 65),Z3938,(R Z7551 u64 64),(R u65 Z849 65)⟩,⟨(R Z1738 u42 42),(R (R Z5055 u15 15) u79 79),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2472,Z5865,Z2472,Z2472⟩,⟨Z3087,(R Z6931 u64 64),Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z88,Z3339,(R (R Z7114 u74 74) u110 110),Z88⟩,⟨Z1084,(R Z4306 u26 26),Z7730,Z1084⟩,⟨(R u103 Z2005 103),Z5290,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2701,Z6276,Z2701,Z2701⟩⟩,⟨⟨(R Z304 u39 39),Z3582,Z7239,(R Z304 u39 39)⟩,⟨(R u96 Z1216 96),Z4700,(R Z7852 u64 64),(R u96 Z1216 96)⟩,⟨(R u106 (R Z2186 u74 74) 106),(R Z5411 u26 26),(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u53 Z2808 53),(R Z6530 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3786,(R Z7444 u94 94),(R u68 Z577 68)⟩,⟨Z1490,(R (R Z4974 u15 15) u79 79),Z1490,Z1490⟩,⟨Z2306,Z5681,Z2306,Z2306⟩,⟨(R u121 Z2940 121),Z6752,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z908,(R (R Z4092 u15 15) u79 79),(R Z7587 u64 64),Z908⟩,⟨(R u103 Z1803 103),(R Z5085 u26 26),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R Z2503 u110 110),Z5994,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3104,Z6986,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3385,(R (R Z7135 u74 74) u94 94),(R u4 Z157 4)⟩,⟨Z1125,Z4398,(R (R Z7763 u94 94) u110 110),Z1125⟩,⟨(R u103 Z2027 103),(R (R Z5313 u26 26) u91 91),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2724 53),Z6330,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3633,Z7276,(R u68 Z361 68)⟩,⟨(R u121 Z1271 121),(R (R Z4913 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2216,(R Z5453 u91 91),Z2216,Z2216⟩,⟨Z2865,(R (R Z6566 u64 64) u94 94),Z2865,Z2865⟩⟩,⟨⟨(R u78 Z634 78),Z3829,(R Z7470 u110 110),(R u78 Z634 78)⟩,⟨(R u96 Z1583 96),(R (R Z5023 u15 15) u79 79),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2351,Z5792,Z2351,Z2351⟩,⟨(R u121 Z2979 121),Z6831,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z947,(R Z4127 u26 26),Z7637,Z947⟩,⟨(R u68 Z1851 68),Z5163,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2584,Z6074,Z2584,Z2584⟩,⟨(R Z3181 u64 64),(R Z7031 u110 110),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3441,(R (R Z7168 u74 74) u110 110),(R u68 Z174 68)⟩,⟨Z1158,Z4597,(R Z7796 u64 64),Z1158⟩,⟨(R u103 Z2058 103),(R Z5339 u26 26),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2744 117),Z6390,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z405 1),Z3703,(R Z7342 u64 64),(R u1 Z405 1)⟩,⟨Z1349,(R (R Z4933 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2238,(R Z5494 u91 91),Z2238,Z2238⟩,⟨Z2898,(R Z6652 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z3873,(R Z7487 u64 64),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 (R Z1655 u94 94) 96),(R (R Z5039 u15 15) u79 79),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u103 Z2435 103),Z5833,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R u121 Z3027 121),(R Z6883 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z989 4),Z4183,Z7675,(R u4 Z989 4)⟩,⟨(R u117 Z1907 117),(R Z5194 u26 26),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2649,(R Z6142 u74 74),Z2649,Z2649⟩,⟨Z3245,(R Z7056 u74 74),Z3245,Z3245⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39574 ok39574)
