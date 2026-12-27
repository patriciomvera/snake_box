import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s34107 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14093884496544365527102) (lf 6125057704176870785044) (lf 90117)) (node (lf 8338730055520019054755) (lf 14630821978) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 34638576148527) (lf 9298185929530488422446) (lf 34638576148527) (lf 34638576148527)) (node (lf 827491) (lf 1022399588314824718) (lf 827491) (lf 827491))) (node (node (lf 1646761) (lf 3260711) (lf 7010591492808599076886) (lf 1646761)) (node (lf 3959775243) (lf 10603446300) (lf 3959775243) (lf 3959775243)) (node (lf 8486466157489704943750) (lf 1144034160575987766) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899561) (lf 1022421580829409328) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14027202705) (lf 3318163) (lf 8560181050895361425440) (lf 14027202705)) (node (lf 131404458746023) (lf 125351037141020) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644900102929432590) (lf 126458199326806) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114734831) (lf 6789077436038792790028) (lf 17114734831) (lf 17114734831))) (node (node (lf 14698143891) (lf 927828393717252126) (lf 7969885253729721565240) (lf 14698143891)) (node (lf 9002839869819446395028) (lf 8855401012569777553438) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 9371927887421373104206) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564533) (lf 6936651389728249266190) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1204359) (lf 3162371) (lf 792714904586289172) (lf 1204359)) (node (lf 125906229469349) (lf 16912539772) (lf 125906229469349) (lf 125906229469349)) (node (lf 1144019321196232862) (lf 136351522422836) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9003074085041039229124) (lf 828743703551475732) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 81000833945388945089052676) (lf 3473719) (lf 7674728322658879438870) (lf 81000833945388945089052676)) (node (lf 90673421238059478307651620) (lf 112155286749212) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027399365) (lf 126456320278586) (lf 14027399365) (lf 14027399365)) (node (lf 811051) (lf 1022424880169648188) (lf 811051) (lf 811051))) (node (node (lf 46732801187861) (lf 3408241) (lf 8560145024297365651492) (lf 46732801187861)) (node (lf 91882494582086001678942224) (lf 1080990361923141660) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 44535523156041) (lf 131956831289446) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192074449) (lf 7010510422517748121612) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2214830093) (lf 11677319173) (lf 8560226102284798001212) (lf 2214830093)) (node (lf 66524279136297) (lf 98967589650476) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108003719927611542) (lf 1080989262411497556) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986798679) (lf 738668410522861582) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1220741) (lf 3162383) (lf 7969849205141493235732) (lf 1220741)) (node (lf 127005338427555) (lf 1135020364855738446) (lf 127005338427555) (lf 127005338427555)) (node (lf 55531042086981) (lf 981886979388424246) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608413863) (lf 1044959918186889238) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81605370723237347941498886) (lf 3260741) (lf 7674593220167616217120) (lf 81605370723237347941498886)) (node (lf 130304812884133) (lf 13690830876) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698537163) (lf 9298122885732774887482) (lf 14698537163) (lf 14698537163)) (node (lf 7584194661) (lf 1022435876628267088) (lf 7584194661) (lf 7584194661))) (node (node (lf 84023517546408279848181766) (lf 3375485) (lf 936839988267057190) (lf 84023517546408279848181766)) (node (lf 1466419) (lf 918821190502891550) (lf 1466419) (lf 1466419)) (node (lf 16174948557) (lf 1080976068271833164) (lf 16174948557) (lf 16174948557)) (node (lf 958563) (lf 8560117989505461846028) (lf 958563) (lf 958563))) (node (node (lf 52231030431759) (lf 1105974) (lf 972885277960503364) (lf 52231030431759)) (node (lf 94905178124558541550665770) (lf 139649520484396) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1794139) (lf 9372062999808240975958) (lf 1794139) (lf 1794139)) (node (lf 13872496543862660726840) (lf 7010609502809062080526) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 598041) (lf 3490079) (lf 6936696430122569564182) (lf 598041)) (node (lf 7046897705) (lf 1144031962157006934) (lf 7046897705) (lf 7046897705)) (node (lf 98531217785703672605851654) (lf 113255335444534) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454227529) (lf 1044959918857977888) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5435957263) (lf 3391829) (lf 7010609512704666730528) (lf 5435957263)) (node (lf 34637770711055) (lf 1035940071326973980) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724033677) (lf 119860592590926) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484301) (lf 639588119208902668) (lf 16980484301) (lf 16980484301))) (node (node (lf 5972893717) (lf 98959536390151) (lf 936845485825196080) (lf 5972893717)) (node (lf 33538661720085) (lf 138549069316126) (lf 33538661720085) (lf 33538661720085)) (node (lf 981902380672499858) (lf 9298239989218691383372) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023603) (lf 8560262104693537964044) (lf 2023603) (lf 2023603))) (node (node (lf 10625473221738958618640) (lf 963872583764852794) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 33539064438813) (lf 126455514972206) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825364451415) (lf 1022399588180606988) (lf 69825364451415) (lf 69825364451415)) (node (lf 1007707) (lf 6789077440436839301140) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 155655) (lf 17114718399) (lf 7674584206371291693076) (lf 155655)) (node (lf 88253503491431971867082756) (lf 15436128358) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216705567) (lf 12080037940) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859779) (lf 1022424877082640398) (lf 1859779) (lf 1859779))) (node (node (lf 9597722763) (lf 3457325) (lf 828744801116946454) (lf 9597722763)) (node (lf 11745452195) (lf 981871586225405980) (lf 11745452195) (lf 11745452195)) (node (lf 5973286983) (lf 1117019159478976566) (lf 5973286983) (lf 5973286983)) (node (lf 9150666052579048063144) (lf 1022435874480783408) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 3422724115) (lf 3424613) (lf 1044923081460269088) (lf 3422724115)) (node (lf 8781505959783715651750) (lf 981902372551442460) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405666967751) (lf 139652339056726) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040911055) (lf 7305586270103599759372) (lf 16040911055) (lf 16040911055))) (node (node (lf 14698373267) (lf 1116979578067157022) (lf 972878680890736696) (lf 14698373267)) (node (lf 31339772796951) (lf 9298140884738121613342) (lf 31339772796951) (lf 31339772796951)) (node (lf 103367511432038389123694614) (lf 981902372551442516) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980549861) (lf 675618015739559950) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1335435) (lf 3178761) (lf 7674674278363839266836) (lf 1335435)) (node (lf 8412526037914533249156) (lf 927853682484691020) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5033730115) (lf 8855364995867386429492) (lf 5033730115) (lf 5033730115)) (node (lf 9003074083391570215076) (lf 1022435872601735188) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112711552868493) (lf 3277113) (lf 936831192174034966) (lf 112711552868493)) (node (lf 103915728511147) (lf 119852807667740) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638077641) (lf 139650460008506) (lf 15638077641) (lf 15638077641)) (node (lf 1941731) (lf 1022435875420307518) (lf 1941731) (lf 1941731))) (node (node (lf 83418980840616371656237060) (lf 3359091) (lf 792724800190939174) (lf 83418980840616371656237060)) (node (lf 97318524526737) (lf 1135039055815114780) (lf 97318524526737) (lf 97318524526737)) (node (lf 12396716465226540220488) (lf 136355548954736) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16175177961) (lf 6936768482219049484300) (lf 16175177961) (lf 16175177961))) (node (node (lf 4093878293) (lf 95666437783598) (lf 882809986878046270) (lf 4093878293)) (node (lf 11511308765289750265880) (lf 1144008871808253996) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 66526426865689) (lf 1117019159478976596) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712130791) (lf 6936768483318561112078) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 188423) (lf 3293455) (lf 7674728321559367811092) (lf 188423)) (node (lf 1035923583082487942) (lf 125353251864660) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 112713432342723) (lf 688182) (lf 112713432342723) (lf 112713432342723)) (node (lf 8781695141208057757862) (lf 1022418281220735008) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 113811198713999) (lf 3211591) (lf 6936768493214165762080) (lf 113811198713999)) (node (lf 8707709976289488486564) (lf 14630469660) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 113263388508236) (lf 1679437) (lf 1679437)) (node (lf 8389501029) (lf 124809066037336) (lf 8389501029) (lf 8389501029))) (node (node (lf 711652314142883974) (lf 3473789) (lf 828759094768107568) (lf 711652314142883974)) (node (lf 3959873587) (lf 102265185058846) (lf 3959873587) (lf 3959873587)) (node (lf 8855378520966094717072) (lf 8486466156383682871372) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 974931) (lf 846753702068322316) (lf 974931) (lf 974931))) (node (node (lf 10805829775) (lf 119855693643830) (lf 972886377472131142) (lf 10805829775)) (node (lf 11585104751532957909034) (lf 9298140892434703007788) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6107603021) (lf 9372063002007264231514) (lf 6107603021) (lf 6107603021)) (node (lf 16712130745) (lf 7674701296663068655630) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1253511) (lf 3244321) (lf 7969714098252183502870) (lf 1253511)) (node (lf 15637749927) (lf 1117018060839911524) (lf 15637749927) (lf 15637749927)) (node (lf 118210990497987) (lf 1144027563506122806) (lf 118210990497987) (lf 118210990497987)) (node (lf 66528037642281) (lf 1022424878559035428) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3288604689) (lf 3211609) (lf 7231979448788838760480) (lf 3288604689)) (node (lf 97318524510375) (lf 1144026463994478620) (lf 97318524510375) (lf 97318524510375)) (node (lf 936861435992506508) (lf 138552290541646) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1957999) (lf 6051198665889813790732) (lf 1957999) (lf 1957999))) (node (node (lf 10268893333) (lf 229381) (lf 7231970454783723536440) (lf 10268893333)) (node (lf 101716973740197) (lf 9298077834343338311710) (lf 101716973740197) (lf 101716973740197)) (node (lf 5704933445) (lf 1117005965339295822) (lf 5704933445) (lf 5704933445)) (node (lf 1859763) (lf 6493920524759159963662) (lf 1859763) (lf 1859763))) (node (node (lf 1297054836503805968) (lf 13691297868) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 68723570810925) (lf 139649654702126) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364451359) (lf 792710506875322380) (lf 69825364451359) (lf 69825364451359)) (node (lf 2056411) (lf 7969669061156398088212) (lf 2056411) (lf 2056411))))) (node (node (node (node (lf 548875) (lf 17114800369) (lf 6789149498030877360148) (lf 548875)) (node (lf 95119098552483) (lf 16107233392) (lf 95119098552483) (lf 95119098552483)) (node (lf 69823216607263) (lf 112162266251316) (lf 69823216607263) (lf 69823216607263)) (node (lf 107598678076773038304280644) (lf 78071970119694) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1171595) (lf 3211569) (lf 7969840199041750106134) (lf 1171595)) (node (lf 1417261) (lf 11543085084) (lf 1417261) (lf 1417261)) (node (lf 7047028805) (lf 1144050653250650166) (lf 7047028805) (lf 7047028805)) (node (lf 9150666052578913616040) (lf 882806688678707256) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 12013707411) (lf 3457383) (lf 7010555471708161441828) (lf 12013707411)) (node (lf 8781505959233624260750) (lf 1135024762163740700) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405532684431) (lf 136354072559706) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040714415) (lf 6789122472035066576908) (lf 16040714415) (lf 16040714415))) (node (node (lf 119859250970770) (lf 11543814188) (lf 7969849227131725791292) (lf 119859250970770)) (node (lf 30239992635415) (lf 9371972897029367824414) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441649815) (lf 1117010363385823316) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 6789122473134578204686) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597603) (lf 3293449) (lf 7010609506107596963860) (lf 1597603)) (node (lf 56628540203047) (lf 1026932874287022156) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624729795) (lf 8855464075059188760628) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 1022413882503069718) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 918828891447050372) (lf 3440955) (lf 6789140497428692369440) (lf 918828891447050372)) (node (lf 103915460059277) (lf 138546787041308) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107537483) (lf 8043708259921224646714) (lf 6107537483) (lf 6107537483)) (node (lf 1958091) (lf 1022431477776384068) (lf 1958091) (lf 1958091))) (node (node (lf 810731505810817156) (lf 3539315) (lf 7231952430489609371686) (lf 810731505810817156)) (node (lf 132503030833321) (lf 1144052852273938460) (lf 132503030833321) (lf 132503030833321)) (node (lf 12396716465226405969936) (lf 139654620758136) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175177905) (lf 792710506539778060) (lf 16175177905) (lf 16175177905))) (node (node (lf 34636831121431) (lf 1026919680013271092) (lf 972881979425620030) (lf 34636831121431)) (node (lf 101716906541208) (lf 11543412780) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564384969) (lf 1144050653250650196) (lf 14564384969) (lf 14564384969)) (node (lf 16577781975) (lf 792711606051405838) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1237127) (lf 3293461) (lf 891794096388620308) (lf 1237127)) (node (lf 3288670247) (lf 131950321729620) (lf 3288670247) (lf 3288670247)) (node (lf 8412634141899923931268) (lf 15435874358) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243941) (lf 855771898385514528) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7600770206283894702214) (lf 3162443) (lf 792721501656055840) (lf 7600770206283894702214)) (node (lf 8707709976289488437388) (lf 16643981340) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388872717) (lf 125358016593996) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389500973) (lf 5534662810227242549260) (lf 8389500973) (lf 8389500973))) (node (node (lf 963857191810515078) (lf 3408255) (lf 846773493277622320) (lf 963857191810515078)) (node (lf 12550824099) (lf 113260301500446) (lf 12550824099) (lf 12550824099)) (node (lf 5704933443) (lf 8486529206778466173004) (lf 5704933443) (lf 5704933443)) (node (lf 111830139851395718072385586) (lf 855760901323079692) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 105014166282383) (lf 136348368306230) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325107) (lf 1135002771930923054) (lf 12819325107) (lf 12819325107)) (node (lf 6107537437) (lf 9298276031209849946212) (lf 6107537437) (lf 6107537437)) (node (lf 16712114361) (lf 882783598598979598) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1253509) (lf 3195173) (lf 7010501420816051503126) (lf 1253509)) (node (lf 12416589993) (lf 1144039658738401380) (lf 12416589993) (lf 12416589993)) (node (lf 118211393151171) (lf 138546787287094) (lf 118211393151171) (lf 118211393151171)) (node (lf 132506789404901) (lf 1022420480646676518) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10805715087) (lf 3342681) (lf 855771896439357472) (lf 10805715087)) (node (lf 97318524477583) (lf 1026933971449659420) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695823) (lf 15301640276) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 7010429357724455305228) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805780629) (lf 117653515763717) (lf 7674701319752812838968) (lf 10805780629)) (node (lf 134702859493557) (lf 8043708244528061857822) (lf 134702859493557) (lf 134702859493557)) (node (lf 48933972254741) (lf 8412679181188222074958) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389599349) (lf 7231790287708884205582) (lf 8389599349) (lf 8389599349))) (node (node (lf 1335331) (lf 688133) (lf 1335331) (lf 1335331)) (node (lf 139100906021045) (lf 9298086850338686091310) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364353055) (lf 1022424876948422668) (lf 69825364353055) (lf 69825364353055)) (node (lf 14020088513050675347516) (lf 6789122476433113088020) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1138821) (lf 2072825) (lf 6789194534027151147028) (lf 1138821)) (node (lf 125905692565667) (lf 16644104312) (lf 125905692565667) (lf 125905692565667)) (node (lf 140200551768223) (lf 119858847760436) (lf 140200551768223) (lf 140200551768223)) (node (lf 134705812644037) (lf 1022407285298987028) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1663115) (lf 3375413) (lf 7674701301061115166742) (lf 1663115)) (node (lf 26941055082509) (lf 12080021532) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512069) (lf 12482936890) (lf 13490512069) (lf 13490512069)) (node (lf 909411) (lf 1022435875017654328) (lf 909411) (lf 909411))) (node (node (lf 14161207443) (lf 3441003) (lf 7231952429390097743908) (lf 14161207443)) (node (lf 62125695688721) (lf 1144034160575987740) (lf 62125695688721) (lf 62125695688721)) (node (lf 1071971074416656526) (lf 131956697071716) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 62129454063665) (lf 7674566187574735667212) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 18143888187405) (lf 1135001673158066220) (lf 882808887366418492) (lf 18143888187405)) (node (lf 93696104703966975552176150) (lf 9298275992726942973982) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 972895731106496662) (lf 1080983764853276756) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8121147447) (lf 7674566188674247294990) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 172037) (lf 3244301) (lf 846758100114833428) (lf 172037)) (node (lf 88859811120685952419553286) (lf 1135019265344110668) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 42336097181763) (lf 9150620987438333214772) (lf 42336097181763) (lf 42336097181763)) (node (lf 131407277777095) (lf 1022425977131155478) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 25840603750411) (lf 3350935) (lf 738678306127511584) (lf 25840603750411)) (node (lf 103915728511117) (lf 927843783054671900) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980291) (lf 1135009369000935482) (lf 13758980291) (lf 13758980291)) (node (lf 2056395) (lf 1022431477910601798) (lf 2056395) (lf 2056395))) (node (node (lf 47832447049751) (lf 3424633) (lf 7674701309857208188966) (lf 47832447049751)) (node (lf 8855234388183685070992) (lf 95668115193886) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027448521) (lf 963882476215369804) (lf 14027448521) (lf 14027448521)) (node (lf 132506789224625) (lf 7231952416195958210572) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 52231030448159) (lf 102263507337270) (lf 8560181070686570725444) (lf 52231030448159)) (node (lf 136351858360472) (lf 126455380754476) (lf 136351858360472) (lf 136351858360472)) (node (lf 136903762043033) (lf 9371927891819419615318) (lf 136903762043033) (lf 136903762043033)) (node (lf 13872496543863466164312) (lf 7305739393590442262542) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 598021) (lf 3227927) (lf 8560262109091584475156) (lf 598021)) (node (lf 3825541157) (lf 139647037456468) (lf 3825541157) (lf 3825541157)) (node (lf 1630279) (lf 17046683702) (lf 1630279) (lf 1630279)) (node (lf 62129454243913) (lf 1022431475360464928) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1187857) (lf 3211601) (lf 7305739403486046912544) (lf 1187857)) (node (lf 34637904994343) (lf 112155823800348) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724082885) (lf 138552156323916) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177901) (lf 6789041407241773760524) (lf 16175177901) (lf 16175177901))) (node (node (lf 3825410071) (lf 3539327) (lf 7674728336952530599984) (lf 3825410071)) (node (lf 31339638579237) (lf 125354929586206) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134467) (lf 8855473095452583051340) (lf 14430134467) (lf 14430134467)) (node (lf 2007251) (lf 8560172032700990390284) (lf 2007251) (lf 2007251))) (node (node (lf 105014031999119) (lf 12483354682) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548349) (lf 11677630510) (lf 1548349) (lf 1548349)) (node (lf 8389304349) (lf 124805576613924) (lf 8389304349) (lf 8389304349)) (node (lf 136904835801273) (lf 1044913185855619086) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1384593) (lf 3326245) (lf 6936768487716607623190) (lf 1384593)) (node (lf 3154485291) (lf 1135033558995271782) (lf 3154485291) (lf 3154485291)) (node (lf 7896134315035445444742) (lf 1117010363385823286) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789404873) (lf 1044959919260631078) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11879456909) (lf 3490139) (lf 882793494203629600) (lf 11879456909)) (node (lf 131403519221903) (lf 1135020364117164060) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232238784527) (lf 16912449620) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735119) (lf 7969660049559096819724) (lf 8523735119) (lf 8523735119))) (node (node (lf 14563942553) (lf 10603446277) (lf 7674728341350577111096) (lf 14563942553)) (node (lf 134702322458773) (lf 981871586225848350) (lf 134702322458773) (lf 134702322458773)) (node (lf 52232775721043) (lf 9298122896727891165262) (lf 52232775721043) (lf 52232775721043)) (node (lf 8389566565) (lf 5903633721598635327502) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013838499) (lf 14362001413) (lf 12013838499) (lf 12013838499)) (node (lf 138551150198964) (lf 8855401021365870575662) (lf 138551150198964) (lf 138551150198964)) (node (lf 1777825) (lf 124803965763596) (lf 1777825) (lf 1777825)) (node (lf 2089087) (lf 7674566191972782178324) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 155653) (lf 115457101795695841518534718) (lf 6493992585651732906004) (lf 155653)) (node (lf 1351717) (lf 14630469639) (lf 1351717) (lf 1351717)) (node (lf 34638576148511) (lf 9298194936729743179822) (lf 34638576148511) (lf 34638576148511)) (node (lf 843875) (lf 1022405085873045518) (lf 843875) (lf 843875))) (node (node (lf 7379454317793767374980) (lf 3309863) (lf 7305739397988488773654) (lf 7379454317793767374980)) (node (lf 11745468587) (lf 918821190502694940) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 1035953265466703926) (lf 1646665) (lf 1646665)) (node (lf 136905372803273) (lf 1022424879364341808) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7674638256168252850316) (lf 3514795) (lf 936836689732173856) (lf 7674638256168252850316)) (node (lf 131403384938639) (lf 131948912214044) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644899552838074382) (lf 131955757547606) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194319) (lf 6936651388628737638412) (lf 16175194319) (lf 16175194319))) (node (node (lf 12550660235) (lf 86870478979102) (lf 891813887597920312) (lf 12550660235)) (node (lf 9002857884217955877012) (lf 9298122870339612098590) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232641372183) (lf 9371981930616901648462) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852433461) (lf 7010438366023221690382) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1335431) (lf 3416479) (lf 6936804515414115024916) (lf 1335431)) (node (lf 125906229502117) (lf 17046741118) (lf 125906229502117) (lf 125906229502117)) (node (lf 139650795946142) (lf 138550545711156) (lf 139650795946142) (lf 139650795946142)) (node (lf 9003074085041039229092) (lf 1022420479438716948) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 81000834017446539126980612) (lf 3178809) (lf 882787996645490710) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651596) (lf 113254932594716) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564270277) (lf 131953878499386) (lf 14564270277) (lf 14564270277)) (node (lf 614443) (lf 103360737558588) (lf 614443) (lf 614443))) (node (node (lf 83417800140907063963435012) (lf 3441009) (lf 972867685774458916) (lf 83417800140907063963435012)) (node (lf 11216124826914795094032) (lf 1117019159478976540) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843434573) (lf 136354877866086) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194321) (lf 7969741114352389636108) (lf 16175194321) (lf 16175194321))) (node (node (lf 4093911069) (lf 11678031918) (lf 972880879913992252) (lf 4093911069)) (node (lf 66524279136281) (lf 11543167020) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777753) (lf 1117018059967332436) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 6936723447322287325198) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1351813) (lf 3211535) (lf 855765299369590804) (lf 1351813)) (node (lf 783718705347707014) (lf 1144027564110495822) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 97926090784102505085681668) (lf 1135009369000722486) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 1022407286104293408) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81605370723245044590043142) (lf 3293509) (lf 747685505382268960) (lf 81605370723245044590043142)) (node (lf 130303739076749) (lf 13825064988) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893197963) (lf 9298140900131284402234) (lf 13893197963) (lf 13893197963)) (node (lf 8389533805) (lf 124808529166416) (lf 8389533805) (lf 8389533805))) (node (node (lf 118207768879251) (lf 3391869) (lf 6936804530807277813808) (lf 118207768879251)) (node (lf 3691421747) (lf 86867056181278) (lf 3691421747) (lf 3691421747)) (node (lf 14027432081) (lf 1117004865827668044) (lf 14027432081) (lf 14027432081)) (node (lf 958547) (lf 7010609501709550452748) (lf 958547) (lf 958547))) (node (node (lf 10551960982613844549654) (lf 112159112134710) (lf 8560262135479863541828) (lf 10551960982613844549654)) (node (lf 11585104751533025091634) (lf 9298077842039919706156) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12765696389844703002698) (lf 9372081014206750490710) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 13872496542763149099064) (lf 846754801579950094) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 598057) (lf 3522847) (lf 7010483406417541988374) (lf 598057)) (node (lf 11342766245) (lf 1035953267547095140) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821732469624815622) (lf 963883575726948406) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738633) (lf 1022408385884373028) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 2214731789) (lf 3424597) (lf 7674692299359418548256) (lf 2214731789)) (node (lf 91277957943850287122169894) (lf 1080976068271767580) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323533) (lf 126457662455886) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484269) (lf 8559928838321111941132) (lf 16980484269) (lf 16980484269))) (node (node (lf 3825475609) (lf 98965106622492) (lf 8560226095687728234544) (lf 3825475609)) (node (lf 93091568025198314593337380) (lf 139648580960286) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973385299) (lf 9372081008709192351820) (lf 5973385299) (lf 5973385299)) (node (lf 2056419) (lf 5534689832924518449166) (lf 2056419) (lf 2056419))) (node (node (lf 1297054836638056472) (lf 1026922978548154426) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 68723570860077) (lf 131953073193006) (lf 68723570860077) (lf 68723570860077)) (node (lf 52232909938719) (lf 1022405085738827788) (lf 52232909938719) (lf 52232909938719)) (node (lf 1007675) (lf 6936651393026784149524) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 286727) (lf 1148555360443678910) (lf 738671709057744916) (lf 286727)) (node (lf 88255274378863047984037892) (lf 15436144742) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638307647519) (lf 981883680853508148) (lf 34638307647519) (lf 34638307647519)) (node (lf 1859747) (lf 1022425976594284558) (lf 1859747) (lf 1859747))) (node (node (lf 1155211) (lf 3359023) (lf 8560117995003019984918) (lf 1155211)) (node (lf 12550791339) (lf 1035914782559158300) (lf 12550791339) (lf 12550791339)) (node (lf 7047028807) (lf 1135033558256894006) (lf 7047028807) (lf 7047028807)) (node (lf 8855486620552901755048) (lf 124806381682736) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5570207763) (lf 3457381) (lf 6789149506826970382372) (lf 5570207763)) (node (lf 8781442908838841073806) (lf 1035945568885194780) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858267791) (lf 125358956118106) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911023) (lf 7969669056758351577100) (lf 16040911023) (lf 16040911023))) (node (node (lf 14698373259) (lf 1134993976576671774) (lf 1044936275599802424) (lf 14698373259)) (node (lf 34638441930791) (lf 9371927861033094037534) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441748167) (lf 1026938369496236116) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549813) (lf 8559964868217642598414) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1597579) (lf 3211529) (lf 7969822183543728963604) (lf 1597579)) (node (lf 8412526040113556504708) (lf 112159112200268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13356277955) (lf 9150512901047276126260) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 1044959918052671508) (lf 1892455) (lf 1892455))) (node (node (lf 774698310208405636) (lf 3309881) (lf 972859989193064470) (lf 774698310208405636)) (node (lf 97318390292621) (lf 126450682740764) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638143177) (lf 918836584202731578) (lf 15638143177) (lf 15638143177)) (node (lf 1941707) (lf 104460249186366) (lf 1941707) (lf 1941707))) (node (node (lf 99516071190675) (lf 3391859) (lf 8560081975002093977638) (lf 99516071190675)) (node (lf 132503030849709) (lf 1144046255204073500) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396576851988690042896) (lf 138554572243056) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 132507057856721) (lf 7010555458514021908492) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 4093878285) (lf 98964972421172) (lf 7674737351848366751806) (lf 4093878285)) (node (lf 11511308765289616048152) (lf 102266124582956) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12691760790363645214744) (lf 1117024657037197396) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16712130775) (lf 7010555459613533536270) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 319495) (lf 3178773) (lf 7969876226739257507860) (lf 319495)) (node (lf 1035923583015338118) (lf 125353386082388) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125907840311491) (lf 14362001462) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076843046387410583718) (lf 1022420480244023328) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 113810124955787) (lf 3227975) (lf 7010555469509138186272) (lf 113810124955787)) (node (lf 8707655931444491223180) (lf 15301640220) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388921869) (lf 13690896460) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693645) (lf 1044959922616074328) (lf 7315693645) (lf 7315693645))) (node (node (lf 7895918115861830975622) (lf 3539325) (lf 8560118009296671146032) (lf 7895918115861830975622)) (node (lf 12550840499) (lf 837756397747126302) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 9298122895628379537484) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 8560136003903971360780) (lf 974899) (lf 974899))) (node (node (lf 12819112095) (lf 125353251864630) (lf 8560262136579375169606) (lf 12819112095)) (node (lf 12819341499) (lf 98967723868206) (lf 12819341499) (lf 12819341499)) (node (lf 8389353557) (lf 9150621013826612281444) (lf 8389353557) (lf 8389353557)) (node (lf 136905775456473) (lf 855762000834707470) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1384583) (lf 3277089) (lf 720658410059857942) (lf 1384583)) (node (lf 11879653541) (lf 1117018060974129252) (lf 11879653541) (lf 11879653541)) (node (lf 118211393167559) (lf 117653516222518) (lf 118211393167559) (lf 118211393167559)) (node (lf 108807456308923179341512744) (lf 1022435873675477028) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5436088337) (lf 3227993) (lf 7305766425083811184672) (lf 5436088337)) (node (lf 105015240155307) (lf 113255335444508) (lf 105015240155307) (lf 105015240155307)) (node (lf 1062963875027697804) (lf 139651802185806) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7584211047) (lf 6493920523659648335884) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805780631) (lf 1089564) (lf 7674692312553558081592) (lf 10805780631)) (node (lf 103915996995749) (lf 9371864810638310735902) (lf 103915996995749) (lf 103915996995749)) (node (lf 46734814781461) (lf 1135020364117213262) (lf 46734814781461) (lf 46734814781461)) (node (lf 1728691) (lf 6789068429939049660430) (lf 1728691) (lf 1728691))) (node (node (lf 10805829785) (lf 13691314252) (lf 10805829785) (lf 10805829785)) (node (lf 68723570810909) (lf 8043699246124900122670) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825364418639) (lf 1022413881831981068) (lf 69825364418639) (lf 69825364418639)) (node (lf 2056379) (lf 675621314274443284) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 286739) (lf 2089209) (lf 7010510426915794632724) (lf 286739)) (node (lf 99517145063587) (lf 16643981317) (lf 99517145063587) (lf 99517145063587)) (node (lf 105015911243935) (lf 113261777895476) (lf 105015911243935) (lf 105015911243935)) (node (lf 107598678076773038304280612) (lf 124804099981326) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 11476787339) (lf 3244337) (lf 846759199626461206) (lf 11476787339)) (node (lf 26941055131685) (lf 11677319196) (lf 26941055131685) (lf 26941055131685)) (node (lf 5973352521) (lf 1144052852273938486) (lf 5973352521) (lf 5973352521)) (node (lf 909421) (lf 1022424879901212728) (lf 909421) (lf 909421))) (node (node (lf 14161191059) (lf 3342697) (lf 7231916400593078714404) (lf 14161191059)) (node (lf 1450033) (lf 1144031961552699420) (lf 1450033) (lf 1450033)) (node (lf 1071971074416656582) (lf 138553095848026) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9372026984762097385646) (lf 6936696424625011425292) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 119859250970762) (lf 1026915281966759980) (lf 855787289602146364) (lf 119859250970762)) (node (lf 34638307581975) (lf 9150620975343705309214) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415255) (lf 1135024762163740756) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523817079) (lf 6936696425724523053070) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 7158066364012550996100) (lf 3326217) (lf 7231970434992514236436) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 1035940073541779532) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14161600707) (lf 9150611980239078457396) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 1022420479572934678) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 918828891648401540) (lf 3473723) (lf 7010501426313609642016) (lf 918828891648401540)) (node (lf 103915728511141) (lf 139646432886812) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107553867) (lf 9371873833230728282170) (lf 6107553867) (lf 6107553867)) (node (lf 1958059) (lf 1022435875822960708) (lf 1958059) (lf 1958059))) (node (node (lf 98966046916740) (lf 3252619) (lf 7674674288259443916838) (lf 98966046916740)) (node (lf 132503030833297) (lf 94568603549726) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027448525) (lf 139654889193596) (lf 14027448525) (lf 14027448525)) (node (lf 132507057660081) (lf 8560081960708442816524) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 52229017165847) (lf 1080962875541815348) (lf 1044939574134685758) (lf 52229017165847)) (node (lf 136351858458792) (lf 117659287601196) (lf 136351858458792) (lf 136351858458792)) (node (lf 16711885015) (lf 1144052852273938516) (lf 16711885015) (lf 16711885015)) (node (lf 2039929) (lf 8560081961807954444302) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1368199) (lf 3326229) (lf 936830092662407188) (lf 1368199)) (node (lf 3825541159) (lf 131950455947348) (lf 3825541159) (lf 3825541159)) (node (lf 1026930679425286276) (lf 16107044918) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500755045) (lf 1130507970812559392) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7600842263877932630150) (lf 3457357) (lf 8560081971703559094304) (lf 7600842263877932630150)) (node (lf 1433647) (lf 16912449564) (lf 1433647) (lf 1433647)) (node (lf 5436448781) (lf 126457528238156) (lf 5436448781) (lf 5436448781)) (node (lf 7315497005) (lf 5903597691702104670220) (lf 7315497005) (lf 7315497005))) (node (node (lf 1253401) (lf 3441023) (lf 7969849220534656024624) (lf 1253401)) (node (lf 12550824083) (lf 10603888670) (lf 12550824083) (lf 12550824083)) (node (lf 5704933395) (lf 8855464088253328293964) (lf 5704933395) (lf 5704933395)) (node (lf 2023669) (lf 8560145011103226118156) (lf 2023669) (lf 2023669))) (node (node (lf 10671546511) (lf 138547391594550) (lf 10671546511) (lf 10671546511)) (node (lf 12819325099) (lf 102266258800686) (lf 12819325099) (lf 12819325099)) (node (lf 8389353501) (lf 9298240003512342544486) (lf 8389353501) (lf 8389353501)) (node (lf 16712016089) (lf 891790797853736974) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 1384581) (lf 3227941) (lf 6789149499130388987926) (lf 1384581)) (node (lf 15637815465) (lf 1080990363332509798) (lf 15637815465) (lf 15637815465)) (node (lf 127007486173379) (lf 139646433132598) (lf 127007486173379) (lf 127007486173379)) (node (lf 136904835916005) (lf 1022421580158320678) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11879456911) (lf 3391835) (lf 8560145022098342395936) (lf 11879456911)) (node (lf 131403519221927) (lf 1035941170838618140) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535523139655) (lf 15435874388) (lf 44535523139655) (lf 44535523139655)) (node (lf 8523735143) (lf 7231790286609372577804) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416393365) (lf 126450682527749) (lf 7969849224932702535736) (lf 12416393365)) (node (lf 101716973625493) (lf 9298086841542593069086) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704818709) (lf 8486466157483194499150) (lf 5704818709) (lf 5704818709)) (node (lf 8121131109) (lf 7674512145478718750734) (lf 8121131109) (lf 8121131109))) (node (node (lf 2617548835) (lf 1089620) (lf 2617548835) (lf 2617548835)) (node (lf 139100906021037) (lf 9371873826633658515502) (lf 139100906021037) (lf 139100906021037)) (node (lf 12913148743045081579550) (lf 1022425976460066828) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 16980549821) (lf 6936696429023057936404) (lf 16980549821) (lf 16980549821))))) (node (node (node (node (lf 1204357) (lf 2072817) (lf 6936768486617095995412) (lf 1204357)) (node (lf 125906229436579) (lf 16912449541) (lf 125906229436579) (lf 125906229436579)) (node (lf 105015844126878) (lf 125356405981236) (lf 105015844126878) (lf 105015844126878)) (node (lf 134705812644005) (lf 1022413882368851988) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1155085) (lf 3391797) (lf 7969849206241004863510) (lf 1155085)) (node (lf 33538393350157) (lf 1035926877187244060) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027399367) (lf 117660227125306) (lf 14027399367) (lf 14027399367)) (node (lf 909387) (lf 124806918553656) (lf 909387) (lf 909387))) (node (node (lf 1466515) (lf 3457387) (lf 828752497698340900) (lf 1466515)) (node (lf 62125695672361) (lf 1035953265466703900) (lf 62125695672361) (lf 62125695672361)) (node (lf 1071971074416623758) (lf 136354743648356) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 13577312605488510992464) (lf 720652912501719052) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 33537319477269) (lf 95661135872005) (lf 7969885255928744820796) (lf 33537319477269)) (node (lf 93696104730988573316399126) (lf 9372080983420424912926) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108004270019068054) (lf 1117012562409111636) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8523800679) (lf 7969714093854136991758) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 303109) (lf 3260685) (lf 8560136008302017871892) (lf 303109)) (node (lf 96218610196643) (lf 1144026464598868044) (lf 96218610196643) (lf 96218610196643)) (node (lf 55530236715075) (lf 9371981916323250487348) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407277777063) (lf 1022431474689376278) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 43433863667727) (lf 3547567) (lf 8560027928508030550048) (lf 43433863667727)) (node (lf 130304812916909) (lf 102260219002908) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698520779) (lf 1144016568389894202) (lf 14698520779) (lf 14698520779)) (node (lf 1663147) (lf 1022435875957178438) (lf 1663147) (lf 1663147))) (node (node (lf 84022336846697872777953286) (lf 3449251) (lf 855775194974240806) (lf 84022336846697872777953286)) (node (lf 1080961229026328720) (lf 7600842271570151194654) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16174948559) (lf 981896874993287244) (lf 16174948559) (lf 16174948559)) (node (lf 16174948529) (lf 7674674273965792755724) (lf 16174948529) (lf 16174948529))) (node (node (lf 34636696838159) (lf 442373) (lf 7969930296323065118788) (lf 34636696838159)) (node (lf 1116994424494424216) (lf 131952938975276) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 16711885001) (lf 8855473100950141190230) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466164280) (lf 7674674275065304383502) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 204817) (lf 3277079) (lf 1044916484390502420) (lf 204817)) (node (lf 7046766629) (lf 1026938371845161046) (lf 7046766629) (lf 7046766629)) (node (lf 56630151028807) (lf 927853678659469366) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454243881) (lf 1022435873407041568) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1140973581) (lf 3244369) (lf 7674674284960909033504) (lf 1140973581)) (node (lf 26941189316623) (lf 963882476215304220) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082829) (lf 139651667968076) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484325) (lf 7010402336126691033100) (lf 16980484325) (lf 16980484325))) (node (node (lf 5972893719) (lf 8925921287) (lf 882802290296651824) (lf 5972893719)) (node (lf 33538930286629) (lf 126454441230366) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134419) (lf 9150621000632472748108) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 936825694615896076) (lf 2007219) (lf 2007219))) (node (node (lf 855771900802154638) (lf 918836587491065914) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 33539064504365) (lf 117659421818926) (lf 33539064504365) (lf 33539064504365)) (node (lf 8389238813) (lf 124807724097604) (lf 8389238813) (lf 8389238813)) (node (lf 9187586568371679461560) (lf 5903633724897170210836) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1646737) (lf 3162407) (lf 7010555464011580047382) (lf 1646737)) (node (lf 3959791659) (lf 1135043454465704056) (lf 3959791659) (lf 3959791659)) (node (lf 8486430125394151096454) (lf 1135024762163740726) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 828759095103651888) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14026940557) (lf 3539291) (lf 8560172043696106668064) (lf 14026940557)) (node (lf 96218744414351) (lf 1144027563506122780) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232104501263) (lf 17046683732) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735087) (lf 666609716973174796) (lf 8523735087) (lf 8523735087))) (node (node (lf 14564139161) (lf 10603446279) (lf 7969876246530466807864) (lf 14564139161)) (node (lf 6936804533563976614036) (lf 1116979577060229150) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106587159) (lf 9371909873022863589454) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389566549) (lf 6124994650483552600078) (lf 8389566549) (lf 8389566549))) (node (node (lf 11476983971) (lf 14362386518) (lf 11476983971) (lf 11476983971)) (node (lf 138551150198956) (lf 9298122879135705120814) (lf 138551150198956) (lf 138551150198956)) (node (lf 1712289) (lf 1044959917515800588) (lf 1712289) (lf 1712289)) (node (lf 14093884496544902529118) (lf 7969714097152671875092) (lf 14093884496544902529118) (lf 14093884496544902529118)))))) (node (node (node (node (node (lf 286725) (lf 17114783983) (lf 6789140490831622602772) (lf 286725)) (node (lf 29140078338083) (lf 14630838362) (lf 29140078338083) (lf 29140078338083)) (node (lf 69823216705591) (lf 9372080992216517935150) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876195) (lf 1022413881966198798) (lf 1876195) (lf 1876195))) (node (node (lf 1138699) (lf 3326247) (lf 7674674279463350894614) (lf 1138699)) (node (lf 11611234467) (lf 927828389891653660) (lf 11611234467) (lf 11611234467)) (node (lf 4899528773) (lf 1080989262411497526) (lf 4899528773) (lf 4899528773)) (node (lf 136905372803241) (lf 1022425978875985968) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1204243) (lf 3375461) (lf 8560226086891635212320) (lf 1204243)) (node (lf 131404458745999) (lf 138546787287068) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858300615) (lf 136353804124246) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194287) (lf 7010438364923710062604) (lf 16175194287) (lf 16175194287))) (node (node (lf 14698143883) (lf 963857187447488517) (lf 936849883871707192) (lf 14698143883)) (node (lf 9002857885867424645268) (lf 9371909846634584522782) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151174) (lf 9372062995410194464846) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712114405) (lf 7305586271203111387150) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1597575) (lf 3514795) (lf 7010591491709087449108) (lf 1597575)) (node (lf 6641602578041397330052) (lf 17046683655) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1597507) (lf 139650057355316) (lf 1597507) (lf 1597507)) (node (lf 8707908163813707907236) (lf 1022424877485293588) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 81000834017453136398098436) (lf 3211577) (lf 891795195900248086) (lf 81000834017453136398098436)) (node (lf 90673421238057828838834188) (lf 5637586972) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638012101) (lf 136351925076026) (lf 15638012101) (lf 15638012101)) (node (lf 109412288176133264657432618) (lf 1044959920737026108) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 83418980732527781374738436) (lf 3457393) (lf 6789194543922755797030) (lf 83418980732527781374738436)) (node (lf 11216124826914660876304) (lf 1135033558256893980) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62127843434569) (lf 138553901154406) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194289) (lf 8560036924712169029644) (lf 16175194289) (lf 16175194289))) (node (node (lf 33537050976269) (lf 11677319175) (lf 1044938474623057980) (lf 33537050976269)) (node (lf 11511025036863824265240) (lf 927836086473244716) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 66526426882133) (lf 1135032458745249876) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986667575) (lf 7305658328797149446158) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1613957) (lf 3244303) (lf 8560145015501272629268) (lf 1613957)) (node (lf 8486285992611741450374) (lf 117656670355540) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681079912863791333380) (lf 13690830902) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394310) (lf 1022408385615937568) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 96217938927759) (lf 3342661) (lf 8560036935707285307424) (lf 96217938927759)) (node (lf 130304812884109) (lf 688156) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698504387) (lf 9371927876426256826426) (lf 14698504387) (lf 14698504387)) (node (lf 7584194637) (lf 1044959922079203408) (lf 7584194637) (lf 7584194637))) (node (node (lf 118208171548823) (lf 3416479) (lf 7010591507102250238000) (lf 118208171548823)) (node (lf 3959857203) (lf 1035914782559354910) (lf 3959857203) (lf 3959857203)) (node (lf 16174948553) (lf 1135019264605585484) (lf 16174948553) (lf 16174948553)) (node (lf 958515) (lf 7674692288364302270476) (lf 958515) (lf 958515))) (node (node (lf 10551960982613844549646) (lf 8926167094) (lf 1044942872669569092) (lf 10551960982613844549646)) (node (lf 11585104751533025091626) (lf 981879282807242796) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14698569931) (lf 9298194960918998990938) (lf 14698569931) (lf 14698569931)) (node (lf 16712130793) (lf 8560136005003482988558) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 79791760605869320014184452) (lf 3178785) (lf 7305631311597431685142) (lf 79791760605869320014184452)) (node (lf 11879653543) (lf 1035953267681312868) (lf 11879653543) (lf 11879653543)) (node (lf 98531217821735768226848774) (lf 981897974504865846) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500738601) (lf 1022418281489170468) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3288473613) (lf 3424599) (lf 846764697184600096) (lf 3288473613)) (node (lf 91277957943850287122137102) (lf 1117004865827602460) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130305886822541) (lf 131955220676686) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 5534689831825006821388) (lf 15906480301) (lf 15906480301))) (node (node (lf 5972959257) (lf 8925921308) (lf 972874282844225584) (lf 5972959257)) (node (lf 93091568025198314593337364) (lf 7600977379558972555294) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972369477) (lf 963883575726997582) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056403) (lf 5903624714399380570126) (lf 2056403) (lf 2056403))) (node (node (lf 1297054836638056464) (lf 1080966174076698682) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 68723570860061) (lf 136351119769646) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364451407) (lf 1022407284762116108) (lf 69825364451407) (lf 69825364451407)) (node (lf 2072827) (lf 7010438369321756573716) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 155659) (lf 17114833137) (lf 8560027921910960783380) (lf 155659)) (node (lf 88255274414891845003001860) (lf 16107217008) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216672815) (lf 102266661453876) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876069) (lf 1022431474152505358) (lf 1876069) (lf 1876069))) (node (node (lf 11476770955) (lf 3457327) (lf 7010609507207108591638) (lf 11476770955)) (node (lf 12550758563) (lf 1134993975837704220) (lf 12550758563) (lf 12550758563)) (node (lf 5436416069) (lf 1135039055815114806) (lf 5436416069) (lf 5436416069)) (node (lf 9150634525732254580904) (lf 1044959919931719728) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10134659219) (lf 3359079) (lf 6789194542823244169252) (lf 10134659219)) (node (lf 8781505959783715651726) (lf 1080981565829988380) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131405666967695) (lf 126458467762266) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718415) (lf 675616916227932172) (lf 17114718415) (lf 17114718415))) (node (node (lf 102265185779850) (lf 1144001175697211422) (lf 7231979464182001549372) (lf 102265185779850)) (node (lf 34638441930775) (lf 8486529181489698734110) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441748119) (lf 1035945568885194836) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443547829) (lf 6125039686479826386958) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1335443) (lf 3227913) (lf 828743701605318676) (lf 1335443)) (node (lf 8412526040113757855876) (lf 112159246417996) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13624713411) (lf 963869282075836468) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 1022405086409916438) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 918813498284261508) (lf 3359035) (lf 1044917583902130198) (lf 918813498284261508)) (node (lf 103915460059301) (lf 131948911968284) (lf 103915460059301) (lf 103915460059301)) (node (lf 1663051) (lf 9298077849736501100602) (lf 1663051) (lf 1663051)) (node (lf 1941675) (lf 1044959920871243838) (lf 1941675) (lf 1941675))) (node (node (lf 810731505810817156) (lf 3424627) (lf 6936804525309719674918) (lf 810731505810817156)) (node (lf 132503030849705) (lf 1135043453861691420) (lf 132503030849705) (lf 132503030849705)) (node (lf 12396716465226540220432) (lf 139654083887216) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507057856689) (lf 7674638245168773726220) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1302559) (lf 12080685108) (lf 891817186132803646) (lf 1302559)) (node (lf 136901614280873) (lf 112161729380396) (lf 136901614280873) (lf 136901614280873)) (node (lf 12691900403601495359512) (lf 1144046255204073556) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17114783975) (lf 7305703364793423233038) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 581639) (lf 3195157) (lf 882786897133862932) (lf 581639)) (node (lf 1384489) (lf 126452763508820) (lf 1384489) (lf 1384489)) (node (lf 125907840344261) (lf 14630469686) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870067985174806694) (lf 855771896774901792) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 113811198828687) (lf 3260743) (lf 7305703374689027883040) (lf 113811198828687)) (node (lf 8707709976289488486540) (lf 15435874332) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 42336231399437) (lf 117661435084876) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 127558583386206) (lf 7315693613) (lf 7315693613))) (node (node (lf 963853893275631750) (lf 3359103) (lf 7010609521500759752752) (lf 963853893275631750)) (node (lf 12148170915) (lf 9297996769550045495326) (lf 12148170915) (lf 12148170915)) (node (lf 5839167571) (lf 8412697194487219961932) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 7674701295563557027852) (lf 811059) (lf 811059))) (node (node (lf 88521357582479) (lf 126452763508790) (lf 972891875030270032) (lf 88521357582479)) (node (lf 12685107379) (lf 11677384750) (lf 12685107379) (lf 12685107379)) (node (lf 6107602973) (lf 9298194966416557129828) (lf 6107602973) (lf 6107602973)) (node (lf 16712114409) (lf 7305793436785970806798) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1646727) (lf 3326241) (lf 8560009908611962896406) (lf 1646727)) (node (lf 12416524453) (lf 1135032459483644004) (lf 12416524453) (lf 12416524453)) (node (lf 127007486189767) (lf 119852807913526) (lf 127007486189767) (lf 127007486189767)) (node (lf 108807751456828358694338600) (lf 1044959919126413348) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5436219409) (lf 3277145) (lf 7674701306558673305632) (lf 5436219409)) (node (lf 97318524510351) (lf 963883575726948380) (lf 97318524510351) (lf 97318524510351)) (node (lf 1062962225558880396) (lf 14362001492) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523751535) (lf 6789068428839538032652) (lf 8523751535) (lf 8523751535))) (node (node (lf 12416393367) (lf 1105948) (lf 846777891324133432) (lf 12416393367)) (node (lf 103916265447589) (lf 927828390294700062) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973385285) (lf 1144027563506171982) (lf 5973385285) (lf 5973385285)) (node (lf 9224480056518695862450) (lf 6936642382528994508814) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805829777) (lf 13825515598) (lf 10805829777) (lf 10805829777)) (node (lf 68723570745373) (lf 9298077843139431333934) (lf 68723570745373) (lf 68723570745373)) (node (lf 52232641437727) (lf 828739303894351884) (lf 52232641437727) (lf 52232641437727)) (node (lf 2072701) (lf 6051252713483388846100) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 548899) (lf 2089201) (lf 7305658332095684329492) (lf 548899)) (node (lf 125905424130211) (lf 16644087928) (lf 125905424130211) (lf 125905424130211)) (node (lf 140200551866543) (lf 12080283700) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076771388835266596) (lf 1044959917650018318) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 13624270987) (lf 3260721) (lf 8560136009401529499670) (lf 13624270987)) (node (lf 33538124898317) (lf 927837185984806940) (lf 33538124898317) (lf 33538124898317)) (node (lf 7047094345) (lf 112162668904506) (lf 7047094345) (lf 7047094345)) (node (lf 893027) (lf 1022425979412856888) (lf 893027) (lf 893027))) (node (node (lf 1237139) (lf 3359083) (lf 8560081973902582349860) (lf 1237139)) (node (lf 62125695688749) (lf 1035947767908483100) (lf 62125695688749) (lf 62125695688749)) (node (lf 936862535504150670) (lf 139652607492186) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1974385) (lf 7010483400919983849484) (lf 1974385) (lf 1974385))) (node (node (lf 119859250872458) (lf 1080958477495304236) (lf 8560145037491505184828) (lf 119859250872458)) (node (lf 93696104730989123407855654) (lf 9298194927933650157598) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 1026940568519524436) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147495) (lf 7010483402019495477262) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1089541) (lf 3178765) (lf 7674692292762348781588) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 1117004866834595916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161633475) (lf 9371972909123995729972) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798886) (lf 1130507970141470742) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1171471) (lf 3506491) (lf 7305649331493499338784) (lf 1171471)) (node (lf 97318390243469) (lf 12482723868) (lf 97318390243469) (lf 97318390243469)) (node (lf 99739700883462732043010058) (lf 981886979388637242) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859787) (lf 124807723860036) (lf 1859787) (lf 1859787))) (node (node (lf 98966248267908) (lf 3375481) (lf 8560118003799113007142) (lf 98966248267908)) (node (lf 797232803100295312) (lf 9297933719155262193694) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 132505178595533) (lf 927853679062138956) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175145169) (lf 6936804511016068513804) (lf 16175145169) (lf 16175145169))) (node (node (lf 34636831121423) (lf 1135006071070359604) (lf 7674737355146901635140) (lf 34636831121423)) (node (lf 136351858458776) (lf 119858310889516) (lf 136351858458776) (lf 136351858458776)) (node (lf 14564384921) (lf 9150566962934502342742) (lf 14564384921) (lf 14564384921)) (node (lf 66528305946681) (lf 6936804512115580141582) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 1630343) (lf 3162391) (lf 8560226080294565445652) (lf 1630343)) (node (lf 7046766631) (lf 136348502523988) (lf 7046766631) (lf 7046766631)) (node (lf 1026932878448541828) (lf 16643981366) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273498697) (lf 1022424878290599968) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7600842271574581174406) (lf 3457359) (lf 6936804522011184791584) (lf 7600842271574581174406)) (node (lf 26941189349415) (lf 17046683676) (lf 26941189349415) (lf 26941189349415)) (node (lf 5167947789) (lf 131955086458956) (lf 5167947789) (lf 5167947789)) (node (lf 16175177957) (lf 6124958620587021942796) (lf 16175177957) (lf 16175177957))) (node (node (lf 1677910037) (lf 3473791) (lf 855780692532379696) (lf 1677910037)) (node (lf 837768498751226002) (lf 117658348077086) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6107619411) (lf 9150611993433217990732) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 7969876222341210996748) (lf 2056437) (lf 2056437))) (node (node (lf 12819095703) (lf 139646903238710) (lf 12819095703) (lf 12819095703)) (node (lf 12550824107) (lf 112161863598126) (lf 12550824107) (lf 12550824107)) (node (lf 8389304397) (lf 9298276032309361573990) (lf 8389304397) (lf 8389304397)) (node (lf 16712016057) (lf 936826794127523854) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1646725) (lf 3260709) (lf 7305658333195195957270) (lf 1646725)) (node (lf 15637881001) (lf 1080990363466727526) (lf 15637881001) (lf 15637881001)) (node (lf 127008023044291) (lf 1035945568885194806) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608659625) (lf 1022424878693253158) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14026940559) (lf 3440987) (lf 7305793446681575456800) (lf 14026940559)) (node (lf 105015240155279) (lf 1080977167783411740) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232238784583) (lf 16107044948) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449927759) (lf 7305577262904345001996) (lf 7449927759) (lf 7449927759))) (node (node (lf 14563877013) (lf 138547391594524) (lf 855785090578890808) (lf 14563877013)) (node (lf 134702591025301) (lf 9371873817837565493278) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974708232082422267924) (lf 8855401038958056620110) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121131093) (lf 7969660050658608447502) (lf 8121131093) (lf 8121131093))) (node (node (lf 11208532131) (lf 688135) (lf 11208532131) (lf 11208532131)) (node (lf 139100905971885) (lf 1080959575597416494) (lf 139100905971885) (lf 139100905971885)) (node (lf 1777873) (lf 1022431474018287628) (lf 1777873) (lf 1777873)) (node (lf 16980484285) (lf 7010483405318030360596) (lf 16980484285) (lf 16980484285))))) (node (node (node (node (lf 1335429) (lf 2040049) (lf 7674638249566820237332) (lf 1335429)) (node (lf 99517413531813) (lf 16912523388) (lf 99517413531813) (lf 99517413531813)) (node (lf 139650796044462) (lf 126455917625396) (lf 139650796044462) (lf 139650796044462)) (node (lf 128108474179749) (lf 828743701940862996) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 42334217805837) (lf 3424565) (lf 855766398881218582) (lf 42334217805837)) (node (lf 33538124849165) (lf 1080962874132037660) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564270279) (lf 119859250413626) (lf 14564270279) (lf 14564270279)) (node (lf 909355) (lf 1044959920468590648) (lf 909355) (lf 909355))) (node (node (lf 1728659) (lf 3285391) (lf 8560118002699601379364) (lf 1728659)) (node (lf 62125695672337) (lf 1080989262411497500) (lf 62125695672337) (lf 62125695672337)) (node (lf 1071970524325265550) (lf 138553766936676) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13577312605488510992432) (lf 8560009903114404757516) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214830101) (lf 95666437537838) (lf 891816086621175868) (lf 2214830101)) (node (lf 1515577) (lf 95669054717996) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 1135026961187029076) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800663) (lf 720654012013346830) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 565253) (lf 3293453) (lf 7231979442191768993812) (lf 565253)) (node (lf 127004935774371) (lf 113258758045774) (lf 127004935774371) (lf 127004935774371)) (node (lf 55530505183301) (lf 9150666023434607001652) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805324288199) (lf 1022435872735952918) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 81604190059559036492267526) (lf 3195205) (lf 6789149504627947126816) (lf 81604190059559036492267526)) (node (lf 130304007577741) (lf 1080966172666970140) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980235) (lf 8855401027962940342330) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023323630321834) (lf 124807858077766) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 84023517438318590189256710) (lf 3187075) (lf 882796792738512934) (lf 84023517438318590189256710)) (node (lf 1080961229026295952) (lf 98966650126366) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14027448465) (lf 1026932871938080844) (lf 14027448465) (lf 14027448465)) (node (lf 8892402629997261095088) (lf 7969822179145682452492) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 52228882882575) (lf 1089590) (lf 936856480941473860) (lf 52228882882575)) (node (lf 1531963) (lf 136350985551916) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 9298194958719975735382) (lf 16711884953) (lf 16711884953)) (node (lf 13872496543863466033208) (lf 828740403070435342) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 335889) (lf 3293463) (lf 6493974572352735019030) (lf 335889)) (node (lf 3825606697) (lf 1080981567373705302) (lf 3825606697) (lf 3825606697)) (node (lf 56630687948871) (lf 1080976068271767606) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755017) (lf 124805307940896) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 2214731791) (lf 3260753) (lf 828750298675085344) (lf 2214731791)) (node (lf 61026184060967) (lf 981896874993221660) (lf 61026184060967) (lf 61026184060967)) (node (lf 112713566560397) (lf 13825114190) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 7674485122781442850828) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214797333) (lf 95666437472284) (lf 8560172052492199690288) (lf 2214797333)) (node (lf 33538930286613) (lf 131951999451166) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698569923) (lf 9298194953222417596492) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 8560226075896518934540) (lf 2023651) (lf 2023651))) (node (node (lf 1318945) (lf 927843786745823290) (lf 1318945) (lf 1318945)) (node (lf 33539064504349) (lf 119858445107246) (lf 33539064504349) (lf 33539064504349)) (node (lf 1567302153985949724) (lf 1022395190134030348) (lf 1567302153985949724) (lf 1567302153985949724)) (node (lf 1024123) (lf 6051207677487115059220) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1384601) (lf 3211559) (lf 792716004097916950) (lf 1384601)) (node (lf 3959808043) (lf 1144050653720461432) (lf 3959808043) (lf 3959808043)) (node (lf 8486466154191170060422) (lf 1080983764853276726) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915945) (lf 1022418282294476848) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11879587985) (lf 3195229) (lf 7674737335355692335136) (lf 11879587985)) (node (lf 105015105904783) (lf 117653516222492) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364644900102929465414) (lf 119861129461846) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449731119) (lf 8559955859918876213260) (lf 7449731119) (lf 7449731119))) (node (node (lf 7969822190145161576596) (lf 10604306462) (lf 882806688343162936) (lf 7969822190145161576596)) (node (lf 9002857885867424759972) (lf 1134993975838146590) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232775721031) (lf 9150566958536455831630) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389566517) (lf 6493929531958414721038) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013854883) (lf 14362001415) (lf 12013854883) (lf 12013854883)) (node (lf 138551150149804) (lf 8855419035764380090414) (lf 138551150149804) (lf 138551150149804)) (node (lf 14497218720) (lf 1022398488803180558) (lf 14497218720) (lf 14497218720)) (node (lf 14093884496544902529086) (lf 720657310548230164) (lf 14093884496544902529086) (lf 14093884496544902529086)))))) (node (node (node (node (node (lf 548869) (lf 17114783935) (lf 7231862348601457147924) (lf 548869)) (node (lf 55528894341157) (lf 15301910628) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216705583) (lf 837768490630168628) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892579) (lf 1022420479036063758) (lf 1892579) (lf 1892579))) (node (node (lf 1006739467) (lf 3375405) (lf 7969822184643240591382) (lf 1006739467)) (node (lf 12550774955) (lf 86867055984668) (lf 12550774955) (lf 12550774955)) (node (lf 5436416071) (lf 1080990361923141686) (lf 5436416071) (lf 5436416071)) (node (lf 9150666052579048063176) (lf 1022431476434206768) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1543675923) (lf 3391845) (lf 972865486751203360) (lf 1543675923)) (node (lf 7010555477762724118670) (lf 139646433132572) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858300559) (lf 138552827412566) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114718439) (lf 7231799293808627335180) (lf 17114718439) (lf 17114718439))) (node (node (lf 14698373279) (lf 963857190736281630) (lf 8560226100085774745656) (lf 14698373279)) (node (lf 31339772796967) (lf 8855419026968287068190) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151126) (lf 9372081009808703979598) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114357) (lf 7969669057857863204878) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1204363) (lf 3383707) (lf 7231952420594004721684) (lf 1204363)) (node (lf 8412490009117514285188) (lf 17046757502) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4765294659) (lf 918833285667848244) (lf 4765294659) (lf 4765294659)) (node (lf 9003056068993060733092) (lf 1022431474555158548) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 112711552835723) (lf 3227961) (lf 8560181045397803286550) (lf 112711552835723)) (node (lf 97318390292645) (lf 117653515976732) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564335817) (lf 138550948364346) (lf 14564335817) (lf 14564335817)) (node (lf 1958125) (lf 1022424880303865918) (lf 1958125) (lf 1958125))) (node (node (lf 83418980840614172431630340) (lf 3482023) (lf 6936768496512700645414) (lf 83418980840614172431630340)) (node (lf 97318524526761) (lf 1117024657037197340) (lf 97318524526761) (lf 97318524526761)) (node (lf 62127843434513) (lf 139653412798566) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507191877809) (lf 6789194529629104635916) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1946329101) (lf 11678048302) (lf 7969876249829001691198) (lf 1946329101)) (node (lf 94300641405253634983526424) (lf 1135001672419295276) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66526426865737) (lf 1080990361923141716) (lf 66526426865737) (lf 66526426865737)) (node (lf 17114800375) (lf 747675609777618958) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 122887) (lf 3260687) (lf 7305793440084505690132) (lf 122887)) (node (lf 1035920284480454790) (lf 117656804573268) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926681115941660810297348) (lf 13825065014) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266394278) (lf 1022413883174158368) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 113810124972175) (lf 3162439) (lf 6789194540624220913696) (lf 113810124972175)) (node (lf 6936768500368374268044) (lf 14362001436) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698504331) (lf 9150611983537613340730) (lf 14698504331) (lf 14698504331)) (node (lf 7584194605) (lf 118753900347480) (lf 7584194605) (lf 7584194605))) (node (node (lf 118208171532435) (lf 3441021) (lf 7231952435987167510576) (lf 118208171532435)) (node (lf 3557187619) (lf 1134993975837900830) (lf 3557187619) (lf 3557187619)) (node (lf 16174948497) (lf 8043744298613848326220) (lf 16174948497) (lf 16174948497)) (node (lf 974947) (lf 7969840193544191967244) (lf 974947) (lf 974947))) (node (node (lf 10805829783) (lf 9060384822) (lf 8560226107782356140102) (lf 10805829783)) (node (lf 11585104750433446281258) (lf 9298122878036193493036) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 137453652033738) (lf 9298239996915272777818) (lf 137453652033738) (lf 137453652033738)) (node (lf 16712130777) (lf 7305766415188206534670) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 1187975) (lf 3211553) (lf 7674566193072293806102) (lf 1187975)) (node (lf 12416524455) (lf 1080989263955099748) (lf 12416524455) (lf 12416524455)) (node (lf 98531217821735768159698950) (lf 1080977167783411766) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642313) (lf 1022420480512458788) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5435957261) (lf 3178841) (lf 8560136014899087638560) (lf 5435957261)) (node (lf 91277957943849737030778894) (lf 1135019264605519900) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1062963875027697860) (lf 136353267253326) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9298240007367613317292) (lf 5903624713299868942348) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5973155865) (lf 102263507337244) (lf 7010609525898806263864) (lf 5973155865)) (node (lf 93091568025196665124454420) (lf 918821191039942686) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48933972369429) (lf 981897974504915022) (lf 48933972369429) (lf 48933972369429)) (node (lf 1859795) (lf 6124985643284297842702) (lf 1859795) (lf 1859795))) (node (node (lf 1297054836638023696) (lf 1135009369605242938) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 33538661785629) (lf 138550143057966) (lf 33538661785629) (lf 33538661785629)) (node (lf 52232909873183) (lf 1022408384273760268) (lf 52232909873183) (lf 52232909873183)) (node (lf 2089211) (lf 7674521155976508391444) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 286731) (lf 2089213) (lf 6494001592850987663380) (lf 286731)) (node (lf 88255274414894044227608580) (lf 16107044871) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 69823216672799) (lf 837768492375031860) (lf 69823216672799) (lf 69823216672799)) (node (lf 57731139018789) (lf 1022435872199081998) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13624254603) (lf 3178801) (lf 7305757412386998288406) (lf 13624254603)) (node (lf 12550758539) (lf 1144001175226662940) (lf 12550758539) (lf 12550758539)) (node (lf 5973286981) (lf 1144046255204073526) (lf 5973286981) (lf 5973286981)) (node (lf 9150666052579047833768) (lf 1022420481854636088) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1220755) (lf 3424615) (lf 6936768495413189017636) (lf 1220755)) (node (lf 8781505959783715618958) (lf 1117010363385823260) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 113813078204559) (lf 131956025983066) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718383) (lf 6493974566855176880140) (lf 17114718383) (lf 17114718383))) (node (node (lf 119857371824266) (lf 1144001175831429150) (lf 7674701321951836094524) (lf 119857371824266)) (node (lf 31339772698647) (lf 9150611968144450551838) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415303) (lf 1080981565829988436) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135043461982748852) (lf 6493974567954688507918) (lf 1135043461982748852) (lf 1135043461982748852)))) (node (node (node (lf 1597587) (lf 3260681) (lf 8560117993903508357140) (lf 1597587)) (node (lf 1368103) (lf 963882479503720524) (lf 1368103) (lf 1368103)) (node (lf 14161584323) (lf 1135006070466052148) (lf 14161584323) (lf 14161584323)) (node (lf 65427989127207) (lf 1022408384944848918) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 7527046280383705464964) (lf 3391803) (lf 6493992592248802672672) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 136347495350300) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302231115) (lf 927843783457488954) (lf 5302231115) (lf 5302231115)) (node (lf 1958115) (lf 1022425980218163268) (lf 1958115) (lf 1958115))) (node (node (lf 83572884127876) (lf 3473779) (lf 7010591501604692099110) (lf 83572884127876)) (node (lf 132503030849681) (lf 1144050653250650140) (lf 132503030849681) (lf 132503030849681)) (node (lf 12396716465226540187664) (lf 138555109113976) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175177937) (lf 7969786150348663422988) (lf 16175177937) (lf 16175177937))) (node (node (lf 18144022421519) (lf 98964972666932) (lf 936853182406590526) (lf 18144022421519)) (node (lf 136901614280857) (lf 113261241024556) (lf 136901614280857) (lf 136901614280857)) (node (lf 12691900403601361141784) (lf 1135043453861691476) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 17114783959) (lf 7674638246268285353998) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1171591) (lf 3277077) (lf 8560172037099036901396) (lf 1171591)) (node (lf 2751782949) (lf 126452897726548) (lf 2751782949) (lf 2751782949)) (node (lf 918844288368394372) (lf 15301640246) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1908841) (lf 1022421579755667488) (lf 1908841) (lf 1908841))) (node (node (lf 6420178585566483398790) (lf 3342663) (lf 7674638256163890004000) (lf 6420178585566483398790)) (node (lf 8707709974640019669132) (lf 16107044892) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436448837) (lf 119860458373196) (lf 5436448837) (lf 5436448837)) (node (lf 8389501005) (lf 5460875833932270125068) (lf 8389501005) (lf 8389501005))) (node (node (lf 963857191877664902) (lf 3383707) (lf 7969840213335401267248) (lf 963857191877664902)) (node (lf 12148170899) (lf 112160789856286) (lf 12148170899) (lf 12148170899)) (node (lf 6107603027) (lf 9298140910026889052236) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 7969849200743446724620) (lf 679987) (lf 679987))) (node (node (lf 105014166282391) (lf 131950321729590) (lf 8560262142076933308496) (lf 105014166282391)) (node (lf 12685107371) (lf 95663149203502) (lf 12685107371) (lf 12685107371)) (node (lf 8389353549) (lf 9298240002412830916708) (lf 8389353549) (lf 8389353549)) (node (lf 16712114393) (lf 7674728318260832927758) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 1187973) (lf 3178789) (lf 6125057705276382412822) (lf 1187973)) (node (lf 15637749925) (lf 1144039658604183652) (lf 15637749925) (lf 15637749925)) (node (lf 127008023060679) (lf 136347495596086) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205353373736) (lf 1022413883576811558) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9731956877) (lf 3293529) (lf 7969849211738563002400) (lf 9731956877)) (node (lf 105015240155303) (lf 981897974504865820) (lf 105015240155303) (lf 105015240155303)) (node (lf 1062963875027648652) (lf 14630469716) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7584211023) (lf 6936642381429482881036) (lf 7584211023) (lf 7584211023))) (node (node (lf 14563877015) (lf 112159112134684) (lf 7305766438277950718008) (lf 14563877015)) (node (lf 103916265447573) (lf 7896134291938117009438) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973385237) (lf 8043744299713359953998) (lf 5973385237) (lf 5973385237)) (node (lf 2007157) (lf 7010429358823966933006) (lf 2007157) (lf 2007157))) (node (node (lf 88521290481808) (lf 13825531982) (lf 88521290481808) (lf 88521290481808)) (node (lf 103916399665325) (lf 7896134300734210031662) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825364418591) (lf 1022418279878557708) (lf 69825364418591) (lf 69825364418591)) (node (lf 8389566525) (lf 6493974571253223391252) (lf 8389566525) (lf 8389566525))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16980582641) (lf 7674593213570546450452) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 16643981319) (lf 99517413499043) (lf 99517413499043)) (node (lf 140200551866527) (lf 117659824472116) (lf 140200551866527) (lf 140200551866527)) (node (lf 130307766132901) (lf 1022405086275698708) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1400971) (lf 3309873) (lf 7231979443291280621590) (lf 1400971)) (node (lf 33538393350181) (lf 1080959575597105180) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047159881) (lf 113262180548666) (lf 7047159881) (lf 7047159881)) (node (lf 892971) (lf 1022431476971077688) (lf 892971) (lf 892971))) (node (node (lf 12013723795) (lf 3391851) (lf 7010591500505180471332) (lf 12013723795)) (node (lf 62125695688745) (lf 1135026961187029020) (lf 62125695688745) (lf 62125695688745)) (node (lf 8781587041621250719886) (lf 126459138850916) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 62129856716849) (lf 7305631306099873546252) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 981886983952547978) (lf 1135001673023848492) (lf 7969876248729490063420) (lf 981886983952547978)) (node (lf 93696104730989123407855638) (lf 9298239963929923944478) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108004270019068102) (lf 1035947767908483156) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8121147479) (lf 7305631307199385174030) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 106501) (lf 3195149) (lf 7969840197942238478356) (lf 106501)) (node (lf 88859811120682653817520134) (lf 1135019265209892940) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 8855473082258443518004) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 1022424877619511318) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 25840603766799) (lf 3522875) (lf 7674584212968361459744) (lf 25840603766799)) (node (lf 130304007577765) (lf 918836583665713180) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893214411) (lf 1116994970223018042) (lf 13893214411) (lf 13893214411)) (node (lf 1859755) (lf 1044959921273897028) (lf 1859755) (lf 1859755))) (node (node (lf 1237015) (lf 3408249) (lf 7010609516003201613862) (lf 1237015)) (node (lf 1080961229026328744) (lf 783713200205316126) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 114912858316945) (lf 9298086866831360507980) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175145137) (lf 7010591487311040937996) (lf 16175145137) (lf 16175145137))) (node (node (lf 52229017165839) (lf 1144013269854748677) (lf 891820484667686980) (lf 52229017165839)) (node (lf 1116994424494424216) (lf 125355869110316) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136903762043081) (lf 9298140915524447191126) (lf 136903762043081) (lf 136903762043081)) (node (lf 66527500640313) (lf 7010591488410552565774) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 598023) (lf 3211543) (lf 972858889681436692) (lf 598023)) (node (lf 3288670245) (lf 138547391594580) (lf 3288670245) (lf 3288670245)) (node (lf 1026932878649892996) (lf 16912449590) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66528037642343) (lf 1022425977802244128) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7600842271574514024582) (lf 3178833) (lf 7010591498306157215776) (lf 7600842271574514024582)) (node (lf 26941189349391) (lf 927853678659469340) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827885064449117683724) (lf 136353133035596) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175177933) (lf 6493893502061884063756) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214797335) (lf 3506559) (lf 8560145030894435418160) (lf 2214797335)) (node (lf 1482805) (lf 119857371365406) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 9298185946023162839116) (lf 14698602707) (lf 14698602707)) (node (lf 2007267) (lf 882782499087351820) (lf 2007267) (lf 2007267))) (node (node (lf 12819095695) (lf 12483338298) (lf 12819095695) (lf 12819095695)) (node (lf 9224227824150620029098) (lf 113261375242286) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 5704884253) (lf 9298276037806919712880) (lf 5704884253) (lf 5704884253)) (node (lf 16711884985) (lf 972855591146553358) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 1253521) (lf 3309861) (lf 7674593214670058078230) (lf 1253521)) (node (lf 1400875) (lf 1117019160485757030) (lf 1400875) (lf 1400875)) (node (lf 127008023109831) (lf 1080981565829988406) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803303) (lf 1022435873809694758) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10805715085) (lf 3473755) (lf 7674728328156437577760) (lf 10805715085)) (node (lf 131404458762415) (lf 1117005965339246620) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535523106831) (lf 16643981396) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927727) (lf 7674512144379207122956) (lf 7449927727) (lf 7449927727))) (node (node (lf 12416458905) (lf 138547525812252) (lf 8560145035292481929272) (lf 12416458905)) (node (lf 103915996881045) (lf 963857187447930910) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 9150548944137946316878) (lf 1761367) (lf 1761367)) (node (lf 8121131061) (lf 666610816484802574) (lf 8121131061) (lf 8121131061))) (node (node (lf 11476967587) (lf 1106004) (lf 11476967587) (lf 11476967587)) (node (lf 103916332548268) (lf 1135002771931168814) (lf 103916332548268) (lf 103916332548268)) (node (lf 14564335777) (lf 1022435872064864268) (lf 14564335777) (lf 14564335777)) (node (lf 1139548161054703804) (lf 7305631310497920057364) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1138823) (lf 139654890193136) (lf 7969786154746709934100) (lf 1138823)) (node (lf 125905692598437) (lf 16912449543) (lf 125905692598437) (lf 125905692598437)) (node (lf 139650796044446) (lf 131953475846196) (lf 139650796044446) (lf 139650796044446)) (node (lf 134705543946405) (lf 1022418280415428628) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 80999653353768227677749252) (lf 3424567) (lf 8560145016600784257046) (lf 80999653353768227677749252)) (node (lf 59927477723149) (lf 442396) (lf 59927477723149) (lf 59927477723149)) (node (lf 15638012103) (lf 125356808634426) (lf 15638012103) (lf 15638012103)) (node (lf 811083) (lf 1022421581634715708) (lf 811083) (lf 811083))) (node (node (lf 1220629) (lf 3375473) (lf 855774095462613028) (lf 1220629)) (node (lf 11215841098488869093392) (lf 1117018059967332380) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1712209) (lf 139653278580836) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510795824) (lf 6493992581253686394892) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 33537319477261) (lf 837765197128482862) (lf 936852082894962748) (lf 33537319477261)) (node (lf 66524279136309) (lf 8486285994806401679404) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108004270018969750) (lf 1035953265466703956) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8523800631) (lf 8560009904213916385294) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1155205) (lf 3326221) (lf 7674701299961603538964) (lf 1155205)) (node (lf 127005338443943) (lf 963883579015348302) (lf 127005338443943) (lf 127005338443943)) (node (lf 55531042054213) (lf 12482723894) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805324288167) (lf 124804636852246) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 81605370651179753903570950) (lf 3227973) (lf 7010510433512864399392) (lf 81605370651179753903570950)) (node (lf 103915460010125) (lf 1135009369000722460) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198019) (lf 9150548933142830039098) (lf 13893198019) (lf 13893198019)) (node (lf 1941613) (lf 1044959921408114758) (lf 1941613) (lf 1941613))) (node (node (lf 84023517546404981246148614) (lf 3219847) (lf 891803991993270310) (lf 84023517546404981246148614)) (node (lf 1080961228892078224) (lf 10603642910) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14027432137) (lf 1035940071327039564) (lf 14027432137) (lf 14027432137)) (node (lf 974965) (lf 828739303558807564) (lf 974965) (lf 974965))) (node (node (lf 52231030431767) (lf 442375) (lf 8560226106682844512324) (lf 52231030431767)) (node (lf 34638710399027) (lf 138550008840236) (lf 34638710399027) (lf 34638710399027)) (node (lf 1117012018962432152) (lf 9298239994716249522262) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 113643491687329514818043960) (lf 8560117990604973473806) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 598033) (lf 3326231) (lf 6789122477532624715798) (lf 598033)) (node (lf 7046832169) (lf 1135024762902249558) (lf 7046832169) (lf 7046832169)) (node (lf 98530627489893313900199942) (lf 1135019264605519926) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642341) (lf 137999447474208) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3288473615) (lf 3342673) (lf 8560118000500578123808) (lf 3288473615)) (node (lf 34637904994319) (lf 1026932871938015260) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306155323589) (lf 117661569302606) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676909) (lf 7969633027961332547596) (lf 15906676909) (lf 15906676909))) (node (node (lf 3825410069) (lf 98964972404764) (lf 891809489551409200) (lf 3825410069)) (node (lf 31339638464533) (lf 136350046027806) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569875) (lf 9150666036628746534988) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 972854491634925580) (lf 2023635) (lf 2023635))) (node (node (lf 10625473221738958618640) (lf 102263507550266) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 68723570860085) (lf 125356003328046) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232909938767) (lf 1022398488668962828) (lf 52232909938767) (lf 52232909938767)) (node (lf 1040507) (lf 6124994653782087483412) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1646745) (lf 3227943) (lf 6936804516513626652694) (lf 1646745)) (node (lf 3959775267) (lf 86865042718748) (lf 3959775267) (lf 3959775267)) (node (lf 8486466157489772093574) (lf 1135026961187029046) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132506789388457) (lf 1022420481317765168) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14027071633) (lf 3277151) (lf 891800693458386976) (lf 14027071633)) (node (lf 105015105872015) (lf 119852807913500) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929465358) (lf 125358687682646) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 5903633720499123699724) (lf 16175194343) (lf 16175194343))) (node (node (lf 12550660243) (lf 918821194462494750) (lf 7674737348549831868472) (lf 12550660243)) (node (lf 9002857885867424759956) (lf 1144001175227105310) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232775720983) (lf 9298140911126400680014) (lf 52232775720983) (lf 52232775720983)) (node (lf 7852564565) (lf 6789077437138304417806) (lf 7852564565) (lf 7852564565))) (node (node (lf 12013887651) (lf 14362402902) (lf 12013887651) (lf 12013887651)) (node (lf 1564735) (lf 9298140893534214635566) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 1130484879860072462) (lf 1859683) (lf 1859683)) (node (lf 14093884496544902398014) (lf 8560009907512451268628) (lf 14093884496544902398014) (lf 14093884496544902398014)))))))
set_option maxRecDepth 524288 in
private def p34107 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x209e41388aca64f13b44f453258b161db2991c1c9244d4c863f1827d08020f0298fc03f00860cac14182caa63b2234459492d9276152c49651ffa3fe1d4298dc24f1cf14c1e032930701494c6609089749dd3010401f80431dd2038c7f6510b8086011488591350c1e44c298bc6ff0c8d242e493890aa62b2d24989c40f187d4c46379863291bb079c46e891d10d520b6499882d00c921b646f81e1117221b2974c52f25d20192977c06525de0822987c16d0105215649e8854a61b16f404152f582ee4bd2495c94512561d42985c065105a24cc4498322909b24fc4265309891e16ba983c83710554c1643481e89093225c4808848a607041c09e530182de052297bc54701054bc66538c05a5e24bdc60252ff92a6227e49d889ea5fb1e0497dc93b125b24b43a8489b928a226a475c93311d5210649e8840a5cf23ac49988689aff35fc9738db69aff17842f58d7ea5e74bcc65352f9922222ca97bc401192520de49f8836a5eb03f404152f3880a315a978c405080e2f42977c87110554bb62d7882f80ca20bc47652e9a5d220b2975c8eb25d324cc46d4a71809e0c42439c93310e529be5378a710105064e0bd80828323064c0138190a5cf17946bc52e586564b8e382830c916f0f1445b85c2a5c3155c2198478a5bf095c10452dd8fd21c34260880b0ebe171a45bc8b7117623ea96dc7e3080a4a9a963c7a5258d239649d88e4a5b322ec45b48a1914224464938910a4cb1f8c2029264a5af1f8c1a4840307814b5623b8644929b253445687fd8fbe1ff43a583c0a5a747dc4a052d186260c22967d2810d7949a63019268a59b0a7479552cb8f361bcc3fd52c981e60342963c13907354b1622e8632a5871a24960c27107754afe25b84e6a57b129404152bb90d64ae64178064914f24cc45348ab920222aa95bc6410d194ad637687fa9237246c35252b38e0a0c224a1c55d0065208e4118942a563148c38f4827904e25043f852af85161af2956c0cd0a314a8695088e4a5571fac14584150e1e0f5c3b0880a90031f7c40052a982724272953c79f0ffd4a9608a815086771fac20b880a866f0cec03c83368b3f08ec18845998b3e1d7c2cc52a38df61f7c3cf840d0ff94a8649d8952a53f130c25f8032a53b1f7c3cd86f30ff918de3018636a537181c38484770f62193294cc4b724f54a5e13482630c454a56303860b0489245641389150d494a4e3528941129e245247cc6050eb6474c90682690c45209641288f8a5232514479528f813206242628032a51b12f425c8032a3e747cc479528b805e063a944c76d086b026421a811d00654a1e1f986e305914a16177833ca507194431a490f921e254a940c6090c1600ca93fc79d0bd61fea469c92711a549f64a18945124149ae8e8891e91171b1c935871d1116253c48f527b8dca48f293cc6ed24ef1f7c3fe52758c0a1e2436d8622a4e703341458413061949c6145830ca4df181436f923ca4db49844a6490f9276243a935c279062a0b8a934c45d0c6d499e07c833ca4bb200c92e82e2a3df47bc401526586920f0216bc6970d461c7c16b84fea4c709f41a483c88ff71f7c3fd5261929e2502172c7df10064974172488d924e223292fc7df04fa101c173880324bb22344938954a4b7090c3858246a4b3014c121870b241920be48e882ea4af10ac23d43858086098c0fa822886f70dec3ad8384815700fc15c80aaa4ab213449f88668227038c0ef4111822604443b6525386960f5a928c0410f0e04d2927c49b0a121522926c7610ed6165a925c04102e6020a321c6070c861af2924c1f5044d491e02a8431096e11e2922d0eb091643ca920d24121f6123488250f5a1ea121c24290f6a1eb43f424690f4a487490c880848521f5490e245849121e9490624a849121ed48fe24c849b09cd48f63f582870d7948ee3849239896e1af2000c011000215cc2215237807e0b0c27180aea453014c914523584be096c857523380a6099c041523184ba0e92096c10f02e604b2917c7e9241e02b4916c2830dca48ae25d86bca453091c018847ca44f05dc0f7522580aa127c041522385720cfa910c03f2431487e08e803f025d487615f920ea4370ee41d887870705486608783730259485e90780ad0dca0b2290ac0f703dd484e3ea8737077201fc347521189521f5439a868ea41f00fc0554871927e21c2904c05324114836131805303ea091a905c2ef240d4826123801d0105481e02982650491231e49e88c6a40b14fc04152038fbe1e7c2078802a40312a404151ff925a24ec45851fd821a04ca8efc7e923bd47ee388851ca3f306040c28032a3ef253c45651f58fbe0d243cf83c923c61ff28f9c82312a147c63ef84070df609f440091efa3c60f128edc6010f021b348ed51ed86960e0a310c6050c4147ae1018313054147a63ef840907c209ec1e241c38272070a8f3c44b006547963f4855723bf13042e351d98efa1b441f487f0915f1f7c8ef882712824764457882312a21ffc400873f0d261fc28ecc3c30e8a47628f1c95123c3251445751df8fbe22b44a683c30e961ffa8eec3450781476e1038614a3b30f1434b87f0a3af12943474917908224f446b43b58fbe1bec13c87fd0d4a25444a2891687670ed403e83b2a3ab0d241e351d386a2091a8e8c94f12991a2603b807d067d1a1e34380810d11) (ReplayFast.packedGroup 6 0xa1c92953a1811a483a9cfc21705914e7625d85c6a7271ea49c9539b885e113a950d2a10b0d4e6645d88daa72f193c22c8644a72719cc322864b0d4e1c2c94b939304854e5693687f0a72707d43115391885611e29c7c7f125a60f0a9c6c7070f5a12742558644a7171c1c3d6864d0c8a09a4348538984d2090a9c3c17307614e160fe8242a70716942c25381928a1ee49bfc8cd12694df64958950a6f70a2c1885379873a0df29afc6db26bd4dde04880cea6eb04549b9c16d02914dc613a868aa6df09c41d8536d9062220c119536b861a0c3c1448246a6d3225c418536782e604c29b2c28b07ad035e04880d6a6c7194c92ec6cb24b94d8642a8828a6bf1e24310535981224b22988c09101a14c1e29984b70a254c0e1348308a5eb03d406a52df84e61a2a962c11502914a9e41888970649498e2cc85970ab6052292fc5570b8d49762208610a45f09f41e4522384e61a3a90cc0f301a914563588514a42f10ac23e52138b4a1ee28fac037260d22de3f188b685af1bf416b51dd8fbe497204ac04f0129222e18a888a85cb1bec17251d5807e48ba4a7c03f242d25163d092c4927f1bec92f493d84e2484a49dc40523e924e6301935892671f8c8ee493180924c0a497c603262124a613892f4924f00ec96f48f980a623e22cfc2890b3d24962009262923b1f7c953491b82e64862486c0f924450f163f183c48c23180430841238072048a319c6030c65082e01d820a841b00ec106420980760822222c03d0889110e01e8442888f00f422340a3806e028a04fc037013d028601b80a0814b00dc052413f809204fa09ec0490279050602481408277012409d41278072049a05ec0470179030602380c0817f011c05f40c3808e030a11ac04b046908de02582368467012c1194129807204a2107c03b041d08e60258238824b00e409249078fc64752230c04d08c1118e026846288bf013422f4467809a119a232c04d08c91ffe3ef87fe8c6b180c31a48e1928a2382481c945120d20ce4a78832919b253c48648c1923a2302440c91d110121d648e88749077247441d4895923a2252423c91d108d232e48e88cc917f24cc45f487f926621fa42cc93310b122ee49988ca90c722ec43148619206218248cc9271235244e4938924921324ec49c489d92762272471c93b11c5231649d8908917322e446249019172244a478c8b911e1237e45c88de919f22e446748979202225a441c901110521de480887691fb24fc47e48bd927e22f225ac93d0969005e49e801690f724f443d475192621d42468c92f0ea120ce49487508d4b246435244b591a212d2032c83300c920c64188064905720ac0324829905201928f7c4070df61f7c13e91eea5071bac30192828e9717a420483c30e9e1f7c1e286a30e961a74401895111e7251447985c287831f8c1e043c98fc60f221e1c7e307850f1e3f183c690071f7c40145c38fc2170a309c6010c2518563008614a6a701549a9535580aa4d525c1c04f17054c060289300a593013c96453178c0e4c5a9a5c53526954cbe36b932ea5c3015497052e585064b9292cc26324b1496e029925a815703e405552978c0a4a5a92bc05524ad4a1e1439286a4e71c4493952a580a24a9293fc6f924fd494e3f59252a493098c924412d808204b291bc0fb246d48860b99220a42309d4908535781164872121c053048509160298244848f014c123424b80a6092a23ec05508f9120602a848088f7015423d447980aa11e223fc05508fd202e3f3880a8493014c12442278086089a8e9c05323a5171e3f485c6816300fc05840ad807e02b2100c60b040104ce0208132825f010409740d3809e034a06bc04f01ad1936303864ca3fb01048fe414b80a2052a0a6c051029905460288150829f01440a740d5809e0352067c04f019d034602780d0815f00fc05740b3807e02ca098c041026105260288148826b010409a46238c0a188a313c6050c4d192e303864a8c93181c32446478c0e191a322c6070c8908960218224845b010c1164229808608a2115c043045511460228450889f01142274455808a1152229c04508a5115e022845687af1fac1eb51d98fba4762312c6050c4918a630286288fef1f943fb5343809e4d5a98fc04326854a5636c931e9043014c94a40179042005a59bc2db166d02560678093012a1af29aecd2b17ce0c545df443388fa1824219876ca6b715642ad8032a6b31bcc31a535781ea141c5c153558a0a4d4e218847a970702540684b7396e617ac2f88b8296e72dcc96ac5ef1af10a863668207054119de3d587030c0e19dc96a534da69a4d4602a8598a69f1e6c3ce8dbc98071bec3798c02a69b1eac2cc859b086611ea986c5bb2619351658b8ae71a8a17346a7534b8e064d2625b8518a68f06740d08efaa68b42e47fe835f21b94d0e035802304514d0678a933f834e3fd299ed0531eee13dc82851ad9f9646bc27b91aca677007c010818e962f2c5c6cec5d70ba2367258bcb050b922c5a413c7dd104d4ce630186f70f464ce299bc407266d4ce61188634a66f1bec4a6c7dd12994cd64ed85d513bd4cce3bc86c90fe31f743f85331850e0b2a444c92711114cbe01f80450a8213ba996c5d513e54cae02080430f0e47b2994c231225d477613e91dca4c30aa435e494d8fe249844a648d5924e2352456c5e10ff5)) (q (ReplayFast.packedGroup 6 0x43c414c857f037a02fc422885910e604f4009820a8283124c876809301f63c5407a8f950202432c03c848f21d21224875842b092e43cc2418e4f1ca6132426c84df0a6e11ec31586390c821af485f8141291a07cc85982378c3a114a0a0c291053242cc30e81f7044d024ea3a9063091e43a424490eb0856015424990ed092e43cca37806100c6120c7278e53257a09a4137827504e642fc85990d7219607cc1c78b370992138426c84df1e2a0a64a3f8f950a1611e423d85770c5618e411b86bd1106024c42e80d1035a0502a3fc05f00c60b6c043948b04652cde13490bf20c609d486b838f04e6432c215845128fe142c28490f11f2a076c18781bd166d51f624b90f3091e43a424490eb0856120c228861d2166183424990ed00c611eca3f862b0c8203ec08090bf1e2a432c0f982db28f951d624490eb00aa123c874849321da125c879946f00be120ca44925709e2142c7ca948f0992138429b8f15257a021c134826f04e642fc85990cb05b60a64a3294750145523e24490eb091e43a42419466a913120c24990ed091243ac24790e90856015424b90f328de018c31586390c8242fc39a9489291e150c07a80fb020211447ca8f152196183430e82db216607cca3ec299046a51f4105548f89061224875848f21d210ac23c804500aa124c876849721e651bc7278e53257a152413782730992138426c84df2166432c78a86bd03e60a64a468f950126034c0688289028e00caa46c05f00c60b6c04382352917028c41b887ca91314cc29e84510cea4af2a43c08b0159521623d94838f62166aa40c097031d51fe23d86710a9151bea3790ef091e43a424490eb0856124c876849721e6018c2418e4f1ca6113c22985330c1a187430c847908f642cc31587b10c8242fc0f9947f1fea05a40b9811120c6435c1c7823710fa21c41068357026551fea3790ef091243ac24b90f30906123c874842b08f6190485f81f3092643b426c8e531c9e137c31c86bd08f215dc2708f1500ee018408f81a70ade51fc1af90d702da418c083812528e2212c7ca8855012603440d68930a8ff0184031820d28f604a2a37c063090605bc0bd817520c6435c7fa85b528de17d48768487091a125487590e921e6485c23986410c5642fc1c784530c1a1874859835f03e6083411b947d90f621baa3dc87710a151e621592170ce6114aa3bc087017e0284a3ac837108551ce36f86bd055e188aa38cff500c2017c26484e11e2a4d040438125282e0282a37c5b528d251b62fa90eca8d7048ca11813ca8d3120c243848d21d64e4487454678856113aa32c08701815186043806100be15dc2c89063037a02fc4228859027a24c4082812f1fe918f63e9868e8a43120c2788e4f1ca6121c2908493092a43ac87790f300aa495c21584790c7a15dc2c5859120c643c427c8f9528c61db4a30804500c2017c06b8091023606b4069803300ee03cc077834d03f2432c78a90b30532028c41c8859126204c47fa54619ca6393c24390eb092643bc241842b08f2162c24a90f324ae18f4a31876d0b22418c2bb86390c820154022806100c60b4c048811b006607c414494610612220c07992c904e621740d68083126205d47fa54638c32114aa30c483090e125487590f324ae18ac3208235217d517e04480ef01a11ff63f18747123222cc4aa87fc8e8f1d1c3a6945da4ee516e8f183c0a8b309ac1145457a53e5082a2ac26d044d4af602292bca8a7187422b54518aae166a470c8e1126d513e48487baa89b20cc49a544b81be0374867544981d603847c75007807200f401d90068a5b094411c45298a52017c29654478e06146273bcebb1cee18c4765544580fe02041dc543b80f250eaa21c16d07715106368877b0fe150fe9ad859a925f1e6c94e890f125d50f63b0876b0b3550ee03b83b8a87301fc1dc52178932485aa1bc2850d7950d64848952a86707cc1045431856a089aa17c3e1153150b6a1683db07ba2a42a16cbab07ce2ad2a15c2f501e60cd2a14c3eb15210d1e0ba8134840b0d1c1028366a84f03dc059542582d6053aa11c84d10ad508638486bca83f022c0c7541d81de02caa0dc6fb1005506644e8364a7e304841b253e38a9a4f8a365c6cb27e1505e41d884ea82b01dc19e54138f261ffaa08c11d0ac200ac0c7540f86860e5aa06c3f1183d477637d91dca817080c30954098e121ec423b8644a80f12ac3485405840e1e043095403881e2472a00c6a307914ffe30092faa7fb0f7c49953fb8df620029fcc28305994fde141830ca7eb0a0c35e53f38e1e105440553f1888218529f7c3cd0ed94fb630393eb8f621db29f4c78d0c414e4e3c29392a7cf022401953e58f5219329f1c13927c316942c353df82d205229eec2230c454f6e4879338a7b31ec432348a191420e521c4c38925f54f5e3278646a7ab24243de52bb8ee21dec6d541dfa576077a9e9c82d10894f4635d82cca79f0d241e153cd82de053a9e5c26704914f263278622a59f062c0c483d3259d4a264048807251248f29e3c17707714f161a5837ea7870f2c0c853c18f5e202a9dfc5f527764ef685581af1fad4eee2fd85f5220d4ee616086bca76f05ac0a453838a9a4e0a9dac22327671b7c31453b18dba114a9d7c3f10fed4eb61a283c6a75709ec1e253a98796107a9d3c28707ad4e961a5876ca747) (ReplayFast.packedGroup 6 0x242c48486130f76080c9bc548b8ec20df2a3ad47512a952262ec8bd8a8ff0d2c8f6837d02e604ba481c9031241513ea278952a8fb197c30994790f7551ee32f8610a8f3240c49b540b9216502aa3ac9130e3951c63af87daa8df0f94549546da3a21feaa34c77d07be1fc2a33d26b0ff54f7636f93dca8c749ac38d53858cfa4e143264143805a009c0a1943ea8c30444876545386be0822a0ac47d08f2491ca104119829a045e08c81170ed94f9604480ef241e02b4a2f80cf269312dc3888716a67f1c2c18452bd81e249160e481eea473041c09344ef8d164f9434844e989de1aac274486d81d621b429550ef869a0ec233fc485084e049433f8442a1db05c409750bf86061c5a859c6310469394e36f86229ca3114c22786dd2471393642a887b027608cc0d682d3019d2dc635686bb09d51c8639587210d79217e3c686288a37233c42f45158a2a146a5b2c70710150c86418889706412cde03e941491a304ec009823290a709c419e48518e1a4d2241ec6a70d6213aa38bc6e527e919fe45c88528c7b0454980458b891620b2290c081067910ee35586bb059110e637183418f161fda11bc4db09c61af2049c4e30db2152202cc161020e160409f40578906015c8658059020243b4243848d21d643a4215844f00ae432c02c810121da123487480f91e2a03cc7ca80870a42121c875809321de51bc878823728c251a211bd0f100ae432c02c810121da123487480f91e2a03cc7ca80870a421254879848721d6024c877946f096e146431c9461242d016602c90e9091a10e202cc057219651bc022805921da121c24a90eb21e609cc91240618a16034a02bc09321de015c875848728d9015e02b8f1500c2024c8778483046e18f41a0807901f603bc876848d21d210ac2279257269616cc3474341812643bc31e859120c6162c11b848328de015c78a806108761164327803f1ca2393c7298e4d244a09a413a90bf21ae0e3c02c90ed091a43a4215845328c6495c340867f0eda47941a087169077046c04583cd03291c5e6298c5518a2312462687170f2a1dd42a78633106b2444468463d80ae3c54030809321de51bc24187d30b7d08de02b8f1500c200fc04990ef28de120c11b85bf28f219f48749225091a03ec876423780ae3c5403086410c72120ca37809321de00fc2c8847708ea08dc912867508a643a4246946c846f418c87890bf062603ec07790ed1f2a0c3c0ed82db09f206f459d4061890643cc9228495092243b487484e128cd015e04990ef00ae43cc24a946c80af015c859804328de120c137806121d2514c11b8025085618f4041406180ae42cc137933f0086026c04990ef28de121424690eb21da489407a8f950fa612148758ff5012643bca3784830b7e15cc9a0809321de01842bb859121e2418c08381bd024a508c49847cb83f208a221ec61b045110ee3e5858f0b7d0506131824280af51bc02b94171fe9018e285847e80af026c08f93410876015c14c946f00c607cc0a090bf00a609a495e857321d1018e21d8057053251bc21e806306be435c13a857321d220d495e406380c2017c031820910ee214441e88398246003404f483580be018c241804f004a3e5422980870c1a2d9221ec11f0876015c14c946f090620d421e90eb090e121487690e9257a0144027802520c63e54227810728e10506030805f001e004c0a0443d80ae10eca378055053220d495e90e9012643bc030843d109e2cda21ec05f00c620ec43a80a5087a082a41ac06100c609a413a90bf21ae07cc1af812928f60822233c591029910ee8798495087343b402cc0930bea43ba02bc48300ae43cc9228495092243b4874842b0a86113a02bd33f1fea119c874848d21da03d47ca8087090a43ac03c8299012643bca37805f0906015c21e80a3107220f441a8873112e10ec0098107124e418c1af859121ae1f642df405788ce43a424690ed01ea3e54043829900be016402b806328ea082c5b8886f10e6041400b88390872028aa3ad33f1fea119c874848d21da03d47ca848521d601e414c809321de018c24181f3217e1904a3a820f06be435c3ec85470d1d51d6043809b00be21cc41c9341013d10ee24290eb00be016402b80630906183421d801703e207cc85f8641048a1a2c169871506414cfea37941688cf0a64a37805f00c6120c233800f010e3e5407a90ed090e43ac2158453089e1834264820b10e620e4052933f282f043c0974b3782520d5c1af90d70fb20eda233c4670906114c22b842b0c7b43ac243854321d9119e03c8299012643bc02f80630906183423384c9014620e441f887311be082c0f990bf0a8643b424385210a5243ac38a86410c79119e241844f085643ac23384871f2a03d4876446789061834227842b21d61094018802f00f2026c189809321de51bc02f80b502062cdc8318b7103e642fc2a390f109f6505c2df868f0aee18ac23388bb0486211416980c0a82f16cc0a64b718532026ca37805f00c6082c4398839013e04bc9a04b65813e082c43b883c966f04dc189809b016a040c241844f085a10ac217853d21d643c40ed85c709f606f45b88b6d0b922d920a0c09f282e0492049c06100be018c24184970926122424790f321da43ac874842b28ea418c04980f501f604047ca8f152196021c0a0845128fa183430e84f12166))) (q (q (ReplayFast.packedGroup 6 0x20c445583a4aacb00ac069556382ea04baab0c2452abf00a4067555d849e07cc1065423a8460492aadc0e929bd49560ce81e124aa0492900c1012401556616482cf01f202b2aabc5811c815556099812f06e605d43ed555381224a02a7fce9529fd4c5698a8ca918b2100c5b15315a62a1014732c409167d387e70c8e651d1e0d8470f5551835a107aaa7ce1702c2396a6cfc6571b3d55360aa9463820e04ea6afc38b0749345e32b8d16987b181ca318c3d0882357c6adc6511ab5518e32f86531ab211046d35371a6e23adc2468ec4a637518c98d8e6caa970d84a1955498e6e1a1aaa3c16502ba38a2aa2d2b9109e0492aa1c0ef0112033aaa0c7570fed54fe021803f059d544e35b87690c0a182c3ab82cd05925404a8955318c0a182ca2c5525825e0dfaa8cc4a308a5544e1bf82289ccf05a4086812e9c4710644054e199cce388c1ad8e189ccf0d741af8e66aa1f181c302827528721a32a31c25b04aa398a9ccc03d007639a29b8c49509223ac2977c1f325dd4a9e0b99416941f1b8c3ab8a0f0fed3aa6302860908a93a6e07180eb1be920e642688389d3300e401e8e249d2f03cc17a833c9d2b007c03380ac9d1b09c41dc4e7d8112034a4b1c71912c539be7378e8d04a239e2737c25f04aa39ba724c85b027937be39c93709b531b04a314a0f941e0fd440c83b2964f13d42be8d64941f283c2fc8b269a7f05ac619c1cf03dd2c9e6198a0f07e60fd435a87671032206c2e386070c0a1a1c6d18b271d9638a4a9f81a71bee064415f81cb038e39ac7548e3d06be0e346044b279b46181c30286871a7e38ac2b78ac51b4638ac0d38dfb057e2c9c60a4da382e204d269fc6070f6e34fc6918d438ca234a269fc6051a3530f630286071b5630de6d186511b5130ce50786b50c0a181c3718819103617ec2fc86871d2e3a6474e8c33186e3a4c273856d1873350c69f86531a7930de74b8e991d361d7435786b50ece1814304845508a648fc2758e950a26165c15c84f50afa39f438c8d749867181430484c9099e11547494b1b8afa4e62507c81b141e39241fa8b1a9863043c0994b238ca2348a58dc6050c0e20643438e9d18622c8ca9286570cbe2c6a618c1a1033a37bcaa08e1e941f0fd4148951304c2550c618816318661edc40d95312a1e0afc15c819d1c32386c714803b0bea389c24a8719141e4a9a619c81b07ea2064a8c4c31aa86544c1fa86050c0e385c40c881b2a7e069c6f182bf05723b247238c31187230cc3288c3c9863181430387b71cb617d472c87191862194c61b5543aa260fd4aa18819103654643db83471cb5550e1fa95131032206ca9f95192a1e550609a80692a0154fea988b22aa772b045628441159554be60a8c1b08823042a89d53b07ea181c3058819103654fc02095132a8247f4123952eaa8301f409a553f9cc238ac0ce8a992a3254f61cf8a9eaa771814303881910361a1aa9cc487105554de250951aaa6b18143059504aa1f0774a8781a11bee1edc6f755338c1e3952a98c6072a4a195c566552f9c8239e474e838f153d54b60ab813c9183230442d552b809a012471c52a781d24a9aa94c6050c0e36343298d8aaa4f1d743b3859aaa4b18143038b210ca62c72a91c0c70a315486302860b04de08a2a8fc26f0595547672a85711cb5546e302860908a5258e16d832092bf257c4b18082aa030104a804b279cda38ac1af8e9c964718143038b1f164e194459155198c0e18143438d2315a2285468d8d290ca2544aa8bc9512a2b47841e155139cc20674a818e2b00d204d2a88ce650c1e3a4aa87d50f1bc606741a38ddeaa1f06840d383471c2d537e41694deaa1b4da418f550b870a0c22a84c87b1051541e0c281812501541613682289d933924721835f1c2d38fe75e8ec90b0238faa81c19d034238ac6fd9501821e53fe0459280a9fb181430394fb80fe01f434554f9811202b2a7bc3ff101553d63c487f6a9e71bb43c99276a7bb1e349ee52b7893e4ada417c82f0b554e6624984f508be4e6429554f1906222ac91854ef8d4e1ab418654ed83fa0d52a75c6df0c41119e0b78466a9d305bc2c894e7893a16fa95bc269256d53962158452a9c7230447654e189821462a6fc86903cd53761338246a9b707d411254d981f2483a893c2e1224d535e114838504de191aa6ac351051a0f5aa69c62904de1882a68c6e5059d51ee3b9947aa99f1f243e8876ca99b3e7483581bb21e1532e0789376a9931aec14689430b8d531e3cf9276a8db51b449a54c5926a1ef2a61c82512ae49faa60d3950ff525163018944a97f1c3419d530188ee5024a5a85a10c9a4c04134802d04854e0637786030cae4e02a5ec8cd128152ee4a489130e3552e603b8148a96f085ca3f54b588ee1ec42cb48ad8f3a22b2982c82d260952ce36f82cca963197c3dc523b8c0e48eaa57c4370c2152b64a989090f7152ae96c895924ed52a62608512a8f351e430954a784d60cd2a52c0e5063e027c41b8890a94751e43dc489b913624daa50d2770d3a0f022b3c89d12124bec1b285670f79527e3dd8909124552763d88644a93724544435499a86a49daa4bd39b089e10ac2cb549584de08b2a49c3431065524633987daa91f117493f85eb12aa235427e548d84ea0ee2a31c6ed0f26197ca319276a57f14cc95f41c3881e070a9bcc95512a6) (ReplayFast.packedGroup 6 0x127c348548b8ea6522a9cfc285273d598e202840916855986327871cacbf0a2c929565d818e1452b2dc4bb0dae4b3ab2cc7930f3e31bab2bc6c90ef2184ab2ac4c70065594e2ae84c50b8d594625d927aac9f010c039804100e2486c1bd564d842e0802b25c607149e4a02b24c6d709764e74902c7670d79150e2a19204a5af1fc496992d6ac8f1b6414382c8ac8b197ca3ad44f29e522de37686c129e6197ca3a480185061b6435e47498bd220043ff869d0d361d2445b56438f02197cab441c58df617c405d81c51005516637294d128b20b32b20c029005a063aa4dc31504f2526c151549fa93e1c72b1fc029050a5562b1ec40d2ad258c6a1a94f2a72b4e5493b52f78a8a4bda450c7a304622284b1853fda8d24b4c9fe56318ca24ce21e1c34507ba0f0a6cfc65f1b3d55a61cf87990f75515e3039456a59f1fac96746b98d7258c29fcc6c327f1110e2478442a9930594ab4525582ae495245dc0e711750a3e14794c8aa271aa4a8953858ec24e129c0c7a1270151ce30294728867015421954ab8f3e52aab19c077282d57fe24995fe9183122446055d38f26574a0e1c5ef0385050e0388142a7bf04349ef548f8df2523a3a3c6990e8d4f8e3d293e291171bc444555f7869258caa63c6ed298d56f624b95bcab03057cafb556b89325602aa5c15b2ad553fe127954aa8ef00fca7f545381b651da859c255216550be12c945287b70f6ca17542987d250a2049c0fb012558ee25185beac5303e4b14562582de5892b00c26f2c0157a61f895e8887b09bc21e436984da0da2b1cc7af27e550ce1279432a8f71b04a3d49458dea2512a32c0db28c950c61359430a8970384a25544981da512249cc79b127124c60aa8930924b1f8c492491b8082246a486c2711219586e077961aaaef0224abb54e58932539273ec0ef1cf958de251951a96cb1eb45b253b58f1a4ed29c8c49927214d5624d9354a4b307d492c52578932495a924c043249158d638880cd062152ae20294ab24c958ce13d8405078158c6ada8099032d58be0d781b31f794e961a793a4a7f34e54a63469786564fe2281c6930d2e5172173c0bb0dfa10442f8880312aa223446a82e70d46140ab16c4bb24bd064e1388192ac571c2c324562984d60ad419f562784e61a42b12c5930299588e0b9813506ea563ab10c44f2b96114ab0fc49301da20a2059c0fb0165587637087f6ac370224a2f96198e22033ab0bc1d32c2658563889376ac27074c98856118092056c41653e9844a4fa4113560f810201ec19a8705067d583612a860f2c1707cc10556098f0a188a060c0110181581e3558518ac0b16cc2cc560384e22cdc1dc56018c3a08a2affc4f90a5557f636c873cab7b059cade55fb81f2576aafcc0f326ed57de1af8128814320dc05055f5a7161a1aaf9c6a70d660b22af8c42d089d57be44a886aabdb03d406955cf81f6573a900c273240157ae04c80970d7956e607d95b8a9c74a5c12353a5869a00ca0a0c1f5028136e60c480328887538c2214d818fd64e925c5c6090c0e1d9c3ae8597170b126c23d430f861e2e145ba85df17150c3e1878d7b0bce36e2187c5ed0bc63602183c30f0d660c1aa7ac6db29e957a6929878b0d5a1fda431c95123c24f3a0e1c1c310c62564901558dab1a139aaf1c5ef2bc5579e10c820090c34ec427541c590c20712af2c0f12621578ea0181c310c321844ab55e182e2505aaefc02b005e0632aeec0f72bb7022c90755d99ea2069c82155d78f4216949c055d58d8651a2ae9c7712981473613e893aa3933f5c8e684f723915636372920f09d1508e08394229177563427a88ba91db4ae447685aca48f145490b9595248e1c2428c55d1889e56542168512ab9f138405755cd88f255fc23e40a1810e036c05055cb8dba188aae4c2af0d79571e00a820aab8b01f403c81eeab8707cc11955c1846e02b2adfc49d010556f63db85aeab77126c2858478ab73138405655b7834e406a395c1ad03dd0b4625486df0e561a42163c2c70d5a0b4228dc51b08c523062b8842700b2230422355b5823604743b655b382f255d2ad8c1c927c9538ea7185aaab5f05ec1dc55ad894a114aad5c49f08f956a611294eb0451569e07b80acab4b03dc90755958856126422755718f5e55c245dc8db11b222ec41b9595090e117aa31c275010522ae455885ca8470554a119462ab47099c1d855a18d561472acfc1c7029d567604380db017d566e08b814aab33127423c5255820e4952acbc1150299263e04480ef015926364c7898d0105565600880a0ab27022c4a75563821e558a2c5c04d0b15006e00d8021010556460fc83548033006400f8082a4a34944097558f822204baac6c48709ea14aa41cc8371071562e26a80a0ab1300340505251a4a20442ac3c7ab0f5211f21b4c3690451561613a868cab0706cca9655818856485c23c957f8e12191aabec36f02590236046808f0d7955ee17080bca9b7098ca6d554580725512abcc1d726ed2a165428a890bca2a3aabbc0ef241d55d601f80f7010555ce283850d0d7955c6386880aaadf1064121443987ea10e26a2c42f08a914466a2851115fe2b762ec85d515b92bfe2888aff0bb634ea288c5d30b96173c56c450f8a1e144435e556d85da0be435e556b8b0204f26afc2531abd55a60ce856f25cf078497385aaaacf)) (q (ReplayFast.packedGroup 6 0x545c93b57a58cbe1b043c9877512aa254c2b2890b12120d6630983590f75159632f86010f261f7c3ba895512a6242c484856525f55e8e0668711255a1aec18657a1a7821ac492f46fd8dfa12bc48a579f819a076abcec6b305995e6e36a8620af331b641655655aca659542e357978df217c43fd57958db20b32bc9c653280918de3798636a66f0f8c13d86d1266d5e4613e83c6a9e30974a78578f8f2e16942a688e5121216149cb9212a8830f8ca20578d8d822462bc5c26506715e261c2830aaf0f254c48e57858d761314263953f00655e0e3d7876cad335b44b4c436b86d61db2bc0c04300820e0abbfc6f9095e1ff2bbec76110155dee38185350e791d463ef8750aedb1534bb697358fc64784b9a57798df649dabbbc6ed0d864e52bbac65f28f615b43dc57738fd21c1491654a1916252823a8c7470ea24bec96c94a192a652823a3c6a10e8d5dc60ed809101a54abe38292ae8147021c06d80a290031c1440045598b3616642ac847aaedf1f9c38792aeaedb24dcb46452180f61482bb5c7e70e1e48b2bb4c5c70ebe202abb3c567128d5d964849212aec70f3c35e534b8a6a4d2ab9ad73512555d86338873caebf1ebc19d575d8942115abadc2030f124f229b0d36102795bb6af596ecaeb30fcc9d3575788f61662a49c79929255d563838644aea71e5ca269212a7eb1b8c50793f4aea3128c22b574f8f5e388aba6c6db0c515b4602280430c515a66b4c96d09c471c3c71153e18a9a4f82ba5c5410dae5d2625d84eaae8f17542ec8ae8ae8b251c484968cae871ee42b68610a3d71b5439e91eb0c455d063828422ae7f0234058573d8b4e16a40ef56d589d65b54276573b8a6617f2b65d6cb078d5ce69d2876cae6f1dec3ee93d78a9a4f5ab9ac6a10e9a0f02b99c51f0bf95cc638c91b2ae5f16cc3d59450ae5b183c22254718eb251c2b95c5cb0bb22c62b94c7110a31185e30b86e6ae4f193c21b8620ae4b123c47656a78a665a9ab91c7a90c895c863ad87610fb515963dc856528f55c7e2798918ae3b014c02a864cae371aec165571984665c5e440885aa3cf1bac8f35715845e5932b88c7992e215c4e571962d16195c461a18566ae1f033428a46358dd6195c3ca8634ae1b086cb6d486d82ae06cc436570b8dba1882b84c6570f2a1eeab83c6dd0c495c1610c8452a7af180c9eb570389824ab2b80c6cd0c215bfe10c8624adfb155c3b656fb8f624d52909c77524255a363ba968cadf31c4426086bcadef022c0ca56f588a613a2470c85f086e2382b79c1cb03dd23863ba86230702193c08f88e0ade312ec276968509cd484e3cb9212addf3cec2678f38addb56d40ca48e191c215d2b75c5230e355ba6377865f0d821104291947b1207240c38d56e78d123a32b72c6472cca19329ebc7a125f54b4638e92d10c692236446891305c61c7411793d6adc7193c9ee4943a73a06140c08942ac9b0d34b2656e18e0e1eb432356df8e1a375ab6ec7e311ea23ec97d92d90d420f222b3c7750acd5af6251844ea2f745ecb5e56d3a2123e7c0de906cac9b0a14b264dd7896e375a216c6050dbe4ed421696d2adb70a241208200adb3010c01f82c6ada3217cb6886229f5706dc7d553e18f2e4f82b6bc4a30bf95b5629f8452ada74ed49ee96d1894a113ab67c5332d9b12dc2754197805e065ab65c74d12315b2612096c4a4571b5c91556c7836e435ab62c7b1262d1b4e04e86d305455b0e3698918ad8309c419a56bf9eca06f47ed4f9ba0d206f47cd50618ade441a7c9cf9320c206f4872517b8ade15cc8bd56bbad76424c0db8f80ad7706cc0d78fc2ac5f58bcb5d56bda04e15b481556bba1ba417c0de8f90ac5f58bc84481b71efd5ae67ed8ffd037a3d929d1cf1b1da606f477f516587de4e8a8add1650ada456ab5bc4b30b854ac637792b0a52f08c494b51e78cae1c726ebc5330a31374e3c691e69b9f375c6e786531ba5375632f8dd4ad6b16fc2fe56b38ae64102272c4dd09ca1af2b58c4312479429e22e90a6ad5f2cdc902547d8d8251f2b56c08d01595aaeb16818e859f556404582cead531b0432f947b12061c72b53c4b7255910b621686bcad4b1a9c35884e6ad4710b422a56a18dc24afab4fc6f10e395a76339969b8f52191a8f3c6dd0c42479c3115699843600ca945c02b25155a5e209965ead2b019446f852aad271e1433993932d23188c313849908561b74227568f80f601fc0f75341a68206740d08ef0ad1b1e5c2d287bcad17193c1018622ad13099c1225687810216fa968c22f25a15a1607d95daad07492418483112d0309acb34567f8a3e13a2466c8cd123d59f618483070e224c42b3dc689240b03f40f7518984e60cfa8c0d2050b8d421e8c490870b064602b3cc70b04820804a4a8646acef026404584eaaceb014402781daace756543109671893e4dfa470c8e10f7159be080833e9b9307242fe4dc19b9236142ef8dc0a9a71fac3b695b50316250a964c30925920c429bfd4d30d1e188294bc7950dd6195c31a937f0f75475e94b862323ae18a2b36c3b9070159ae188966981e60cfaaebc7752bad479e10d91e6accf1e4c3ce8d90a55b1c44956534b896e1b5c9a5957709d5549604580b0a817197c3b986c1116e53cc189895528160b228f6c34b2a4a043c8f6945506fd54961a5947f044e01f41369524accb) (q (ReplayFast.packedGroup 6 0x1a6434f85cb12751a7e34c89590eea10143cc801724ee1be4be7929d25b653cc6898d2b1a4a2f9c674869f0bc214ec9ff8b608d3325643ba8017080a1e6493b869d0d3213048ea55f789821a62a50c3e515214ffe9ff8d06a917227ca5053ff88ee5c3a4accac512b233e28eac4050f32005c93b86f919d22564561493b959225646894503865657f200bd3ff1276140c4a891e1002e10141a494f510364754be48bbb2f8e2eda9ffc93b12a2478456297c9176124ee28180170dc624ec3b787f69277140c21c893aa3ab2b2cbe38ace9277475428184050692522c40d93ff073e24ea9ffc95323aa522c9ff85030dc6242444f889d002e10143cc8349072e1ef4b4681370b46545cbf453ff913a1e641a487e327fe5dd4bf586011595545e2ab97db0fed522e281801729e947562818ac523aa10e460a51d5880a475249dcc1b2f8e307a281d48b0a0624ec1f28a912916140c1ef83e50ee2254c484879906921f8c54c8ac50b9617545648ac12ad2193c9ee8acb0c024bec2a69516aad3484ca8bd62d158d522ea8b895123c2254c48480170f320d243f18ad32f922efc67c87750b9a344ca458d1d0c024bec2a68d072c5a175c66c5497850a090aa45ccf90eea1e6411193dd276a193c25292130f761ee4683839d0b4658b4a459496aa2f101461191d515a530a68f09291185152c6376871aa95f1fa4303870b2459500637f9760a7d71cf4273864f295d135e38d972709ad47ae4418234a3ab25448f083c299c7082430a4c29a802170a4acc3e50a0524ee1f18502925b1f8c37d827d123122d63bb95688e97085cb1f4699880a0d243f183c91276171c458869912591d263b994b08d971f94bef469b80a2051497b45478e22151a2bdc74b23c61d222a9c2830e0a0cac1844551a5b2256445a88250aaa1784401869b0b850a06382830a802f0a0400b83d919f2140e3cc877124c910b632b894485030a041ec827b29561bb4216801719e910b62818281802e10b41404547819a0c2a140c01705021ddc60a450385021dcc3b78799002e0f64afb88b3111209eca5586f90de61ba41a484050a0633c46798cdd0ce214ec8f542818502005c40d8c1507ea2ec41ec801704f652ac3768cf4885b0fd45d8428187b21e6420283490ea25284484889f113a517400b839f2ad20d941b187bd072e0e5412a810702aa125c2bd81f30b5623bc473888310aa08d409e86f32f4d005e61483d90eea5f9c20287990692286c50f87512942140cb8885530aa224246118ce3085a34ac37694f32f8e52ac4aa8d1d050209fc489801727b910b661483d90eea5f9c3cc834928ba2f9c38284050ea2153c68987e90a9a341cb888c2329422314b168cd919c61b64141832b085a347492e86cb26c6193c1018d250e7a0b2c3038547011a4752671c3bd07f530a6614881b0eea0f64202879906921d44b88854f1832343c1fa86ed2f8a2ed2614d3eb1852206c3ba83d9080a1e641a48ce30dda1d44b8894ab0a9e306413d83f51769338e6728d0f0a9e5cd2614c3d918520fd43c587e50eea10143cc83490ea2152c2a68ce30df2218c93b4c2990360f64202879906925c44a8b8c28a7d713043ba83d9080a1e641a487510a96171a671cbaf13da27bc66f827b2956171c37986b5098e13149f58ce2afd71dd43cc83490fc6227497d97750a9e2b22bf4cac72eea305a9ffcc191836153c9ff57ad8bd633f2614d4f324ee1be46145735ae6a1be42f297acafcf1e6493257e18df217ac40157758eea0d24bba4bf18df62fc2932c349080a140c3f892652fc136f6141830a978f36f4bc38b94966b2f1cbc38b34854f0a9c15b86bc97e31be45f848358c0620d499c57e58cf21ec437f846f0c894fae9d293eaa39b1bec8e65787881e5e1abf1cff5034640c2b99c7b90e36168cb99444b8dba4a342258032a9670a1ca5957cd8aae1fa43d897dd2f9a165a05dc0bb0be23f2a225c44b09cd1b4e13c83150da5503e1cf940ead331e34b4c57e18a064e52932c9410d3a47dc932488b8cae08c444557df8e224fd2beec60727d55276385949cafb71d4c2cd5775873e04841ee8364a8eb0d241e443a18eea5dd200bc64f002e51d43dc871b0e3a0e8c1d0961eafb31dd422094a2afaf1ac41855787a7c617bc4729786afab22741b157d38dfe5e3abe8c271249551fe1a58383021e51fabe7c40d2ef15f361a6847523f14fae2ab93eaaf9712ecb0e87590b8d5c461cf840506921e4c3f194a10e8e5c42be4c3e12bed5f1e2b294f2af8b09eca5557bb805a06329f1c5ef27c54e5e257871b272e13f22c3c5572f7507963cc85a52d1a0e342c341e383c6016c0f257538c065d4a152c20305495d4e32b9752a5f3195c49292f926715316a4994c4af8705b40a657c18ac64bea37ec27d0df95efe9068308af7b15a4a51c65f294651eab61c7e304f612bcb6153638eea4d8abddc7b108ee52d431e85a08d3f17a434f56dd84d209228ffc2310c691a7e20183490fc6153cb6e85c30d461a7c8ff83c8adbb100c1a496dcaf731e4c95a51f3a3e622b2bdbc6ed11595ed6af58194af670f641e256cb87c209ec36396caaf630ffca7957538eea1534ba957afa3c653caad3c08b2b4d5eb64a88802af5716942a6877511c62424bd58574a8bb101c37d827d28b95eaeb939212af5357ac0c657a78812) (ReplayFast.packedGroup 6 0x15943ff85d512aa254c48589091502238456097732ad22a4c32786530cca24b405c8acc8acb102454043bf87ca12d4c10981923ba0efc2048b5d0aca5ee28eec4b530421e4cc0c87ff17922b3a25ad81930421e4c8ee84b5286a0f9400b8aa4acc70f9456244b5896a3262a1ad33312824744b3187fea3bb1e2cc1084b5197224fe00b8c70896b1e2c67c8b530f16604c49f8951104612d4671c5db158924fea018c48896b60643ad933307b224fc25a8cca927f0ffc208936517b112d63ac84bb3032608499983d90f261d5c3aa8ac507da068c5d891df050e1b9466e940b038a33d44008bd888531e2c67c42e78f265ee4a1a8748817309f420898210f2660641ab876f0ea61bfc98b8645045e11648ee893f05ce02e405b83251126223c43984b5002a10a46714b0f8f3a2c3a932c3e324c960c60c89487050e0b32c17c5d915a160ae2b89030a9ef1c04a7b58278eb21d4c2d0565990ea22a25c9c65117254ad6b2c92b4b0471e7c62a5821b056609c2e598230f0e608296bc27b07c64b5ac16c651128960863ac9820b0571e1c3c58d2eb0471e2c3c38d2f3046609ac14c1010a91609e3c38cf6b0471e1cc1158258eb2477ac11c5d50bb22b92bedd39d2fb560869ce8d10b03f1e7c9325819b0321e34678581d8eb24e72c0dc49f04de1a42980c70926015b960a0821d2dc94b3e1e992cf059e085c9475819b03217643c68acab0331e343c58d1c9b571be42f287fa979325544a9890b12120e824ccc6c10cbe36aa4cbcbc9174e26645e189972c5a250c59a544f8f26513cbdc4bf38dde1bc45f9526ba4d649da6d5c71d2d52248c2b689090e91369e688865f1a15367e6d08dab0ca6369a61bcd9f186d605e67a8cf10cbe33dac0ac8e1302733e456295f78ba633ba470c8e12bed60463ac87530b8e1ac44054dd18cae19446e8580faf4a5ee21d0c793074160363868512b017127423e580981220632c03c7ab0fb5601607e833ea8c712a4a31580389825db2c00c0cd255a47ec29c847cafff1e4c3fd57fd85125be2bfdc3430f0624aabfcc599039a1452bfbc55b03295fd6014802d03290ba613281fb05d2090a977d213286a22b23d3c7a71015234612792ee90b3216443f88d0afe7021c05e57f1857257eabf7c14f02921eac08b57dd8b1e1452788c0f9067d388636b85410e79387678881a71fe12266bee8d3319f622646e98e1d2f96336a70ec5d715a9374e56a8dd319f5226667d8ad51132374e2e68d14913333ec56a97272fba34cc1ec8cfb2eca32a41f88c250eea2b546e9834327e2226409087b3076630c470e8e2129261534b168d08afd301dc09857e18462349abefc09d17815f76bc98ad4afab5f544a3408f816255dc059808f0a315e4e2ec8cfaa7d713acafd93eaaecb005c1528cfaaeb71ec4b765711ae221fc2baac1072a895d4e93a94db0c8d15ee204857aae8b1b34bc952af8fd64abab96c4912e5948b63f4922cadf31fa4b7c522b8fd248aaa23c53b288d57fe07095fe828701a40a154018daa5002b87c79d2fc150163f497dc8c6f1e6c31b53f58fca4fd292ec77f24b90da6366940483f307e41b4546ba44a020c0278514a5131fac94453798ee64de2a34c0790d215136bb880f303b51efe44e890906c65d6c3df5347a68e3ff40d38f1a9ba70e7c6124b118f5a5d5247ac8f511f64bec96c86a18d420f1a56dc5350a25226e44d85d90baa2b6a44dcb110bae352a34ac69528d10a96b87889b289a1694152880f28d6176454c8dd32fd551ae15297e8a89b2b1c2ec97de91370a94b87801715aa342461285a51135374e1cf97452ba90a9600b82a52fb65c9c56a4db78b9a175c66748e18bb2172c56446999b6e173458842a5ae1e005c3cc83490fc60a942e585d9158e2b544b6896b159216943f384bb2ca65fac9ce9753289a1d643b3855f159a2b2c38386dd0d321af4af583e300660a1454842a5ae1e005c3cc834928d6374c15246998e0e181c2a687e92ca6171c5b2876b0abe57ac1ff80330d32086c1ce88e09ba712ec3f487e32fde203cbf385a5143a2884ba9944d273a349468e87670abe1c1c5b286dd0d7a57ac1ff82771ba60f24327976511610a96a35970f0eea005c3cc834915aa342469985a50f1610e4b0e86e117825bc41ec881b086e34b4a5186c71a3e09ec9ce876b078e22cc458888912125eacb46811f034e0e741528380a8d751ac40795f7abee344abf7d7df1a115d8603f9760ad230504b4857ed87be2a62bf5c815159d5fa6569889b18455f9e40788151a555f7e4078d06ae6b2054681570fae1e5cd492f84bb2fb7203cbe7d7cf0bb2175456057cf99b2175c56957c78db65b42bdec0730086010403883b906f55e9ea728644aeeb19c4312576d819a47eabb0c0770a915cd6b87801715aa58b4b93c5d719b55c469699320ae1f5c3ca358ac90bb2203c689570f8b9651ac40795f78b9a2b4a44dc7750f320e7cbba889b0f7951ae00b8d15002e173456a544d8eea5ef496d4b95972a195c5cb53ff873e2f2a990c34926414b6e300944d0e914ac6083946aa3ab09f41e0493b8d8a4ac234cc7752ed9005e34c881b1276475400b840529e6343c2e68acea3ab005c202879924ee1a7449d87752bee1a6400b84050f3249dc37c94f312b3206c672493b8d32005c20294f30d3f206c67a469992b2))))) (q (q (q (ReplayFast.packedGroup 6 0x17c4c128d350bb62baa1d1c78b19f20e6c05c8cef0bca17a466e8b532d4e173c665439b8eb24e741c4cce319950de632f96ea86eb0dd45bc85e116ed0dd62f485ef1b1102e625a80b90eb24e741b8c78b30250b96b538bd881731d543ac84b5273a176405c85cb155102e6c109819076a1d6425a939d05ca1d54c1087930b961dbcc0c83890ea602e43fd89531a1a343cbe98cfc81731d6405c84b5273a1d542e586f90df60de2172c2e506ea0dc41ce80b90eb212d49ce9821002e1d543c985cb0ede0e8c3de893523a24a8c1cd43a38f1a1d643a985a30ada15bc2cb94e520990e6e64e969717b90b9605c8759096a4e74c1087550f26172c172893523a21fec95186f906f33384b538bdc85cb1d6425a939d30421d543c985cb0ede60641c486c90f1a1d4c3c387b90f7a193c172843729ca609c09b83790df6103495195d312aa254c1ec890b11c6227c30a820306f6047c2ba874f073608bc3258d0c86f33434a4e8bdc85cb60841d198190cca198c32782e7017212d426481ad11ba183c172912306f215cc82b42e5807a12d43b7981930421d541c487930b961d6405c939d14060e8c26481ad0c021d4c2d885b50a6203644cb89750a3e0384076856909d20b9401f8976932f036401e84b50ede6064c10875507121e4c2e5875901724e7450183a3035a18043a981dd2ab603742b485731dd20b944bbcd0d1a1e28145ee9317047e020a172c7df081a4a8c1728953070e4bea298c82d10d2236c0f3853112eb17d42fc910291bb47042fc85f521f246f407588dd0a611e1ec10875530321b243c9878d0f0e1dbc3ac87530b46165ca7289750f6e15b430891c5120a4adc8e8913d07161ffa4bad82130321dbc3dd917d0ae2183c816837922351d563c58cf911c2607425a4565802e315a25ac78b096a315c25a85650baa31122b2cc49096b1d542b284b515fd1d56c1084b5002e02e40c38c988b0f176c55d4565885212d63c584b50aca33642e48d128acb12d4c1080170f16329c0c380b8896b608405c84b50baa061c00b8c94896b172c56e42e9995e079600b8c60817312d40f280b90f160ba42eb8abf0f16608425a81e530320ed417485d71652110426487f90f1a2c5c4ba8a8d156225dc20794032f0e255444d890b24be4d8c92e96a3251e2c9432791a92d92108a174c2e9096a1e2c2e088e085d36064c1084b5076a079405c878b0b0e0ba46618b4d188632b4b16978719810ed65e497b885d30794c1084b50f266064300878b0ede159436682e916d2353c62f8a39146e103ca01978712aa254c6a5890b1212497cba184ad251e193c32983b51aba5b245f642e9b0321b3414881e5304212d43c9878d0f161dbc3ab87550ea61b5c2a0899718fe2e24a01895512a6242c48497430c9e194c6e286ff262e388432282e929ca1af427484bd29b1265ec1084b50a821b5cc0c86cd052207943c9878b0ede1d643ab91df2c5a12ec95784e717e210dc3fd895512164facb8086ff0ca62f1c6454587972e314c6e38d612f0e58b46df456583ca608425a878b1a2615941f78bc3174e58b459a45658ff260843c5875b0eae593c2b2842307a61c149158a39168e2f0a2b2d16529aa265a0f2d821096a60643b781e507131b243c98653259625544a9890b12125d0a0f2d821096a17542ec858703ca2b845558a8b2c5a5e1c58541e58b0e6064c10879303ca1ffc4a8882326660f6425a8953179217642ea80b90aca60843c987ff12a6242447284b530321dbc5e485d90fbe18043a983888b0f161c169981930421e4c0f287ff12a2208c99983d90ede12d436489551216254c48497430c9e2f242ec85d50b9602e43fc875b0ea62c5464e8d0f199e108c37f93171c420ba41eb4587896a07942ec8acd303260843c987ff12a2208c99983d90ede12d436489551216254c48497430c9e23945e485d90baa172c05c87df0c021d4c50f8587071315dc2a693e12d1a0e247324a1f8eb61d4c64e8d0f17ba333c37f93171c420bbc9b245878bb217542b2c75b143e15920f2c4b530421e4c2e5875903ca254c3fd85d90df22a042078c4d23be311a0f2c4b53042172cc0c87530b0e17542ec8bc903ca36a253fc411081a29fa0f2c1e51506103c626962d15412a0e544962d1505079648488e51cca103c5aa854d03c9399662986ff2f1e2a9a2c3c4b530421e4c2e587530ff61ba437c8da92f1e3994a018b5716aa161c5a84e65989a312c2c38c469b532d6c2078c50968f1b649674a1fb0421e2c3a98a1f1946325437f962d2f1e326a50fcacf12d625b4be786ff2cb515962b28c9b2c5a32522b2c3d70d76497c56340b9b0421e4cc0c801701721594999894123a239943ff45658172608400b83bd096a1fe4c0c878d0f0e1e2c3a98565143e2314484841f168e15ec63f8da918f6169490982e70ca6314cbe98c8a9b5358b462f844124ba4d8c40f91a90c9e322c37f97a6943f15944a994128b531304a2343bf802e2ac205cc0b9077e0f8ca50456588122d821dfc78b01722efc1f08ad28173608425a98190f160d5c3b780b9077e005c3c98b611436287c695840905ce22dcb228da90b4e16a407694f0877f1e2c05c8b610812608425a879315a61d643ab88e12f9e068cbb991df17ce071467440b98522608425a8793303218043c587570d92172c1f283bf0e2a) (ReplayFast.packedGroup 6 0xd0c68f88dd178226dc3c088171bb234b4a508e6d06d21f4c4828e6b1066158c67d4c3b8c0e182c13482468cab39ccb8092a70caa3a7a4dbcc252a46347a32acd7b0ed21d5c32a8e33136e0dfc61ac1d527bd26de70c8c248cab38646bd8e8f0ed21814303860b0eae01241c781591ce2091c12582ff2416483412682691c0e39fc1be8ea501be26dc61a8c3b0caa4c2a70ccd7b0c0e182c1ab8e191ce2091c906807d026a387a70ccd7b1d1e0d5c302860b071e38cc08a95d100fa05a41148e18aba307540a452a7a54e57445078c2517820f9c56a55d1984a34cc1f58ad4a54f5c047398d7b0d6e1da430286a90c161d5c1be837f04062fa468f92a70c9e2e245078d330d925744b2b82cd0d2e23141898d2d124658fe375871ca54f35ec3b4875706fe1d7446e8d7b0eae558c3ed4e2f9c5e39043188e389ce7181c30582d304964a9c20e965b1ce5543e2fc87daa54f181c30582d30496289c511963f2cc6108c7394d7baa1e4a9c3ae87670c0a58dca8d94e500fe020425083b9103a59b47658ebf1d8a5ce42cb8ecd0afa13d46bd57398d5e1ad4289572b80fe02041d8549da93a34b2b7ed6fd1cad5c063038d26adfb39143188e60add701fca8d56c98922125c75956b782f61f5c1dc54dd8c0e182ca6e56a388f63abab48cdf11bee15c46ef52a7a54e36c640e88dc997732ec63997651b6159b6a508d2caa8309c4b3752a79a5a5284953551daa3a385a953d50f1d6e33eca8792a72afa15cc71552a7aa1e550440f87d71d964a9c2b88e2aaa831aa4aa05533aa663982b31c17f03064a0246ec8dd1a61596eb1f8be8aa1f1f54a87564f8616108ab1fd7e118b137be3028607095237ba9b9c16d00364dcab18cca908023162b11c273178d50d6302860b2869581e6f884d31d6157965118a2715aa17e4a818e60aba3289ca8055bf84d20912ad0c8c5128e4762ab4c07300de0cd2aadc6070c12164423e4e639cc6183c73a555382d607baa99d5331c8530ee3028607186a194461d4d838dd61bbc6c15523840e2f02a63c6050c0e01ec03c868aa96f1ad43b38cfb0b8e5caaa50c6050c0e347c3288d26a93b2fa418a8bc0a8b71d7435a86a90eae1f6c2dd85f52a36139c6998cdb0baa33eaa29c75d0ece17e42cb54478c0a182c159943584d6089a9f5c6b50c0a1aa430484a109d611529e4c4f101a94eae08a9552a71f1644289538386860e529b1c4a9178d4ca625884b319914c7607e96c08c6f4b2c4878636925f194449752d797ba0c545da52d38d4e581a4afc3e907da257a342c6df0ce65822252c4a52ba11a0e341868501054b3e3a9875923814ade35395a0a52714cc28a52698f5e155c8e0469d89821a7292ec6f92ffd493e38387ad2e394716884863121fd465eb2991f8a2470fac5d34dbf9b7e328c8cb8d2d030e448a8cbcd2d232e47128eec6df043258fa8e2c18716b9470602880550b41465e92f85f1098233928bec343073e159a89ec77b2729448e68185ef16b93ba637292be9ccb1154a7285332d9e55dc28a4dc78d9610726dfc80f1b7d37163af91de9b7f34ac5678da98bb233d26b0d2810fd202e43b6855d296e00ca0e2c411038927ce4f989f70105353e27c94529a97126c92785490a0a1af2671c0552b7d330e37187f695bb0f849d548cfa4ae1662060c065105a233c42280c108c11bde10b8adc85c71bdc1714cc187c609ec2038cad8df625322a8c79d0aa130a629c85fc900706647a1469d8e1a14721e4c5e10aaa154461483c912a21a744014cab8aaa5ada645c4b72e5131a624d847c8deb1e8437a4c6581721fa435a84c72e7131862a6879d0ea1317e36892d68197130c065851c98871804bc64bf18c021b249499332904f209c1e34bc78c0e1814346494d929a2f1c3a2945a978f49dc39f894c97871014a634ba78d861fc2171c401264208c498e82e2972f02e40a0824304ce0df25c4c26f044d2de67e090e1035e42325a6c0b907060dfc13693c68deb1bd49344b478fea4f2438e4b358f0604841b34b2588164ca258bc08b0065287e1f78a1e8e9f1fa4b7e46938e9e1d0c34e8693104e0f0258ac09103b52c2e05c804300820e0229bc5372a452bfe05c807300860104038966c95c302e41be962307052b7610d92490c9a606c3234a1f81720d2cbc08a1e8ac312ec2b04adb8f5a1c1c58896910c8d2aa696991d4951b40dc2b99196951732841528c5095130a9464b478b896e2b6a1b8c65f0ca6348205cc0b906e21e2c3ac97db11c12a1e5438c5295072a0c64d4a87854a328a541c2a51895247e65382a518ad10fe21f86630c211bf6b31938e88534b4c999439b8c021bf448f837886e310a41cd837086f31bbc1bc46978db21a5a37ec7e30df928e636b85410976139a51bc2a518d1287e9679164940b1aec2734a038eb21d4c2da81450b35265e3cb938292ef0724af240b98172608446ec89918b11e361528c448b0f103c62b45318f26161a05cc78b017214c43ac939d2f9d1e1e00b8c468747101c1d14755881e3132332cc65002e32c230ac0171799161eb1887488ad3172c2ec8b088a6302e43c588e0896b4a8c62643a3881a30fa05cc37108520e8c05c8bd930321d6425a92a3189112d6364860112aa171c0c384ad097624b42c38caa817310a43ac939d01722d9c2ed8a86817302e43ac939d0852)) (q (ReplayFast.packedGroup 6 0x1ec06c80f101ea3954758815d105626de24993711d661f64ac2493d85a60c8c75389b704e2510c73a80390c0e204449e8e732d6e0cf475b8eb301b2058432e49b785a60754211432382da39d419182d3136e0b647048e8301e639ac1e0827105a60ffcb6083b122ca0e8a735c2711d1a204419e43239cea22447358e8304a23a7475880ed06463a7e30286070e2a1c6475b87d50d0d3a7673a8e6b1d06094402580390c0e484475b8e711d3a20ac0748e989d3b057474cc5fb1ca939ae1ff875d0d5e39ac40583c09d1f05344154e6b84e20ffc0b68e75009621f401c8607127a39cc75b83b12d6e09547598161105603647318eb10e76550419e8e6b22ca3abc3188239080a3282735c6b70c0e182424d801b08f658d40a44e6381d6039c0708e551be238240e692149c0f074c9bb414d84a20954741814d1d6d37662bb86070c1215fc2c18eb330163aba4cdc99b1c1230760798bcb85ea55e2538d2271ca9266e0de8eb48cbb012c12a882a829b181430387d52a9100167128e6b1cea1da43038757073a001471782311cd20e041af8a9a810b001407e8085071e38dc0b5865d03dd02160a68c831d6e1edc042465d839e073475389b71c1105360a6839d0eba1d5ca878c548cab0e9cb2c8208829b03f400282d304e604c639b833c800b00140b181671caa02162fc8eb2800b04c475b814d0caa181430380851c6e266c06c865d1caa05c46278c510ca61944002873b18a5266e0a68bcb04a6012c302860b021a50c4a988df106ae00dcab3410d809639a49cc81f326d90216028865500820434940814d179608bc35786b727be0754042899b06222f324cdc089039a37c40718e54810b4f7c0d6805100820434940808504a63a04753822f00961abc35b8e09062229c44cd93d2829b19541c7838b1c6e30d475341318caa1d743b386050c0e55241398c830e6e1f4c34594fd298e3acc254849f02ce00141c78e37021a165c0a640059d620e743b486050c161d5c0988357000a039c0708df11c1250c4331837c9797181430384831bb23adc9b885f52d9119561ce8e2f1c0e0e3c71b8e730ca9234606e80e31c1237c40ec82f50112036406746559cc639541ce8e2f1c0e0e2c7538e251cd20d7c3b487570702057c74c8253009618143038bcb1836307417a8e0901ba4ae446888a905220eac32a8e798ca63ada739c6050c0e120c7388dd91d6d39c624196c9091639b6aad8eae9cc70e747178e0707163a9c1c78e3701fa34fa717c7690eae511c1bf95309c0f38940af82531cd207cc1af823310f6228c1d2413184a654c473481f3046621ec4518e071caa04c47178e2502be0e92717d1fd2a6239a47038e550262094c0f9823310f6228c71b8159074904c61af813102e23892703ceb101d6058c73481f32732094c02586050c0e08cc43d8829090637649b8413186ae54c4734835f1c4a07cc07e81ef23fa04c40d68e37020a0e3c0ac8ce32e2e04ea641c7b30c0a181caa440059d62094c02583a7114622a443d8233000a07cc95c8e6926e2121c021826b244a3aba447c2b9066d21fe04494d88cbb381c1c7825300960e941d4887f1cd24e640f9835b04663a8443d8883111e197406e80e301d238246f88e830cc70224055465d8f6618143038831090638bc75b865d0cc6320a717c6050c0e1a1cb11871506463a0a703c38f1146215443d8ce3002604ec702c1b31d6921fe1c782530096181430583a507520d5ca98822b2a423a0c1488eb701d20c7c449887f19c608e4002865d1059376613987370d1535eea2394351d420a440cf809e9a8710cc7574ce384a60e3c1194c73880a2f4a4dbc6070c160b4c17089b694e3181c30580bd2af60b4c4dbc24b1ce9241e06e80e91c091e8e503836913211e063298d4287830f04a5b8d328ac71c7493e8ba687831e041e0856307e232a21e0c3c107fe1adc3b483d719511e062b183c118b2100450783ff1af61abc35b87690c0a181c3ab8d271a3e2fa45e088dd0f461b3413d88171a5a5a0ca5086eb06fa0f6448388b31222244c96845638ac631621e0c3c118b11a4e2ec8c728cab1cdc3c043c191ba39cc5f48e071bb219541e08a2314e2181c69386051a3e34cc3648e6b288e0c4c1ec8d7b0eba1da43ab93331292244c3498d2d0e6e0cac196832f0fb626dc73881752c6e4f7c6718e632a220e3c71749b79af61da430287571d3a39b473c89b7071e0e049ef8e408d27181c69394a12c7d0f063038d270f46181468f8dd91a661de436487dd1c0e0c4c32a83d90bfe32a41a493331292251c4a0891325f647dc34983c104f62f041958d2d29421c72738c38107f939ae303860b1c3309941234a71acc6014c35786b7082629c4b314e079c32376435786b71c0e0c2c61d8e9f11b9381e70c8e8f1cd6381c7384e9f9af6516a747ce191cd639c41e586549d03010430586090122043c0194e7f87960fe2738c6af0d6e0c2461d8eac9cd72374a50881d1a5938ce2d9814e9c3339cc5f44dd98caa283c2b183f11bb2386420e949d066e3a0270cc8dd1bb219542b183f1141e0f646bd875d0c0a181c3ab8d271a3e2f046548d2d0f46194413d8349078222cc4889283045e38643c095e50fb5386635786b706120c2c703c1d7083d376640b88dc8f03531c8c445638c0e349c3d18c250c16283c302822b0bfe) (q (ReplayFast.packedGroup 6 0x4946f8803f011650c4bf88e691d420e0c1b0829d1caa05740918105020e4a040288e36824b016401388370296049470480870a5e027a092c125004e21340278091064639540ae8123020a041c9408e37029301c40e981488297049402c8101004e21343ae876700b6038c06d81231caa3824082810702ee07240488e3701a2052c2fb850b0b2d049602c8101024a038c06d8e5526463822092c3572a6a39a402c8def1d6e096c01388370b6e027c0068eb5024a4b043eb83572a6a39a402c8def1d6e096c0868eb32d9205842b79544824b0434013884d0072054c0bd816d02ee049475996c91c6e39546ec81b30cc75cf447645b780b214be14881d0853b05dc9b741d184e2040439d833e821b012ca6e8e7480b3043474194dd1cea00e4025802710e202dc12881d11caa05747588059053a3a9c2db82db1c120b4c74f882d11b6075c06b84f10a5d16de7588e9f00b24c2a14ec25100960b6474f930a814b134c05241d1853a043474194dd1cea074475382d90d5e1adc18486b50d52139c5498465834e521c6f8429d821a3a0ca6e8e7503a23a9c16c86af0d6e0c2407881ed1c123ac435786b51d6a14640e084f9167507460e8811301ee069c6f841d182ee0434741802710e2537473a80b7106e0a746f880f71d0639d475886af0d6a1adc0f781d11c120c2c75a851905b613e454a446381ee044a14ec29d013e021c70481cb01e2489a14ec6050c160a4414c94551cd1043614e8e5501fa044c0864335ac222112089c1772de5043614e8e55021a38240898df1010e009c43894dd1cea02dc41b86af0d6e0c4498e8291034e027a14ec10d1c12044c6f88087004e21c4a6e8e75016e012c02c8837007205746bd81991cd2093c416886903c206d475381ad13364dd471b4113afe2182c30294311cd2537473a802710e23a84a7f82912bf50436013887129ba39d405b884d009e118c73483231caa0574086803f01124a0408286631d420d840cd8122821b00e4a6e8e75004e21c405b84631cd2093c02c804b064639540ae882d10d207cc6f88199053a3a840868291141e08241ab83f907963a9c75a81b903c10436734824f01e609c419a942b067e0b4c753810d072638dc0b68e8d10220f04207811288c7013c13880270c0a182c0219535044e50c41b68357052237c475081a5107205549d58e36864707240a6429d853a53fa0a6c177240902de75886050c1603b407080e71d0638246f88663286221fc7508e69052253fa02cc4830b6d009ea6e8857023e00e473a804b004e38dc0aa814d108620ac02c8eb101ce1d8c6f84059864639d40138e3702aa053401c804b10ae210c41580d9020e016416980d910ae2324253849b09523acc7578eb72a96160431881ad016e11949e48e08864739d40138e3702aa053401c804b10ae210c41580d9023e0c8c6f8876308c63ac23b1c7690c0a182c07680e101d63a0c7048e5504e250c433181772435118e42b8027108638dc73a887d11920164253849b09523acc7578eb70b02073e8598631002a118a02cce75004e38dc0aa814d0072012c42b88431056041c3ae87690ec6181c3ab81cf1d66549c2198eaf00b2552c1c981ad1d4e266c74180e914e1073e73a80271c6e05540a680390096215c421882b039e041c0aa8931027e0e4c753899b1d0603a42fb8e54908738dc3038609090616dc34187d91d6e122c757847b08fa142c2bb8eb51c1206f449847d984ea1f649b1468389061d743b487630c0e1d5c4218eb2864739d40138e3702aa053402580390d060c8a421c4892a4e350a341c84300f6036441585b701ea03fc7048e55035e5fca2dbc6050c0e26dc7584323804e38dc0aa810710ae0c8c0d68eb5036629c2191c13d039f376475a4027908605b41918ea7127a30cc7418e33039e37c42db8e0903b20bd406780270291073e42183231d4e24f46198e83039e120c03a8e3304e205b474680511cea012c43e811f00721da4302860b286239a490d81f3049e243411a86831d6e18c4757849d09363acc75881611cc620aa2dbc84306463a9c49e8c331d06073c241816d1d1a39d4025803901b65fcc0d6814f0b6e3acc0b08e8e839f38cc138816d00a24dcc04181ad039e076401f8e551c1237c446897f29c67181c304807b01e6040407c8e091d6237c4a3284f109ee5a8a619c3231d4e05b473a804b00721abc35b86070c120c4c1288c33061607640a78149004e38cc735807b019203c407a847b1caa3ac4757815d2a7139ae0b683231d4e1adc357831318660c2c0ec814f0292009c7198e7504a2012c01c86050c0e39ac72a815d1056120c7388e9d1ce539ae0b683231d4e1adc357831318660c2c0ec8149004e03440a78e331cea094402580390eba39ac759926302c2142c41584931d6139ae35786b50bee4e3a719c75d01b203b407480d11d62395428585f724c530ce1918ea71866036407280e901be37c472a8e090112073c0674c339cea09441918ea702da012c01c8e6b18663a74415815d02c2395475981cf1c653a7673887d51d6d30ce1918ea71cea012c01c86050c0e30cc41584831ce239ceac28eb6986705b40ae8c331ca939ae0b68079077239d401c87d51d6e39c432e81610fae3aca49ec3231d4e05b473a804b0072181430382d3127a3a0c12882db1c1207640a48027019e) (ReplayFast.packedGroup 6 0x12a419145698ad204f209dd719027515a642d88cb08bd078e0748569120e013c41080eb1d0e1adc3b181e290430674a808e1a8ec706cc74541e38d6e013c01f80892502041474581e310ca2154a9685770b06004c74246b7829238c2050c48725710016002963701411a66302860b1cde50c498d46838d061814305943129ba39ba341d4dd2635028600295370141198e0ce8e288bff18143038d8d1b1654a46c88651103a363a2dbc6050c0e197c32b8a64814302840ee85fc8b3b124c29592eb0b5507a60f4858babde0c7a2b4c0e901c637aa297c581105d078676595571d7d028600281e1014203c4b7592448143001405081e12bc23aa46fe86af0c0a17ec2fc8e0d1c1e384c6eb856f29ca382ca298b26899715a434c41e1800a54dc0f041239c9e390c0948e4503e6041404480ef1c2e1adc3b487571c5a0e4cbf88e4d1c960e0c1eb884b10de0d84a7f812307c2301a232c2752495042e285925681430014303810b09e2495ca8d84a1014110fe76284f71d7d0b760aa92b0824b37cc27d8df88217042c16e812485ab1abc35a8518824b0014a9b800505aa049400242d5816a1abc35a82d50a2e3afc3028607087d0b7608580b5000a1abc35a86050c0e116416e81252a6e145c762843f95e62bc4328865315ea207457b43a781fe07ba191c6050c0e1ce496f42dd82161ad422c86af016a147c28b8ac285ab1abc35a86070a32495a14ecd6f0b9a3592085c0b5000a1abc35a860702160a7404595b90a32495c050875d053a05243b38607000a1abc35a80b5011656e428c92570b42577450782d50c0e001492b963704190b5635786b5016a14643b385c71ade174c6bc429d800a4faca8d40a181423b0c27b8ebc841b38fc106857d0afe38e2106cebb0b0638f209fc16b2b3d042e08580051c2e04fc0f0d6d72a3505260288115029504fe30286090942114427081a71bc5049630286092b59042e002810f2a3601fc09740a189f213ec75c400581420014ab18e2482131274aad40a1800a38940878eb3000a38947338e37014204bca9380131d5e16040b98e93021643b472a8e050d06056c02480270212382457e897101ba198a050ceb3000a38947338e3702b61ad43548eb109ce049472a8e0501d6043c013810928ee38240f08df12c0e02844334125800a5784712411f8eba1d9c02880550b39043602793e68213001471281a303423a846f8957d2a023a4c02880531c6e39d41c789c0816f0ea404fc881115102160d0815703c1009e0278e808027181c3048c68800b004c0028027033a3952013c0271be203dc00980050d6a1aa42fd84e708c9009e00981a70009004e0138e93023e097412c8e831c5e39a2002c1091d62009c749815f000a38dc08380851be2027c091884f002621d405b409f804e3a4c302860b06ae0d7c1ae8e691d420afc1154085800a38dc083804902123ac40138e9302be047c01c8ddb0d5e1814354860b01ce004c091835706be0d747348e2f070a54841158e831cea3adc9b8873d0522283c1c7871923ea32141908c8d09960b7416a8bf08027041c0248eb1004e3a4c0af80390c0e1824425884f10aa4ae42419371090e3abc23e8577027e0e3c61d8e74800b042475880271d26057c08f80390ed2181c3ab8051021a0494454884f010a05247048047105621c404f8e6907020d7c091810500260824106814b1be20a647418a9b000a0e9c6418e788297182c304803f162d027e0848eb1010a00e408680271d26057c0a48e09008e20ac41b8125109e014408f86af0d6e1814354860b0c12010c7178e8302960d5c0918105001a00cc0458df1013e0a445c492491d6e1cf473a830b0e320b6c54b414b804e047c7178e83008e3a4c0af80390c0a182c1c29521045639d475b829112c5052602881491cd2010c9d54149824a213c0a48e8302123ac4042810d00a2009c749815f00720d7c091800900264eac415803f10e237c414c8208829301440138e9302be047c7178e6906be048c0828149275502160138e9301b203b407080e701d63a0c7048df11caa021404481cd1cea0bc4067412582123ac443a8125016f03b407080b71d06382473a812984ca0bc4410412580720424758810d004e3a4c0af92b9009639d40138e930c0a04941c28e6906be2582092c11f0ed2181c3ab920d070104362418493090e39b475941099d32009c749815f023e042407480e301ba3a0c6f88e091c5e00fcbf8804f2756387c75a8e371bb206cc958410b8c0a181c126826104ba3adc741873909521a2a084c0271d26057c0f480271d26376c2ff886910d622540868e6902160d5c084410b804e3a4c08f8e2f1d0609740af80390c0a181c30586092a4208ac1c282291d6e0a4473a80810b160c7c75782db08f6142c7044109804e3a4c08f85ff1bb604347348e2f1d06097443488a710ce21340af8039024604a41d583a50012041c08581090f321dd44168e371256169c73889370f71043643488a710ce21c4426815f007209641af958102460eac1d280090026042c08487990eea20b4104820d10661b34482843e80b313c422f4027804e3a0c0928e5501d206740ae810d00b200e430392110bea3adc759825f2d9215bcbaa882f2a8a38dc2bb81052f8504962fd8058804f0164013819d1d31009e013884d023e1da4302860b0eae)))) (q (q (ReplayFast.packedGroup 6 0x24244a4891310422254368880d142a1dc43c98043008a01cc03a8357017226044af885f0c4e1b5436e864f0d1e1eec3dc839d0b462c2c3b5803513be27944ed85a50dda1c6c4f08523296a277201ac167006a005c4e2895b139e169c376871d063a53c24afca4913960a944f14939904222543688a150ee2257a1c3c821112a1b444068a150ee21e4c3ef80410086180c4cd895512a625444888909104647643f883d9140e265449c87bb0f720e741bd89ab135e0e1cbe0499b904222543688a150ee2266c4afc7f107b25ef44108a150ee2225436887f100e201bc039807512bd266e4068821142a22543c987df128e266c4ca8a069337251c4848949122220344108a15253a1dc43c987bb12720e2c4de49958c06010c022864f0cae189431386d50172273c52889b307d245f24c9c6d50c4922564c89295141a0a0c4068821142a1dc401f8043008a1bb43618895059654fc18983d9174e2524489871d0c9e197c3128a06912b220441086e510b717544f44821943a2084038806f00e601d44f989e910b628042e6896a90b71b8401f8045097613b2410c85b1086281c50a8881088201cc03883b900de22544de82a510420a4419f8993073e26b44c089d6932700fc021804522323ce414c914690432034220803f00860a9441086ed2d52264418982830dc60b2a410c9e51042265244ad295132222044c989811129264e220807300e20ee44d68043008a081c88c8887873e26f242dca5714f61dd440687930fbe01c4020803f008a01cc4e98887130226d41db885b13263ce47768ded0ad615c4a62499394ae29ec443898110b601cc03883b7136a010402284d52632409a4c3c30d24b60c1a1b1c39f06860d8a4c0c34b15fd25c632b8a6292c71b5431449618c024bf249ec753101524de86a916d036641fa406c80d1026288a48ad0b7220a183c87b49078f0a4eca468c6e5059522a61f8932a914f1ebca28480d942a2034440889593ae0a944de488793a60a944f3488180e201bc039807513e52036038806f00e601d44f9880d10af17644b5480d90ae1c3c20a828b00e201bc039807525562d949048309143a01bc039880d07e60cfa410c3f3104121fe36486d11325216e4e989b5073e29ea42bc9d5113229f2426c3ef26550a863008915110e0a82425c47b0b41210e3c497c690430a0c371953e8fb3014c02786bb0d620c423b4c769130e17ac4c047698bde17c451f475784e21cdc3ea94390d211ade30795c72e5919fe079978a8a3703d428d458b8b16079a2b4c56d0885146e24d850b0a910c8e07a849b0a16559423d414b85b60c7a094c3470172563a091c7e50fd60fe2086c10d237a13dc8db410d89f613e48da40598b8e1442013c1e3004e38b402c8005086e1ad435485fb1c76038470084e7131d009e01385fb00b2036400284370d6a1aa42739486804f01640f18005086e1814303860b004e3964091814b021a014c02a8e0301be391ca1886b72a665bf4532412383c6009c72c80590c0a182c08781231c06037c72394310251048e00281e300b2009c72c810f1c2e15cc3b3810501b2521c264812300b61d7435a88391cae39742e385a10cfe160c2e98d888253001470b8573086e1814bf886b71c9654cc0d48b00804f01640f1805b00ba0364302860b004d048e02c81e300b6017406c86050c1604a472c802781c203b47018e47021a009ca188bcb024504a602c80d92bb6283c0f18005086e1da430287570646043c70b85730252369458281a91c960afca9987d907023b24617432383c6181c0a5810d00da014c02a8a791c065bf406f83231c8d04a60028e5b2a4e15b40098d930b02395a086c03f0c16182408641258ae2508a02cc05901ca036c07381e3000a10dc35a86a90c0e04942b4851b0bee004c7168e031c8e395c72e86b70252160c26a96fd09da352228dc0e703c6146a2b4c51b0eba1d9c2fb8e031072168228dc5f91cb104963ae87670b36016407280db000a049428d8821108608342b44843800a181c7078e890d6e04a41068e7709aa3522410c005086e17fe35a86a909d9146e092805901b6039c0f186af0d6a396470681c90a26146a2b4c4d50ada34e228dc0d92621049602c80db01ce00143038609002656ac71d8e0d1d823b14761857f004e389c2b885fe80b3078c6f180591be604946fa80e10a363772092c5f70249146e02c8df303c6378c2fc8005086e37e46f0875d0ece181c3048df70b3615fcad58dfb004e5a442ff4125aa4e004a02ccde10eba1d9c22c851b1bf216842c18ddf020e0014213845903c6378c02c81ad0ad204940e48ddc80b3078c6f185f90b060014213805b00be036421b96911bee2ddc2d581bd11ce377446380592621146e6f0884b0a3637d407080271bb9146e0138ddd01be37ac6fc86b71bf6377422c875d0d5e1ad43b386050c0e13ec2d0851d1ae235cc328873b1ae9078e02f80e301ba078c4108e9b1bba1adc0948dfb1bce20e46f986311086146c6f0484b8b0637e228dc005107237cc21380271bbe37e40d985830a3624c2421c0e31042078c74d86b71bf603746ee81291bce20e46f986311086013c9d54843800a1814303804314c6183c6f2456980b6017c2b448398a161d8a410c7670d52078cbf887570fee1ad42e3981487931e7c1a483c88ec7181c3048b848d6f) (ReplayFast.packedGroup 6 0x11401f89e301720fa499a8832808b00fc022806f276a281a037c03f00860114037885f140d01be4c8882110660f8c171883307c60e6401a801d00e6090c421892100de01c4200932125b2252c3f88771102229a2038c9cb0daa273a037c03f017209dc038806f00e601d438a86f1062a1c74366864f14de29a4b7083a0908720cc8f0882326421fc43b889d085c700fc2b380b90086011450386270daa19cc1718a0c904320cc01f8043008a1afc42f887e9023010c022803f0172189c327885f0daa20cc3a2877123aa34a445986731222273c99c8a728acf09dc2b38a228f4720445064567807e0d2c4098afe86cb3ecc8ab82e1225500fe13b8a23007e204c50a403f906600d44d1856706ca1e8c18983150d8626b43bb803f00862644163882107b21b7c3f88a07128e197c48488b513790d962b389ad06ca00d450e89a313ae26f4361883588024ff240bcfb705b644ba2b3c56714191e8e2b38a0d102620cc4d68035142a268c361877d006a007403986f1048626f41cf8799252e527c504864f2dc11b260da81bb20b915ae1af90ae8acf26b413b8a2300e601c440883bb006a01bc00e807510661f743be89a3142a205c32786c9140e159c4f98245141226f43ca8041008a0d0c1cf8835046244c42b590108d93285440b864f00e601d4306868d0d92275c39b872910422644ad087a2904300fc02193308d931eb436448179086281c4268035003a01cc40b88211411205e01a89a3003a01cc3158245102d213601a89a3003a01cc3d682451412205e4de839f102d1b263648035134653dc9fe4843808601144c9483386ca2872410c243262d204613b88111445205e118910a8cef15344b042e3806a268c4c8831505c50e6e360839a85c700d44d18a0913ae26f413e82e287430e844b8410d821a3f3c7e884f51f990e8632f865314e50d9613b880f14450a86381853b295109de1cc881707320d9433b83a1141a00d40378073067a1bec3fc87df007e010c13b899104f20c5415088a913ae26f420e97c5259a4442150c843140e00d40378073067a010c4d682070542443c1f3896a85430f643fa82a084ef0e641b28677006a01bc039833d0df600fc02186e32db24a1c16583d913ae09dca5589bc874328543c9882112aa244c01a806f00e60d9419e867710860e6437d8043141a281c360865f0e3a0c544c883a12db24a1c4d689d707b21332410c82107311b3602180452da2189c35f966086cb0d9440d8a1c899b0d14a2e42a190860a4401a803f00860114ab489ad140e1b3410382a11e3e444c25684cd264d19de1b28a1c874300d4037807307ea0cf4b6c43659066216c1b2884d10ae19dc99b8315074226e233bc857109a20cc42d80350cee267a42bc03510ae26a42ec895c90af21341b286c310ae26e440683e512c9215e419885b06ca1bb401f8043081a0e849fc831307b20b1c4c8484d90660d9438a884d10ae264242dc76f0ef61de41f48a4890af0d941cc8315137a0e8641983650d861bb401f804525460e844aa484d806a01bc01f804300e61b94143833d059520ce9968a2b0bb225ba406c407101919de33b899c90434a8c4de4817881a26f2406c27d1959169e1f1894c86cb0d9444045678daa159a1b2c3651419159e02180452ee90e6601a89a286cb175499789e8806b0e6401a83650ace213494a8283110220344de8a0d13ae28745e1926d0b4e00fc0218ba70baa0f64a6889e88acf22042b38857143919de3cf92648acf26441b280351152275c2b383e112d5159e01a8365137a22a44eb8349101a101444085a713225f1463086ed0df227ec2b38a0d0cee27b22d3c77f0ef6281c4218a1c8acf203437986ed006a205c53943e98086011436e862886cf1bb438e4365910200d40218045135a0d941b38a0710861e1431486dd10b628721b3c367073228721b3c991040e1804440880d07d24ccc4a489471282242c44e91db137a1e0c3ef879f068620cc2b583668733206401a4365806a203401f801d00860a0c94a8a0d0732281c1b289e90dca516416583d90626159c40c8a1c8acf1b04376803f008a4ccc4a483a1922659fc38f43998086011448343659102175c4b54035901a208450a8771112a00d41b289c5002e277c4c089af23b20fa4103839f06865f521b2c035104222544068a1506ca0e644dc94411292251c48589090baa270c2b383a1139d159e02285cb147227221ccc365006a22544108a15051626044d591d91292175448589c32e8a0da44e6865f0c0e1c2c4e7922b0b9627221b2c80d1042285400b8365130217644b34365904228544068793006a18043ef889506ca26b21c3c07100e60ee21b2d1d907d20e7c1a19766806b22544068821142a1dc43c987df00e201140398939128e242401a83b7070e29244e589b1073e0fa41b287bc870f00d449c894123a2251c484889f070e20344108a150ee2010c02285a70c4e18943a987590d4e1b5436e8399135a24e44a38909101a208450a87710f26159c44387bc8acf208444a83e900e601c401a83b71272251c4068a150ee21e4c3ef804506ca17544e14365913a0e7c1a1856706ca15c474843998f26271452689af14a2191c1cf83432f7208bc3de83990b4604dc2bf859b1489169e49c89471212208450a8771101a1e4c32787bb110e26b401ac939128e)) (q (ReplayFast.packedGroup 6 0x3c5487081a51fe9200e401819b14e52bde2068a9295e73d2481c819921c90e56903820080371e7c1ca40198032006c0ca4af182be059c82b4a9ba08a0d7c8bb4a9785fa4d0c35e4a958efa0f7cc0f44cd87ba1332479c9510bc2155425988f29007200c8184227869a089a4dac557136929f613e8407078929ee2628a0094f3218c5e143b180ee0ec253bc773118a242430987bb04060e741be4a739fea067c7784a718f060d146304a65a49229949064a6f84de09d41c04a69ae3a29da532c6712f35298e14b835b174126c614295e6934b10bc22949a18506525a42cc27104da0b1a308c4e1089d0e1e07d82af011a5702149c65f0d821dcc30089a513422164377880f17d21f7c3c9838717ba12cc6d585e512aa0b9ca27890b122624640b386110c2652c41b3848f04ae0a4c293950c870f2f644078be910b25ba45ea962d17b616941c3485990b2203c5f4485997ae21645ee865f17b226c45ed8a630b922f52531c7930c1a5a842998a45086e53944af85150b465cec0e6859890b31e4c8f28bd917b616944af97d9086e5a845ea43a3874631cc5e6413b99aa0c545ea40bda5b22652007c6df2c1100361288859108a02f4006800f0275030e27c80c294af101ca0d4a5184d60df2526d7fb12a12926a068ca2948b5a84446d4e510850c5e3788949128e244c44689090e360c5c18c87bb0f72124c0b39566947f203c5b0463f8c7e483251cc3152d3d28ae01b803d1eb23ce43db8f549447022c0c64a1d8942152250dd7610bf9285613683b092d328544f885d912d1285650d8819142525160f581ed0105243e4a2890f24fd28362f781392542283219cc0f9067101c603b8070872323942a6973707221622506c5ef2405282637287e9097650dc4a146cd8076012ca8486cc817f003400180e127a602fa00ec01d2cc5281e00e8d609403007463249fb803a465a4f9c01d28d51a6e00e869a93db0074be6444b803a112a4f4c01d23f1279e00e9654928700744a14543803a150a4f2c01d29a5278e00e964a93c3007497b49df803a4e924eec01d1b71064e00e8192851f007414749db803a48024ebc01d2a05275600e950693a70074a2b49d1803a50fa4e7c01d26b5273600e9288886b007421a49cb803a4c32494c01d1251272600e929e938b007494749c3803a4a324e0c01d246500ce00e80328107007404149bd8fd61fa40c8452f82b614ba4dcc5cf159126de2ed8d9c8e031c04ba0495b916a24d64ad8934936b1f9cbc140bb85a606b497a80ba936715742ab8480848b1c3c3838244922f13e40de852b122e56724c8c6f11321028602680a08297037c0a546b784b61ada042c0e301090de6360837893631bb49774833812e20ca3b2c765025109de2918276935f1df48914537896e14da49cc7731271217e0dc885e8b2303d42c84041893a010233fc2f10cfd26b612795c293571bb45f949a981b65fca4d1c0b92789267e05c8d8086fb02e41be438381720e0a1bfc0b906fd1e3e05c878e933b0724a65443d817210f24cdc0b926f126563f196ca932702e48f649918d8e526a4c0c2892cf125c63bb963c92df546c728496b8f624c024b3c0b928fd02ee20880ba92cb1e0c9f8495f8ee6528a4aec6ab2f09256e3bb9492929b1dcca3e494b8fd246024a0c7e92c9124e63c996448d731ad435c4921987a0012483c42f2b59028607580a0802306f40aa81070b060044724445f88be0fb41f58ba091970fcca7a48a98f625c72450c25126d2052a44ac3f129e9221e3c994ad2f2d220678384d3214121fe85284f72151217e027805110b706d40d88f8890af0154027884da2063e7427b90fe908f4e7425d962d27224b8424d849d247e13a42fe86e52bb9210e29993070a2a586c41e4833803a0a346dc4821aeca2d7a408c11529724dda3d1c01d00aa11e494f80448e830fec1fe83cd070302e41c046d5803a518a22fd4291531004642388cb017e004422f46cd84ae0b64ae145918a1603422b3c15b105d10a605980ad057a0232210c07b00f21a3a1f4c01d24021ce434443a1819a1c44209937a8197007438887b108ee1934bb680cb04824a7c9ad81470b410e662468495237104a60ba8128870f17ac17342d796aa2d743778b4f095e148c36283a116c61f7c2f5948f24fe2d6c4aa88d512260fa43d482e30e162ce41cc82d718860e1c5ac43e996ba2d3c36285230dde2d8c93f89551226234c2578b5f103e0de45ac86db0f12135ca7a83e907e62ccc04e8a8087d32d24bb28b3e8743203c5b085db15010e6659c8b4904fa1f8c5ae8b4f0d8a12bc3778b63084217ac93f840712aa3aac48c43878d8a148c25787850dde204c5b187df0bd6523c93f8b5b12aa25443d482e311a6235448988230d4e1acc49d82d709ae0c4c18a891901362ccc3a082cd07e60f645d38b6085c71bbc48988d50a464e5a13bc4af0dde13f203ac02b005e0652030c0f500c101ce0ea937480e3022cb55948680df1c2cb4e94db2d25011623c95cd08fa18e428c4043803a014498740418b22119c017847c807f0e34aa64035822a119a00ec567007e00d44d189d700820e1c0228277006a0074039824300de1e8c51189a3137a0d242008043073a228450487d52dc1010e0378035134600fc020c9bd10660114020804306f60f64214932080df159c4eb40458ace) (q (ReplayFast.packedGroup 6 0x7d41224eab989231342e58c569bbb0aec930436b86d63772754d23d2dd93a9e5408b4907ca2d82752c7191bd93a86568953d15313a7e25b898e93a7069c78c42ad85820ab40fa89d29c97494c11448939c96490c736882d11260c7c16c82df1f193a760d08ef69d370f741f58ca69cdb39b47f74e99814e02a4ac64e93833a4072748c1b905ad3a3eada83cb2f693a2eb7084790062090a744c2ab057a1af2743ce870342068c7a54e879e3a06ac8734e85ab1a02b2740ce810346067481d4e83a1921c648714e81a1ce06a47ff4e798d564f4245dd1091e3a441445d91009ceb1a9cbce4e479cea391c0d481ab1dcd39d60d1819d03423bba723cf13034e3fca6a8c41703b5190e32f86571aa105669c6864282af055c0ac46cd84aa378c87990bb21a6431436690f31c8e41b23e1c7190f85389e24e847e968b0ab49dc47c39c922d7c32b8b448f832d9438797be8c871f9cb708b111c4e190a39fc7c10e7e1f0a739c19d03423bf2738c6a70595353e87d8f1d22123e7c7ff9105099e069c6a74e6fab2e076a736c1a71e1d39ae0d38f1c97472e8c5de47498d821dcca3c87489cd30a4c5ef4e6388124c4a5d1cba32eca2eaa6f3cde71779360e3768d829cbb205c8a24a9b9536448272cd07f22ce0e4c89642c3858657225adc6ab2e35122e6508651193d03067258e2f220a2d6c86d90fd1f3237546f190c10072057c24586310181395e0b795969cab395c7fc40a1a02a400401d80a08ad73fbc2b590c69bab440c7cc84fb21f9374636194bb1ca937366e88dd51b99395e86d835f216d39563be8ba69c97013402580471f4938de135966b066d382626784d31eb122ee83684d31175380601c803d006e3bca6eed5a90f9638da330ce011c950e663308399238e12148df4d17809a37720acce091fb605647f84b239646345c68d4e519bb23f640dc81b3213d393e126824904a9393623e980c9177160c45d4e0181d23802725ce0101da039478c4deda19643440df905c832f00ac0cb4c898ca2197c6444dcb96720c545994b939c1e37b25c7cf9f1b9641b25c6cb93171e195c5c64dcb837643ca1ccc4870731198633086670cb2372a724ce4922e242641c791389c933924842838b20ed39261c683932265391e1c6839321792e4e32f8b929bfb37f47cc4e45807200f48244a058d5a2812591c65f1645376e07780891bb6517a70fc0491c3d390e347868704de5d3271fc70d0a32145425f847c9c4b01247124e3d8e2a0b5a71dc4fb22fd37ce0748df29c732d94387936a9c5f38bc7fc4de39bc637ca0f4c0e903d1055e0ae81569c1f383c0b181b720f938ce12b825d2161378e0768de29c0b38cc7024e378c161db2719c48d092a4572718c25904c24452717cfef0e323ffa716d0c70e32437a713c43108f13896026804b20e9387e02580471ef5382e0248e0a9c37014c13280829c2f147c9208495090e55ac8804e139c2640bc12d90049c270964130900c8d931b2470742dd8b020b72707c1631ef93836356828905064fa2705c0471ef1185e15b86169c13057c0ae815520bd38168b1849122b1338e0f98ce29c07036c0738fae9c03380407180eb1e59380678780e7219d073e24581ce9bfb419c0de910282c706bc0d98fb082af058c0ab8fe09bf310640ed4df7809e03bc0414df3a89651247d74df1969210145b14def84d609c41c04ded9f1e41740de90d08d931b240d7907a85af0b5c5a845638d861dc42b14deb8dda52c459d926a827704ec5d64de7862a2f926f2cff91fce06bc7b94d8b82ba362a6f1c0df1f31378624391ca9bbf015424c808283fb07f490683829b73014c6dc4ddd808e3e126edce2301a514be024852e9bb306dc0d790ac9b73277c01981f5070536960db81af1fd536760d78f0c9b1705840aa90689433055c0b28fe89417282c32b8a189b0321ec2964d7b85b20b7c7b34d7983aa4a926bac3a317d135c636f87850c4135be0ec93de84ab35bc12a825f04a244d212acd6f224a09548a54d6f84a6098412e912a9ac308dc0574d4985e2099412148ab82aa0e3401f88ab0749350e3c486db2ce24d7a506c79d14192a765e58a9c84630e7c118801a9983180c32b895a801b0b6c006401189f60042656cf0909ee3b42531d029206a4024531901c991b15cc26a81a715b1321639686e3067d2cae00b8b2a88030d2c2008ab499071a1c24f925726fd31ce56882a515891006639876119062a7c2008e231525320e54f840515a931ce6398a8108062a7a639c34b15692496653892518ad31a64e1927a98cb0a0c630c6050dbe1af2621d7cf1589169e13d85a686d702e41b546d18da2330261ed3db254530ee087941e8b5b056c2c085ac917f09ac159833e8003133c24680e70a56236c46c88bf106e0004ac545178d6a1abc28b4c3396aa2d8c2f08b56839f21ec46381ce985f059497346d581ea013c0bd86d4980f040439c84a90a91021607581b309a602140d0886510ce215441b95892b052fce05c93ae97e3523c38c890e9797314c1cf8d2883fb07f41234b8988022aca5adcf9921820b6c8674b3b8f3e1e6c3ce8c7493e759744f94b27964e3bdc072901c964f039c0768eea962f1874a4a4b0b80a609a40414b0584f651d20cfc1a5033e3ff2580c53d0a72020a57fca850bd217c45774a738bc2179457648039006) (ReplayFast.packedGroup 6 0x43240d08f288f875a14058d5770e1a146442884c30161199e2748b71096e128c4b7842b0a250b06ab18e570581187e6068c1518120a94610436b9bb2224c7c542c18182204c75c87151d660cfc40785f90b46576c1b582c101224c4406981d716ca3abc51f861987f61d0414587c086d703044098eb92bb61c54759880f0bf217d42558eb50d222f1c5b287070f5a187c7238c4309d212f436e86192e921372160c36b0cc2566458882c08cc3594c94542c186d603044098eb92bb61c54759833f101e17e42fa8e270cc21d7c40288071d5e4dac12482c1127a38f2160cb93123e0b046f387190cae1f0c7248aaa8cc303044098eb92bb6203c2fc85f50b46198441e866710151986713836b0182204c75c95db0e2a3acc19f85f90bea168c75788131c7a203c33086678c3e28fa330cb932c5e09740ab86611c72247c1248de71c3e0b0433386570f8625cc982436b8182204c75c95db0e2a3acc40785f90bea1f9c0ed8d51100e187c723836b09561a4462188610c3213a21b5c0c110263ae4aed85f9101e076c30f8e471bf23acc2d18e8b06d521862749637094656d425e81952e92594c9d844bd89d200ac25e8860947f391c1b547c38f861c640ce8de4940339b40d0819d1dd5252e8a890c9036641e241ac83515690dae5698ad115862b1c1b58acc923f39445c746c98d9237b2310c6a90d6a139a113c22706fd0dee74190e6844f089c1bd461f87960fea2b0c38d188910be548831515250b5e48f8cf88183204c2fa8eb31d92188437282d7014e03043f38715085e12ac75a9407178e1eb43838b650ac2187cada84dd089612ec1428c608c3f186430d843b1d3113763f395b52dda105c0c7442f90263abc38a80c105ae18844098eb30c3e20242b08807101e17d476484dd0f1e10ba2b0c6e50556499c9558419032212ec4a5442f8dca1f9ca8995b50ac210ec74c8ea9085e4e7226ec6210fce0b5c30f880909ba1d649ce817a8c3f204c31082d71d663b240608eaf101e1c5430f92670e1e2804405461f901e17d4a89861f14031d7c49ed39d3029187e05387e710161acc35895f31d3224f430f82192b6a112a26ed4eb09ba51ca2b0c6e5058615849cf89c2927b3a6425184530062594c72580749177277c1bf456184521f2c1618031005a15843b646cd951633ca310c8131d72521c16b4399a9aa00ca16bc5f5101e0b5c372974930290dae3b8938085af0304409880f05ae05d42df938d02ea16fc25585f9068e4f745918e8718850b5e2fc80c11c8e203c62141598baa2b4a006c38f0019030638a80c10c0e1aa435a963705ae05642fa881309ce3ae4a4342d78fa63ad20acd5630182181c304980b000a18142fa85f910263b245918e2b1d9a39846fd8ec513ae3afc27a800081831c5440788131d72558c0ac82b1058a521c16b8b651cae3ad406042d79012201c73f80b91d1d03064098eaf16ca204c75c956302b2521c26482b1057e0ae475985f90bea1f9c0ab82d727ca5b7c71c8e2704920dac0608753100a394c2728b2307321b321b5cb651026203c1b58e0f1ca22c8c38c8e531c926044755436b95022d4c2ec8a3e8183389412a81571c5e03046f180391c2e20b436688db0e3214ac86884f521990b5eab188131d92203c761981482b317d40ac86e52e9205ea160c2550c423a94060417b901e60520acc8131d66203c38a815909563ad4a038b65079605ec9da8e7e82f72d9438387ad2b2a113c32680312ade577a0b7c0491a2d05664098ec91d72203c3f3871502de0acc15d82a91d221c3c35e8e571d5e05ec122862506d60b0426284c10b8a05649888b2305ae39444038a011cfd0dae12288131d7217e42fa82c1098205649888b232da6353a160c80f0a21091625195f082f7203c75e416f90263acc75c880f0bf217d40b78ee7279a05ec03f849d271a0dacc069311048a0b042e38eaf1ce1224e0d98fd88c4338bc73588ba858359040c883cb1c72090c449424590263ae4773817b093a17d41b5980d26224e3403f93cd02de17e475987e70e2a0b045a28245101224f444998110c422c8c7844893852206441f783bb02ae224a49ec813101e1444c08862116463bca0bdc813101e16fc0bd836b127a0164738c76b0ebe0e0473f83f910160a1c738493d82f60dac0a98ee702de204c7598eb90bf217d414887e7168a091438788090e0e1c349bb8e271127224c758436b9dce4f340b788131d663ae440787e70e2a1aac35d8b5b127a1e3c77e8f07098217140ac931106d62c8c4038f099ca20b5a783d64103220fbc1144efd901e204c3c786bb0d564f347598eb90bf217d43f38511098217140ac931106d62c8c4038ef3971e353a773c8131d92203c7578ebd9d8614420b7c81309463af40b785be9d6702047594ec980da01a42df4ec3830e27ec76183f9069a0e0249ec6b10d564f743108e7f12793b0e0c389fb042e0fe275ec5f90bea204c75c84a32ea256549cd844f2be2171c945980d0b8e4f7436f880f1cfe01d4bb797709d77013402490649d7301ec03b85be9d6f0954712882c9d6b12ac3478eb380fa16fa758cad1158a2b1c56695d715853abe0bd96872d6d3ab6a7085109d23148459b85be885f128c21796209d1f1f9c40586bd09763a3a449c715268e4d04748934104aa380433088929d174e347458b10848b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44a27f7c6af0026147274ec1a71e61286650c8e9d223a095c8a54fe98fd21aac35884bb2d593f9e4088d8b1ff53a7612f8e9c86e32c8c68c83711a513bbe01c80371ddd3f6613987da832f268c0cb88ba98cb3194141950a9f9f1284af8473d8d561ac439e4fcd8a26585428a4fb382b605847f249c7938e04e45234f97809a011c7cb4faf8f921f440b6959a9f5736947bb4d9d9e3636747704fa59f9642740d790f09f3348fc9234de3a1ca06847a4499b8cbe266a36fc6df1bc501bea72806f242d2a36546856d0ade40ca7c9d6b3234d2a3e07d80b3274208da092c393024929fe5498a7f151d2a9e3ce879f154d1f163e687c50ed93e3607d94869e4701eca344e6d9cda13ba559cf3d1e160e3c7914a8f951e102c5594f8b84260df27c2c24106153dee13381fa957f1ddc7bd43bf957e0efc5964b4585122d127bec6ad06153dee3c9946d0f753d9e37691f30b853d9604e8f038272578c0d18f029eaf14d40694ba1976e11045d643dba85a0f6c5d04f3987ba304a33bcccb0cee3342796cd05150633b2790c405153d3c7e3bd94c09d7b0ebc75e445f88be2b4c5df83e718450f8e1f18b1117560fb465343e3956a2a441f18ad29e3b2f4ca378be69e33085c5704f13966e4dba1e4d2f30792315a787d04322ea0d7c88f4f099f3a06ec8354eff8e463bfa662c017054a36b255ecabd1a5132067848d2896573204bb28cc4957b2af45958aac9dab34a4629839f183d208659f88211691384e46e8c9d189a005c68843bf877e2cc26facdf505b20b7c76a4df59c263b6a6bdcd7b20260b6c7b742d5afba0b5226ac00509aa133c6fa4f09950e33d277fc72f0d79358607d8d608f171e2ca0e8efe9e0f42a40d891ae9dff1c0c28e40e981d2038c7984efd860e1c14120823b26d52d1611d830a8947128c5a24485800a12442428ebe9deb328cbb28c529de7311c1cf8c128667013c02a8514865f0ccc1fe432d865a0cbc041433386620ccc0414ee9880a314a773c3cb03b53b4e3ef879b26fa4b2a062c705018a4fda761c6d72ef53af61d680829d6b10146234eb38ef6607a758cca3080e2f8a757d1e314ad3ab601497ba92cb0d0c4b24eab8e165bb2754cb832ad9212e75484ea8c8f191c4254ea989725bd2752c4f909ea3e5a175c2eb05ee1af26f3c2f1067935d63e98de697330e8cb188d74972b2e545cc4e9d84b6098412a8385221902ee27880ba990b5aec7c940a581ce02921aad3cb06a928fe0bf8a3e8e5b099494246178e5a185a2d6c2731909122624485ac818703840614a398d8e28e20a5c251029538c60aa923894330974718481182ba2862308c4a10c21093e127960a8f171c0c3c5476583a62042340c75f0ec9087e340821e89af1b1426b47bf8db61efa4e6c3d11399159e0248566968f1e245a34e9384465b92450c04b11413a463b992da8cab096432a49ed817227b2747d00b05323bea745c1bf1ef13a0e8aa8fab219539ce0ed9675022a00ca738c3f52aed39b613782009093212418f493d8fca0fcc49e42d58a2a0b54992400d9d2606747f38f732052003480b449d893a11ea49ec93d0329164e2c981da9cd71fac9f74e579dfe069c7ed4e538fd60f3400e876c9c673b4c0d38f648007000ca964e1385b63c826fcc08b2bb60fcc0ca4b7d896e56325b3cb6716d2175c5be4d678bb2174c6b349039206184a6e0d0e51b6b06a47fe4d7d9c6642bc12c90c68ad741748638fef219615ac4554d558d221a1c03c8269267e034a584c19d1bf12bbe0ce8e1294e735545398aef0bd62c226aacb131632177c57d46438c8635526bbcdc11afa17942f08d769afb35f42f58db49ca346bcb9891549c97263c77495769c7b5bbc26984d522f138b67168f57099e3d6a716c4d309aa46f2713d10921a21c648814e259c4a03ac07491609c4b434407691029c3f38b486d4b8f95aa2b242f08ac68207040c5c7432786520c9c04140dd81d603747ea4e17a042416c38c90529c1f45448d28719233d0d560a0824b069a0df20ffd59106aa07fc1644e039446391a4ebc9d71cc137e60d08ef493a737e44e98ff89bf3067474e421f843e003a6f9c6ed16761c7ea33871e845b1b043638bb6844f089c1164d5b81ea4dda6aacd5b1aa9379e255937f0d0d37962708a1c9bc708643144dd99ce639ac7ff436b86d65b4a54bca970129353e0728e02802343d40084d17a68e345c0db81b3033a3d8a68bd3a3034e5ae25b3c5db0bb22d9a008d0d1219a3e3c7f7801120b9310e2918ac2971f547c0414b45894e13a2588c3e107ca2efa56cc9df07052a2e07380ed01c23b5a51fc18312e70d44019493d941e56d248fc0792b2521862658afc83f707ec12148518dca0b323e1cdf31bc51e9e4d081410595199e1af88aa8c3315cc2678ad8858319f404140c1aac617d433382c10182186404881910d73063408e91de8c331c34a708190818303043e187150582199c35c8eb3067e203c75787a726ee105430c92aa8f4f0b04386880f29c2214428846b98e1a1f4c3e387cf0f4e2184aef88932af20bfcb70980b0a26130435c4893a9c21ae428c48618e1a4fcc9bb94e10a321aac35a84c309b91f0e4098eb88ccf17d4060886105821f0c40781d70e1a1f9c3338eac90c3030416087c3101e1c343f392dd0bea199c2884805900a068c0d58f0e900b) (ReplayFast.packedGroup 6 0x19340a081fb0d7a1b9c16383d907f202e43b6854b1a66149c3cf879d18f5149e62b8349239a1d442938bf688db1304384851d03b611cc7338043030a521c7398ff91005031e26087090f525c74289847308da27a424589450e12538406384c10a261ea4b8e847313d2122c4e585fc89171ea433e823d2afd116e11f867d2d350c5e0a58551102a122c18b865908b50c5e18b848b89165b7c29988130c6d1966b6f81d725b918de64080c11b91122e409848b0bb618563c68cca8aa318546d885508c2b052c2a8861508b618dc31946158296154429d86152e06196a30ac81d0cb2207431b861504fd196e40e86598ba6384a31bc53b06661c0c4a08943050a4d2a319c5d90bb6332a30ac3e5101a17643678cca8aa31544bc9411982da04622a8c5511b51161608a81948aa3052c4578551202a5a9c2c2980300aa13043bd877d0ef2176c8ef965313f6309c69e876b2e1a60022c2d0152d4e0f94c0f85db188915462a886c307ca2034a4485d30bb65a9c6a345518aa25a9c2c245a78f261e7465f455187ca169c5f18d0f1d62154453e45a787ca1b0c40685d317b916162e985db199d088e3ce87a11a4d052e0a588150296088c2c28d331a26341c6bf8ce9298632aa2c2c5d3044616122c4c4051899161640e8e128acb24fc6d74223844620741284563a79e2f42293c77f1801088e45782231a122074279cc4b002e3412111cdb10446149c40e84f28a4f1c143f486d7273a12ec2a089410ece200427582892742019c4a144f38f3a0f9427986f90bd6149c36795d31e3e33da293c5d9199513ce2ed8cc883cb07946b44481880e3fca16bcd85146e35b2111c81d0446522213fc61517c9088e13e83e511ba1bec2ec94ab1891052e0a582231026094616b8d2e8447052c1118c9b2e6a204c1f2827f08322d9468086eb04a109fe40983e504fd09466808cdf1a0a27e44fe825084ff34146258a8304fd088e11188ae88b7174c64e43178bb63252111c14b10263204409822308b6088c1f2848b054a120418b448b8bb233da22dc3e5188e314422d8c54890333cc67b845b8ee210b4a5e8ba6862f176466e422387ca1eb471182230bb209fe67b901d17b1088e5b283ff0f5a388c38386c318aa26fc5e689bb0f2e1dc413e93fd174e302418b80b90c9e197c56d8c4e8297052c1118d0884a3180c3ee86c30ee2195c3ca8ba70ac625244a389111226242431a86330e365c243dc825108b6149c279816710622464417888304fa09fc15282328447052c683814b0446326c2408d030f360f942ec8c6b080a1a12240c3e51b1a1decc0f8c748297052c699814b2f250b8e8ce919b0afe423a0a5c14b05c634aa1c8d1f3204d0b8e111814b103e329c6c182e31afe1e7465842e399d217ac93f895511aa2444692845d121e60b437a82770c9e08bc17183dd162234749ee8c2285c70e44171919d07f24f74b268d5714da250a1c8c3fb233a211c66c42e3a42e211c6b88d568297207c11182e31942052c379879d0b4e25544a98911195e17ac22e85d30dea31041c88cb482970b8c651822305c6328437987b312d2325c2f5845d24fe243c31b89510c9e196c32c8823135e052c1f1848b27ba30320a5d27f12a623944aa88d5009617ac361879d29821d0c3bd85850b12594c0ad848125da16bc8ce852711de0fec6f98501112e0a440a542e384460b8c2b285d31a1d15961f2879d1b061b0c2e98d670bd653043bd8779201a365c6368d95121e5f1432793dd17890b8e6d483e50f3a360c36182e30bd6530493f895512221dec62489f7205e33ccbe289fb0dea5c545d842e387ca33743bd981f188d088e1118d091a0e0b8c65e83e518ee3acc6c742e39936312c202879f10c5088e11197931a65088e1118ca705c6159469742e385c6329a3a3c70b04821932171c2e307930f2468942e38f521fa43038d2b19d228842f5927f12aa25448f092f305c60f6458883dd18461d1c9ce89430ed63c623a3d7cf19f10b8e3a3892d19b21b14171492d94fa2b745f394af177d0b8e25782e3125a1c2c5f34cb18ff625449488ce9204e344a111c223115f176464c45a7915a49fc6584223903e40ec1f2879d1b42174c4578d0f0d861bb49ca85a70ef61de45e282231b2936861f28405188e49fc4a8882320661dec62448af87ca1e74457981f0bb21de44318a531b4227ec10d969290c70f944319278915f0f943ce904918ce17ac457504987ca1a1636186ed24f24e544a887452a29088e1118684a01b0f943ce85d31a1e338481786c30dda403281dd03b07ca40bcc0f503b87ca311c93f8951104640bc819c5d9174e33d2817c77b0efa3052813c5df1955407636187712e21405e362977ea02b0f94361880d291123d62aa85df11ea32aa499c3dd12650d6648487770d82197c1ac8960995f32bc2e58cb0a01b17aca6048cd919a479a805c32b25ca154c400898f241a2d6a51cd1ff119a28e2804c4071fe9131626384c50fb200ca171c6c505c523d61a287770fc623d2802c3492916006a800c4072f5e29f2757c7a90f0a52423d2c7a506924bea499c4071d5e24ca7fdc0cd1ff53ffe1f98cc29fe73fccb874ffb8e220c9c9fb4ff987f20fec1a6821707012bce045893d2bb5067e0cf8af29feb5de47f9d1e314f9067e0cf8f1b03363bea1a8c28d06a20802170c2df05c2)) (q (ReplayFast.packedGroup 6 0x477c3ac881b0a4e130440c8d290f2640241fa842d23be1d6440d88191a52149c3c990090ebe1dac1ed8be287eb1b2c5f14359830a0d6440d8d9886b313048ef96530eb21d7c3b3881b1b5a294c6c789fb0f3a149c8048bf5019a1c44c01970330025ff424d853d0a8e09042d695cc84f302e437084b70a665a84b67961d1ce23e64949418590320d6413c8e130e2a477c21c876b0ebe12040c2881907b634245ed83c90a950616240818523be1d7c3b5871510320f6c2af96532e4e10e43ce854b07e90f6eb2984c107b5152e2039779201225541ec83e1121653d45de8ba128f62eda240c4392ca61b8429996a12d9e5f2c732844d1ce2491a1fac391134e1b6cb4c43919cd22f9213cc35904f233f426091df10321d641c8842d0d9634242408bda84f30d641fa88190a9a09e21fad1df0eb20e4440c84c10a9a1f8c21686e30d960fd46988c2517d21e5c2d2834502425e4474888b12f56347a216cc3107ee5f2ca7a95251a8a391c2fc8a8c87eb12043ce84c10e2a1b2c5f285a507ea14ccb508333086e0a8c4af8bde87eb175c5ea43dd9f1a521c1e2ceb90bf90d6640c83c506b2366cbb28c6c86b3206438a84c123be594c21c876b0ebe0f1c1ac83db8e225db4c00805513d21bdcb6d435990320d621e3c3e117610f1640c8cef23be0f143ac96a707220d621e2c8190982477c3ac8c3107220d6438892ad0d96023c2fd83f71c8d0d661ac8cfa87230f6466183da86b312045ec42799a225d943cb8b2b18160f741a287770b121d4205ec0c7101e031c05e82791036328a13cc0bd195202f413c829d8b9a326213cc0bd018e206414e8c9b192e327493f895312aa244c48888891216169c37687df108e0d64652842d19424e743af97cb0fe60f64370871513b232644a182a32f561d1c0d3827886b312ecb2986e12daa327cbe58185273a152c48486c1194a1dcc32f835924265ccc60783f52b490a8e9ce876b2f961fcc4a1860b0dc2282410c89b124ea18ec8eb429d817a09ee64a85d7193109e65d58bd30d8e0c5413c82a2817b031c40780bc83cb0a9468840bd818e185c05e81e51036340a0f2c27b017a20644ac85eb103649fc6948951002e4a446558c7c817b09ec05e88190872079434286d283cb07942e68ce084f7206446e881b10321bcc40c80bd053a13cc21c83910dda0d5c0d685eb0a9a2e8c1f0827b0cca1b84b78843724fe5f144a9895111c6239448491e1078a0f1c3a28c550b4a4f84909968d0aea19a4455466587c21bb4be285d7188918de32f8748853b10e467681e524fe25448f08bb12f92312205ec0bd0d3e206414e46158c2a335a14ec81b150e34a205ec617017a18dc14e866519da173467e46659032199433bc5cd1c2519962f58cef204e20944ab92b4853b02f431b8819053a3ce43324637aca6206437a867d07ee0f6cbe594f508aa18dc3c986ed0cee33b43bc8ccc8cef1f8c2f5927f23323a8c4aa89532a5e0d1433b96c30bae2ec233ec71b0e864e742a597cb07b213cc3c987e324fe25448f0867d068a1ddc350892a8e8706b43a184f28ef35ba467f47438f26005c37182910dda0b4c3f185eb24fe25544a988d311aa244c33e83450e861e2462286c5095e148c49d84d709fe52c412f80df109226a23a1c67706f2313a38dc637295e4e742a58c2119ee341469183450f0617ac3018ed28deb20641c846f39dea34a2369ccfd096617943768d0517665ee44aa895123c22652342c5eb24fe25449488cab1c2519963768ce70cca15542f088ad12a24a448f085c318261a8c9d6467d9842005c60443c98f261e7c63c43918f0e339a13fc5cd1a1d02f605e827f062f206c696427f84fe0f7440d85270172307a13fc81910360f2469440bd935609fc33e80bd17d226ac1c840bd862e02f41ec83dd2c3a02e461240bd903202f218bc6850b9a206418b83d907ba587405c8c18862f400418b46859032599c34283d907ba587405c8c148d0b40046bb91ee8cfb09fc33e85d70ba233ba33ecdb71995196e6db8bd884ff09fc30bc81911b90e6e66d85d719f509fe1cd97cb10320f6413f8481880e40048e68ff50f3a31e21cdc819073612045ea85d717b10e6e1ec83dd073653d405c8c1b182a304461096e91825120630b84390901196636386c51759185e203827d0c2e18dc3c984cd202e304231bccf70bae335a30bcc1319be29c466e448194fa22cc444861709022ecc3698ccc8c2f33243698bae8a4f0f641f08cc317750f2675887931fea2f8a05ecd3119d6342468a83c90966409c21c88f711f602f45e0439197ba2f5c1c88bda8793342468a8c250f2e23d21cdc3d907c253d46618bad175e2ef45ce839b176d0c5e6bb91f0829709f420387fc818f0c5c65380c71026149a063c3170296031c1e482508a8f0a247c243c9879218dcc018055019a13047f787112d4e477cb2989fb0ed66004bfe828904825b6cb4d86170a8d18deb5397030a21158e59b89da8aa320f42749217260d031e0638527862e0942245d5ab0a2911b66e68dce818f052c18b80c7180a34cc601934f24ee478c23689251e3911b653e8562818f031c1e4cd330792341a063c7090f525c74063853909162514236448b8e121ea4b8e848b13f511b6063853d0a6614e4978841d0a7613043f487090f52181c19e846d0a16263c9c99723270a) (q (ReplayFast.packedGroup 6 0xf482640a9850e02a40c1817f0f5659d4a6a93a7003a1c6c01989d118d24934b90847508d21bd431c4195afea27440a38194893f1eac9a6972b093d1bd6209814503a60c9c37a471b8f561f5c38d814513a11c763038eaa8cf701240238f80858319ec160471ba6de28544a746f785be3e8a37ac28b26ca0c1c8e988f9070a247a305ca0f0c1518e631c87128267205409946d3a1aa06748114133811e04cc8f2880f011e04cc386957103ae375c2884133901e04cc409829d0c3d1a8686e81991e7d04ce40781328d131fdc723875b0d0b022c1eb81948cfb32941cf8c3e8c6b335c1cf8c448843124c4174133853a04ca13cc3711d0104ce09981d523fa023c0a386352f4219f20a1cef319cd04ce4098635011e1ebc0d68279082e0fe474d813303ae050c04584210bea1a142ec82508d0b0ecc13d86851f6a03848b54685876609ec83f902324aa4352210c7af0b36229cbfb41438f5e04cc1fc8e46826704d40998347028509e640983b30c6a023cba787af16ca09e40ed8b152ee251346ed95ed084228041fa89d31bb21c6476a467d87f206540458e468c6b072c31a466d90260eca332c1670c77037c4504635901e023c30bc7af10161ac492f9814893f16649a6859b093e51c2305c2870dc639d473c86bc8b87468c2c090928b0b449c7d445839de630aa1d8c07907610d6667b83591931023e2ba808e8acb159465c45798c1e19b21edc3db1a6515d640783c68aab4b5c6874527881a3132279ce9b181a0f9461143e18afa160c84843dd8d82240a1e4c3e11a650e462aa8f6684f7305467b839f189106162798bd4811f031c1e3808f030a061c40c881b11ba53d42c286ed07420f741e487fb12a62544484929104f6104c9b2875b2c3a15d460c8d11189a369c45a427b92aa244c2c294f5045a1bb41c8827b0e3a369c2e6981684f70c542bc92d6830b0f1c40c881b018e023c1ee81870a4e06140f681eb0bf60f2c1e795dd0392071c09a827a897f461c7a08fbf097e422a2b0d02d034e3cfa13dc3a104f60f9c19b9805117e0204139826524ea0c4441e870b08ae0dc49618e2d2366462c2b090ac87cf3a74810427b8626161437683a107921fec4aa895112224a442e1830d060e09ec41e822f07ce15d431a8d0c8b87161496b85cd0af216b618a8bd88b4f0dc46ec4589a042067486843e799ce34446918d0509662fc21d0c3e7074116166818d0f19ca23cc93f43e78bca178466f4185818e0f2c1e3808f07ba0f9cabb81852bb515e62e68bb087cf149c1e380c7011e061c61883e68aeb4ca42e185d10aaa33321f3c81907660fd49a383e71aed152e863819d2031149e30b83c6899b0994c0244c39a9e2a2c79d44bf89a6245a1face1d033a068477643e79de6179421643dd87e60f7420993650eb6330a1eec3f31862061c25a86171032206c1ee83c907e61b8c143961d11961d6cbac83ff097e0f9c1fa97790ffe17ac5eb43e792a624242e683e6897f33dc67a940b19e112d61f981cb19861d6cbac43dd87ba391a1f3c42d19fa3444b468cee87435eb4670408f818e0f1c047818707e25a5c21c84bf103602e4b0e865b07420f9c25a44bf839657a225ac0c7078e0fc4b4b881b066e02e4b0e952510090f9e96b831509990e8625a8d0e811f0f1c04780c6873330c472340cd87964d02047c08f030e206c40c83a107ce03341cc43e78dc214ccb5096cd242e55dc94943998cb60e642e884cd188a334c66a84f31116335a1d0c8191036023c1f988cb198630c434383710eb63a040e5975887330f9c46e408f9036206438481870fd623741cc80cd066e0e8432d808f07cd0e8638486e10a66375c91d957716e1023e46e808f099a0e8425ac5d119a90e861d983a1062a31146088ccd19ae0e7c2f0914887cf0cdc1e487df076610b460c8d0f176a33f46268d11096a25c41a1877707ce4b5c4a989511b4e1efc73d91490af224aa1ccc8190e12181c0c383f3050e1b8c94c923d097e130caac85270cb605fc20987d90731149e40d82d302821c2430386e3247a130c25f83f3198653d40bf8753263e00ccabf864d042259921d0c3150fc202746f48f31074217841f38c1689e7336c2068c44899b17445d644b7afce315c6928d2f177e2f9c240c65714710e8604e84b11321033620980cd24e60e843448265300a39ba216cc19189a0e7c68843c98f3a0f221facc4b25462f6a1f0c3eb18490f6e5f3840d18ad0f1e14e80c685471c2cb91429d830e605213dc70b061909e68fe813500ee5dc20c2c0771cdd031e063880f030a326c06380bd030a0a7413c827a853b0a7415196a704f50a8e40c881b19320cdc1fb8ca517562f4c6068ca30b4a0f9c0908315229e0d1c80d429d99360a7440c8ca91036169c6408c990546175c64a42a38a665a8419984371036327465282a30b4a257c64f42e58b0a5e7a0c2c0c7101e06120f2cc4d03ca33ba0c2c0c70c2e0b9406380bd0b9a06121acd76518910b9606380bd06b20f6c3c99765030a0f1c80482e50ba231121edc18507b61ecc27943db8f2617841ed96a708722f644998c1487b717446654359818e02f40c2835907b6206406343db9a0a1e742e88cd7177a5a9c1f0900917c90d660c2881908720d64b538d050f3a30842668be486b3174466b418590360d640c28d0e86b30d640c2881b1a5a) (ReplayFast.packedGroup 6 0x2e641258227056602a2113c3b3044d087e0018133103e17e404781c70b3207ec23584710bf6072496980752d9e113c23b87f31c8601540f681eb07ee05fc1e783cd030600cc10f88bf1c36080210fc3b308ea023c2cc8d4300ae45ec26185611c7a350432184be83f7000c2fc808f038e166402a81fb0f5620642cd83f907fa1dac1e78183093e273c2378945042208f410041fb8006071c04780750bf2166409185fb0266207c3f987f503f6283c25a821f2b2a495c41e975a843f01d410f42278cb6015c72e41fb800604cc40f87f3038e023c03a85f90b3207b40f585fb07ee05fc0c180ef03f5087e00185fb076604cc2fc805703ce45ec67d42158f26608a0fdc1e711b903be02a9595093210ac6ef925708a6112c33a80ee83cf13a41d9805722f6158471e8d3b0bca34d203ac0030bf2023c0e385990392072c0f681eb0bf604ccaee808b290e01d45be846b08e2377c0f3821f08a5079e04780030bf2071c09985fb03d607b40e581c92bba01d4a4397f12f4613c4264883b0aee207c1d997591732015c8b89173204a3ecc2b7914501da167203ac2b126ae20ec045859900aa01d43d5849f0b36274416082010dea51c203ac2c526ae521c41d97f1103e1fccbac8af300ea1ec492b8c8308f6350cb52808126d604165cc80a98766187c1b88a9a801b003463685d318e100362ec85cd18fd000e618800d000617d40478e4701525bdc01081048153023c00185f5001a391c7c685331716136cb42813324f602a40ea84130e261ec42cd8759027b5874c0a40a9800600347239685050e05fc7c6853309c617d4047813301521a2440f400d9862000c2fa808f0266003473f81d5079616641fb813d0a0a371a09ec08f000617d400683cb03aa166424d80751cfe1fd43f98123026611ec3d8871d0839003600185f5011e04ccb3a800d07ee0fe440c83b3020a4d049a383f5173210b446e85e502860b9404c86ca820b01d47c696f7032a14cc29f8104801b00341e6813c801b079c1fe88190019079e1e680032d0a04f6bac9814820b1ec40a3975681df0854ae540eb8bb2174c61b8d9881431dac2ad868480970ae44868fd91e21012637186e12a4900be0998e47103e0fccb3a9341064e2e62006c3b30019000e04785fd000616cc1d98347001b015c1fa400b8b1e4c92001c08f0bfa0d1c09980030bfa16c42da80f91c3616ccafd97f1290e0aac15e82b5103e330ca7a87530eb21d6c96796270402002c34489c303aa3a64a729826801716c401781472a32012a001c08f0bfa16cc1d980a103ae1f0c0ea800b0efa023c09980eb29ea03bc661982706f6023c2fe8347027a1f0c0ab85b30aee06b41c2981b04aa0034740849503ce0124432886910aa000c41640ef811e17f41a3813d009253d40ab85b30aee06b4a9295db044e587479198271d022bbca72900703ce21944348855105a24c424a8a6281d702840eb808f0bfa0d1c045800b0efa1f942d981330fe60f2c41d83f705aa24f42c788dd1c261d1c2f2819d2679028604785fd068e002c045877d0b6a16c42d98133035a0284a7a80eb005e00b40bf81472a3239cc70981571c9637dc126843a81d753d4b7b822b250e5494aed961d0dc201e4791875b0d123a049b286b303f64f641b840a1811e17f41a3800b2cea022c3be85b50b6216cc0998577035a1fcc07581db02ae55dc077898f1bee0a4415f893d07e637e412687b10b1e01d4bfa8e13020a10ecb538e4b1732092ca8c860d033a028481f443baaee0a4446e8e7d0e8e0b4c2f28e250b161622115d6f729aa53d411582af0dc61a22075c7f30b19002e04785fd0b66002c1d980ea86f74a1c21d95f327ea1072075c08f0bfa16cc1a380570da606a47f8404bad425a9427384b90c8d002e00581d703aa022c3be87e5011e17f42d9834702661fcc1e5883b05aa5bdc1fb810505220afc49e87790b1e0ecc20e8d7d05a6012c6ea8e550b06436a025c3b302ae382c3e1808f0aee06b4640804b0a4a1d1a02bc42d0b9a09ea005c08f0efa17f42d9800b0766023c2fe83471b8253d404585b10b66015c0ed9577131e330c3ad98272eb2539430f8c812d4228146aa837a80af023c2fe814708ce074c28a875119c2173466e400b811e17f42d983b30efa1fcc045808f2cea17f42da85b10b660d1c2c681db2aee03bc6fb82bf127a0fcc6fc824d0f62163cbfa81050016395430f400b835a076c4c784c92aee0a44099808f0aee03ac00582d31d761de40ab8667090e012a005c77902ae2e6473e824b00ae13c4005458d828e58942c68e532ded1df604785fd0b6604cc40f413d834606747f140a182ae03ac0f3886510ce21ac42a8871014204f41278fdc8ef300e401d8fec8ccf41948758ff721b2199c85a47519d4a37521bdc37b1c3e0d747174227844e08ac03c8029241d12366c58fe702b63f6a23ac48d08ea473c24891ba8e9328ac4b447439c4e030c3a1452b8a561236249848c8ad74fdc92c830681d703b4075856a809720a4a86882d10aa21a409e81e720b9002e295969511b6012c024800b10e641bc7ef942f20e50b5e16b8cb28e8f325c6739765188d1d1667583170a46336a0cac08b03291d0e7c787191f3d1c6e27c84f51f591bd6b9589c0872b0e54165448d891a12548e14639828249649384475891e125c8df44698072)))) (q (q (ReplayFast.packedGroup 6 0x38a2160c0050c0a28bc523844114b505263b38005086e17f400886b50d5220642e382c10d6a1d9c2e381492a4e004c1068860897315b498444b5aa8e553a24fc005086e5472008c011000a10dc35a86a909da1d9c2e388190a210b2e1b682ca802310ac008449990e222f435b442b8d6a1d9c2e38005086e20642fa84948023004423895008023022c00284370d6a004407b85fb1d0900462158a0f0d6a1d9c2e38149004e1d742cd87b3000a00f43028607002217f440e8f8d00260f1c29f952b041a4cec24c9725049a150c345868302f912663318e5a892b1884288404980921fda246c1151445120e15a94a688e30084034812e88df01b40358bc688d74f7c1c04467ae92188c228443b9512339a218cd81114510ae00284372a4a5a1431043f79b962d721ddce75058e39e4937822887332cf45af839f167d0e56b20824686f70b149a081b50376395a162c2c51c650cbe6fa81a71af50b965848ff7034e3c5a10fc49509263782105c029005a5fa405641ff8c0e1fa4260942083cf043c511418384161612077c79329321ef2050c21511b9023e31a8c1080af104c14592e2803b34bc611839f18ad0036a7781e68007000c006881d0765003600180ef0e6e023c0ff80fd0bf2071c6d18599032a0154c03800d24be58b40c389d51fd2565440d83f909e60dea006c08f01de07fc2fc81c70006166402a87310e4a003402b80a102fe060c1e6801d079e00bc218803310361cc41fe81eb06560acc19797e50729028640d83f880af07fc0e3808f01de17e42cc8055032a000c39887250fee015c279845f003a5ac410f4057811e000c077873703fe17e40e38195300e00346d182e4801b023c07781ff0bf2071c0018737032a601c0e595fb05560ae41958cc301421d843d893a7240e13cc02b8e59001907fe00180ef0e76023c0ff8399103617f473f85b10b6a59d419741ff800603bc04780f9290e58b440d981481df000c40d80ee83db40940d38f3681df000c047981523ca497c0c384c7030213cc1fc81ff0732368c0e3881d0bf217ec0f581ed076616640ca80ef06f70b54546827a83ff0fe435a86ab2c5a155c3f495251fd23a547c6895d03fe01ec03c873d23ba1f14346878f28090c867a181a720610b9602b82d5a046069c79a42c58342067476742c189da144213cc4d10b3909567f0901107264092125c6a12059082e16c86f6826744dc8a682db1f8104160b3815f206d002e023800a820752142cc402f8fd65d8a008c8110919002e16f930a8007023c0018557026658b48f2925f030e1aac6188011020a0fdc1fc87f31032002c2fd85f9039607240e3859b0b321e443d89353190659cc241802f06260dc41d981030ac212fc7a080e7230d040e46e827b02861be42eb8cd119ae266464a8cc518b900be40c86b127ee2e641b89045034e3d4a005c003011e061c0998c31002204141fc88190fe60fdc0c0925f0d6a1ac4b2991e52c5a4d1c10585b10b6a17d4b5e89d3020600bc96082b303ae0fd49d996270016050c3a884f51611040e001808f030e04cc6188011020a0fdc92f86b10d762d6c081804f03ae27ec9a081f506122e62081c0110006023c0c38133186204141fb925f16b628048f283f92c5a082c2fa89d30e8a594cb5e85b50b621fcc35886bb0d56040c6ec824b0e324d049fb8eb0820735d4454810284974d7c1c28dbd0839082e001808f030e04cc6188011020a0fe440c87f307ee497c35886bb2c5a155c2fe824b1f9e01440a281d303aa27ec9a086df17320c3418889db0482169a082d25f0d56391c2fc81c72a2e5cbc40f40118006023c618925f0d6a1ac435d86ab2c5a3e34ad38e952a4a3fa42fe89fb00f601e42d98011059e47741c2869127b209e2008c133011e000cb1695a71f1a17f42d9881f24be1ad47f4807700f20eec74a89fb03e2594cb5e80f901b201eca928291131e30c40c086b1030e47942e08577035a0afc3f990070dbe1a4450c800b020a075420e815705a60044105858b1c09082e0b781571432537a008c16f02ae401c87a8011041620a4190891510821d0a082c08f00064794b29818724be1ac435a81812c5a569c4c78f8d0bfa3fa403d85b30266207c3f980791d2a27ecb5e95250dbe1a4400582bf01f230c42c993f70c8a0412005c5570fd2163ca74800b29da191a125c5fd0b365bec2cc423d998a36fa105c7c321ea3e5c6be92b9105623fc438820b21721d442f9407585620b1435e40038006368c03a422b8b3201544e84075815201d2113c4e92d4a392c6eb40a990326052050c1cb038e02842cd407580ea000c099881f29ea023c0f685f90bf602a411394e52ff1089e1d996a100ae089c0d581a9290e3bb2113d1692046521c6468f348153000c03a8133103e53d404785f9015253940e385988153000c099881f00ea02a20cac7530eb2166a054c08f0bf217ec09980570152577466184b50ea64b3c0ca421f839628fc9d341fb979a4ffc5f241e7850615ac16540a989d20ecc71e81e719b501d600181eb0bf217ec04781cb0392071c2cc805500ea07ec969846b08e211dc4a280a90f5620642cd83f907fa1dac2ad83cf03063fec0198211072902a60018133103e17e404781c70b3207ec23584710bf6072496980752d9e113c23b87f31c86350c02a81cb03d6087c25a8ffb2fea) (ReplayFast.packedGroup 6 0x2f6226fc56f1fad136626f84d90b051de62c0857f23050e861d08c328edb538428a870930151d9e9499619260d1d8e133967c8e8b227c3a147259592172c562440b88163e92265c4cb0e49161636c85848bbf1d145b685df16ed1d762078b528ea746c48d4857120850a965e98bcd054a2f923a7c21706f91d162f185e71ac91d0e3cc940e8a4f149c55b46158c2a3252398c3b91345127624e8ad08b8701e4135983087c30244af642e385c60f842e144cb8bde132a392cd090bda33aa390d7df19b51c7607a9310800b0014390402f800a00ba03ac00500e9046600281188e3300148054717800a3eba37bc0052ff91bd600287c48da7001478c46cf800a3a22365c005151d1af60028efe8d6f0014a6746b5800a5ea2175c00505d51abe0028d608d53001473546a1800a2a5a34cc0051bb91a26002973e89bb001426e42c3800a0b0a342c00518d11a0e00289b4870f00141c344e5800a1392214c00508511a0600295b0854f00141534675800a1a02094c0050251199e0028d4a8cc700143a7465b800a2b82329c0052fdd191e00292988c8b00149574635800a57aa310c00524591866002976a8c1300144f24607800a4d22302c0052df117fe00288008be70014b2845e1800a267a046c0050119173e00295728b6f0014ab645ad800a56d22d3c0052b1d143e002850e8b3700149284117800a045a2cbc00527c9164e00294608b1f0014a0a458d800a42fa2c5c0050e2d08de00282368b1300144e64095800a0252088c00502211616002923c8b07001435e4579800a1db22b5c3e51949159e2058c588ac7204c215455b95ee2a7a0f2c1e5193910ee21d8c468a8f02e410d89628a7f59044c9452f8d861b3c57145279542005c57245258f261e7c5574517837e417a281c7050a0514162938bdc874306b41d08d150bc63422276cad109ab2ad4bb28a9e866b125c19a44d187963f0a265c5f119bd0f061e08b5287db2ccc1f68b60874312fc619430f87420c3a263cfab2d71130e90c800501e63aa225fc5e90bde33f225ac4b51f3606dc0d98f86896b4ef4883449f9696005c5a1449d854a2a7a24acbd908163122247ccf702423082245c4c12e5112162f892d488df16b45d8445b8f262c3a220c5f10bde318a21fc7930f7510ae5688ac507d72a7c1528ab487832d7c2d28b54872317bc2078c4a844f4b4c11343759502103c54f4317881e311a160c5f10bde2bb2156c6ed0df22bd212dcb6107d62cf2126cc4517aa30f4669423188820432113c1ff09150836299822683c717841c841e184b615e20a5c6fb0295004e1a180128023134c0084165901e0c5a0a4c7390ac5031619580c4823f1c2c2a341098e16116a075c4d91f9d02fe1a58a0680b315fc2b3402780a60ab2009c40d0461002600480be8023039c48b4001834e0002002c0110026001421b85fb0c41004600985f900260044302860700b2283c40d85fb284e1a1c0b28013000a37ec64695e11c55004e008875d0ece004c075802723823b22013c01108de015402880050c0a047c013854102120b040f081490baa110440d8a6c8293008400f80110c0a278c52a86531495009e008846f00aa014c0288005086e1d7435784d1098e17fc34c8027098616dc2b68e7714d1009e2428027000a00f47658e4102923afa075c013000a10dc31080eb03c63a5426a41e3802218143038a351466194c518410980aa0144008846f023e0b040f080530c0e28d4519820d0b4a39da075c04f00aa145c00284370c4200442378ec51c2a133c21f8a2880270044302860701d6206c4078687078204242fa8371000a275c7308ecb1d9a078c247856d049a004c41c85771c2a06dc617424d800a3b2c24781e31d9a1ad43b385c70eba165c75f83750afa06b4617410981d6206c00886050c0e09341b880110c0e18143438005086e188435786b513ae3984762842b09e2144c08484948857181c304849d000a133c00886070c0a1a1c7668ebf09ea3322126c005086e188407580110c0e181440d868702ca3b2c762856d099e332a0b2c005086e1884261842b0ada0592075c0eb0bea093224ac005086e4dc47628ecd1c82133c436442b8022181c30286431aa61e046ac424d8d6a1d9c2e38005086e1252075c0eb0bfa150402c420d802218143038c3882cb133c76040eb802200143ae86b50ece18143038687085617f42e380eb00261d8c41c85770b3614cc0b4849f16023984765824d03c6123c2b68165097d03ae215875d0ece165c35a85c70022181c30286871cce083443084cb1b2603ac4eb449f80221814303846d098624842ea85cb1a9910ae00886070c0a1a1c00284b5093e10ac2618ecb1c5613b476685251d7e1414213857d0992110a292c005091e078c00988390aee38540db94c88a0b3b3435a87670b8e3b2c3ae85971d7e15f469c8d890b9e364a276c0110c0e1814343842b098638ac4eb8005086e188430c8ec489a3014402a801108de047c16081e10c0a131c2db892114d5131e08f801108de015402886050c0e29745338a750f020782253c101094e064a24fc49f1cc2130e00886050c0e30dc00886050c0e367a25fc005007a3b2c70a8047105d05262b6852e802305242fd8005086e0042215c4bf00090526215814880b31ad43b380588023188400880050c0a54ea25fc56d0ae6)) (q (ReplayFast.packedGroup 6 0x64494402580322722011c0191389008600c89c2803f00cc00cc023101e007c00c89fe803f00840278055003e14544f740218042289c029927f12aa2354027805500a2007c2f580e312da000c05c80230a2a006440c80bd004a0fc48e4961d0b0209dc4f54021809e015400f851500320084034806700d601b44c687690046007c0108055009e20644c48025239216944c1402580323b22011c021004606644c5402392da0f1c00cc021003225b44c1933b2c5a175c4bf40198f2e006493485f910cd00663cb85f900a225b423880552c0a000c268806900ce008c012806b00da0ee40cd80192c5a155c22785a10ec21ec440f837f07021a3c21c87f527d1066e4b68003009e014477389a283330084435401f8332007c2fd9674803f06640cd84d112da01a4033806b00da000c05c819f00320f2c00f85492c3a218c1e3401f803e25b40338055009e4a4c42b419f89a225b4033806d030e031cb16855723be15220cdc06900ce5bca0ccc02112f9014e2688a1080430084029833300aa06b4033801f0ece02b423885fb033100860298055009e06b4010801f03361a740c7419b803e25b40338055035a014c3b38051033616640cf8a2f0bae291a0cfc055003e06b402980670ece25b42f78a3b0bae2962029c06900ce008400f8053015a137c395819e89bf014c02a8051033616644b687ed101e137c66685db14bd137e2f689ee80a706b400f8021031e06b4034806700a6137c0f7896d08e20154028819b0b32013c25a84c7033a15bc43244df80aa01440cd8599035a134403480670fda493c0f7886080a70154028819b0b32206402984df10261fb226fc96d08e20154028819b0b3219cc26f90511fd6415c2c085d914bd137e339819b00a2137c2b790aa89bf19cc0cd804f09be06b40348067035e07bc830467380aa01440cd8599148e28f4527845d138e4292029c96d035a4e743af847100aa01440cd859900a6013c927864b0fda19cc483883b096a131c42f819d10cb291c87f858120d5217e0cd804f00a220420cdc1ad00ce015400f885f0ece21a442f88652c5a066c3f6c1ad0fd9066e42f88652c5a01b403485bf103225b4439819b1482176451e419b80d206b4238806700aa013c99e81ef033521ce2d1804f00a24efa434c86500d201b493488130b7d21960d6933a90bf217c395c06900ce1caa42fc069004204bc4b6801f00a2013c03380ad1a2d1fb63b48a430bda2982268c4d100d2019c0f784d110ca1fb44b6805500a20f1c2fc85988e6304a41bf44d180ce01a4035896d00da134400c801f0042063c02780510e623b9c42bc0ad10d11346432896d0bb2176c42b84d11459215e4b688650bb6176425d8a2c89a301a4036925f0a822074b5a419b92da008400f81ad031a0154027805101c6215c42f81af033613420cfc12f033325b4010801f035a063402780511b3a131c0cf819907965332398c81d10ca1fb44b6806900ce013c028806b00da000c1e3962d08e20064773873090db06cc7ca486b92da17644c1486988e2391a433c06900ce008400f804f00a201ac036818f1aa20062432c81b14411c7e376871e90c717d43cb486180d601b4347804f00a228444be8a0b06d5217e02780511f4a217c42b48498dba5d22415c82b22bd20ee034806703dd18a63ea948c8237046c4b9818c81071c248f293070106129640d851081075024255929b04d21ec4384971d0b664c1c2da9407160227cc04185130a2a129435580c912d605043ac862890573ec427b91608ad72b442b58d2e8f432b441cf8a9881f7000c56740af81f602ba2c1c7a119410dc61b88e868903120454845518a6615422bcc0b913be15e229bc6e5050a160a058c813016214dc63983c723ca605229bcc570a6e479462685d3153d14de2ba8a9e816302c429b46ad8aea2ad2058c0b11932176455a4537994e02c638681870162000c41585370c8e20b229bc417105652fc3b080b100061c340c383fd07ae1ab441685372bb65b3a41ccc1718960e7c68240b181621c34baf85751056061c4164831851a0802416c9b9158102c620b916516ca1c34baf853301621542415cad30e1a5d7c1e34829ad1e11f2412c78327ad0f7e27983df15a51f2e3e586f487bf13cc1ef88248d2f0a1434b870528be0b2636c832b1b7a07d4164482589e62a62408c4b50ada43e47e881af2145203609c80e2900b3c140d38fe48fe3346c60d839f189d15ee56a8ac90af62ad2258c091190900be01786b4822f4edca1287af022d121e361877107ca2aa43f841e38962078a0efc48703bd200e24981671061200657f8a851632179c57d43b7817209b4a828785076d14162828d148ffb04540e393b68fe7263c2c5957687bf0f7c55a47e18fc23ef48c284f723051f863f08fb909ea3eea3f0c4f91c751de63bc908681c721fc7c440db81c6036c7ce479b80062a622b8c4230e020c2a0e2cd631aba2da469b8bed0f360712118cb7504622e42086c10d267a15c48e447d9afda2b4a241c0f90905101e2038b888f8b37c42078403195116ae2b785aa8f871cec19b47bf8e221c2c92b474382721d0a3ddc8cd23fd1e8632b8651198d1e5e02893508f2b1eac331478f933653ca3c6c6571ba11d3e1a6874e88b7116c5898797165d1e1e0d581a327451dfe09a93468efb000c54942a5854a) (q (ReplayFast.packedGroup 6 0x39d430588a1050e5e544098417058e52cc73c88510cc24aac0a0829106e217e42fd899d2d1e571428c869108a24f1cb70847b0ab2004454087e307bb021c56040118e9211d4008863308d900461ee91a5234242547a580111f890f760d58f411ec23ccc79286651dc50dc673a860b11420a1cbca8813058e52cc73c8851082e0ffc955814104060b343f583bd114e1fb409485fd0a3e356c1ee86f106e2378c3c38e8704de0b423c3c64f2dc22e545c685d31b7e2e1a1b8c25b043a3a4c16883708de31e1c64243dd95022a4c25a962f2fd62b4456586f10f6a1edc1ee47eda556268c0668a81153222b4b20822929ae01e49bb962f0fda2a72456ca8124be2b4444d839f2c5e22a69bb8d5b0789229e73a860b11420a1c4098417058e214433083b3042e1d9c28844c7ad7236947b181b3098d2286bbe93a684472a645408091073a497c2e385fd0ebe356c2c8864d111a226c23b8223068604e456a83970bde4bfc48e489b95622a942ea8aa0911b226c57e488ba9aa3ab2293c52715d12226a6a9653003d21fe1ba8ad4885f10bc84047c58f8a2cfa118cb7f04622daa019c033263a583c188482d905a2b4a439d1910ade40c2435d747166121a65b38a8090cf1f7c3cf8a4d2405219617f956090c7414c810902d1df6415c593849304ba00dcb4a431b95aa2b3c5658acd158e0c6c49747e3955a2bd45868b1d271657d409c8b210f02429a0e3d72f038e1a82381cae7010e2ca206acca31dd234b204ac0d50e0602523d2d13b22aa0b6c7e547798fc61e92164c705059116ae0b085aa826f04dc3bc46cb880a29e2066c0cd1c8d1ad63cf86ca8cd326f435a40bf87de02fa07cc0f90cd10d8e3bb836290c30f94bf641178fce045a12dc00304b5182e3f5860a83c312440f044778ebe4fca041d409253609a423b80830e12147417f82430f62498c03b955e8b731eac2dc807f028a156225bc80f096d1b2e202900488530a9c6324387870e1b2a1c6c1010851095612a838d20260e3c7f2438d871a0e2c7ef46938d26324a42fcbd10bb22f3a0d2c4ff0b86069442bcf511db606f47824821810e149a3c9cdbd27420c2a3b9c6e50fce5b7cb6780b10b2d1d766268c470bca316238fc1752c751b8e2558b0a839b03c40e695528d8b173c73e46c1895601b21d2c25303e60d6c493965907491a7e1d881ee8cd31b2c21482ab046d191e4c795770dca136c15585cf0b6e39f204fc38b1abe027c4d6437386e64e1a1a7c34f06f918de0e992a48c2709c425081010085170e8218fe5037a3dba27fd193211a06f47e044fdafc606740d490e089af37bc19f44d589aa135c0d981b71e0a165c7c144d79f4a165c7a844d5a1e2418c78a81bd0b2e3e52217d175037a3eda1bcd82b231900660c58018847f10bc56742258be217b458941598bc2107a0a5d761074d021e562815910322b440438ac329ea0892043c0871586052c3c4822595965ba4562414b90322b42043cc43158620641ec880f15a22b5404385e50be22b24540818709a9021e5688ad50f2612bc37786c524ba1c7c4aa83130296234c46a891305a613fc27e8379296202d422c8acb0c9e195c33486db24ea135c56680872c56047ca52823f09da0a445f98224829710bc5498fff02962ad2238cf21156911762af801e87e71c3432343698be611c21b3c18b017d0c6e561845d15990b3e19582832f310a4eb208228840f1a7c40783690c1a081c40c836706361b8c1f98293050e0b3cb2085c304510da610383f329ea33c21b3c21515890c6e21c8207901e33ec103831b103233c4a7a827b076633bc5628003278631245a9875d0bd245d218dc89519e2081e103880f19f50a4e0018ac4840f1b04677881919ee1e4c3b9865f05260d9c49188c50c260c6c60a820717610c6e1f8834b14ed0a4e67b87930d8227c44fa8bb106360c5418e829306d230541f8834b2cbe266cbd843698cbe1dcc3c986ed040e0da44a6863707ba24140b3849323a25edc41747e58aae497c54984df00051d9e0c580bc8cfb033416281c1268d085646e87670872000c20f83b306b2187c09082151042398c93c89511862478481283c30cf91d9e42b8cf70ece02e461087e50eb65d6400184230c0e1e243ef821518aa2d7c6738d1b2f2e0d0c2e6895312c234442a6962d1a09215e3b3875b2eb202e400183ff0f120fcc14386e329e6502c4a98cf111ca313c5ac93e30b9a33fcb168d0a85630ac411b483b898e20ce0d48c848feb16b451147ed8e2a1a1c591836a8f2f172466a47699a1e17a45ae476787e65872350c5b30bf9083607a86a0810711dc04140e981d243440728f1a82372234106411182224d9a00cc019023515e600c8578894f00642534149803205223b0c0191289065e00c81968e570064be8469d80323af2196c01906590c9e00c83268d0b006445d467380322b62304c0190d09168600c8b008b13006441940cb8032032a2a1c0192b650fa600c83e888cb006423240bf803202fa26fc01914f5134600c89fa88e3006450f444b803227b221ac01908950dfe00c9698866700644f4428f8032279a13bc0191285067e00c8542833700643044199803227820c9c01913bd02f600c89dc80db00640c9406b803255d2034c019051d019e00c89da80ab00644e7405380321622028c0190869013e00c89ca8067) (ReplayFast.packedGroup 6 0x7bc06c80f101fe00340a1800b007e17e40d4805905aa3c9c79e93a9092607b416f81c10186211447585ab0aee15fc0a78f0080b3002c0019205027a5a3cae2806b03de036407880ff001a050c01f84f90bf2198402c85cd0ae615bc7aa844f08a620f436e8dd72e92338202cc1a90006481409e968f2b8a01ac0f780d901e203fc0068143001600fc02c825d1e524ea41158f2a80b3000c330815f035200e40059205027a5a3cae2806b03de036407880ff001a050c01f84f9008e17e4118814f020a124c02c96950992133c2278880820b17e40828f0a8463011c2bb84211e8e4ea47a7822b83822d4a01fc5f9007e3b647678edf1dae00e40af856f0926097402c8ed1027e15dc4fa8420807f000c2fc968f006e069c2698f751bfe3dac7b4866102ce097401f856d1ee2113c2298b71107a1b744b79749010500fe24980591ec604fc2bb84210b3a28942f8897a8017000c2fc814303de03fc07880d92d1e5714035813d240a04d401f800b1dc2069c7bb403fa0a6069c7ad400b808e15841f3825d15e2000c0058efb1ebe00e40d4856f0926587c118882f10aa4ea42bb95d9029e3c340dd803e8017011c2b083e704ba000c3308af1006e06ac0d384d30462415c43193a90926200c278933d2bb2225c23c82df0aee002c18f84211c2e0a44747856d162e41320c2c1c10731050e00186611b46203c00681ef01fe03c4b4795c500d604f4902806f021a0fe41fe8e7f079a2d9471c98150ece09244d88453042e38f43198cd8821b048c16a4105837a0e62037c01d0bb209ea006c813026a17e400181ef01fe03c406c968f2b8a01ac09e9205001a000c0a1841f0846061440c812305aa3bbc08681050ffa097433d821100de40dc0d38f4680df124c03742119e8a069c81a406f8f6623b4976857705c601bc546418585160b1c73a94b32f11050e0018819024608c433087fd0642050ca6a87673029050e00181912e5e08443e2412388be0114279400d800607bc07f80f12d1e57140359205024620641fc83fd1cfe0034aec83db0bb6174c0c281430a09085e372884a8247048c2fc800303de03fc078968f2b8a01ac90281dd103220741fc83fd077a0a1c3308e7f079a1ff4006822b2e5e36fc3b382170c721e9c46892d30c6607146994217800626c422984e90c66085a115c6612c82090c14987ab045612f42884293861e1454ac395cd0f46047437a4231a072069c7a44211834a0e440e081bf07923e020fcc6a71ef9050e41e85f2827b000c34f4113a6ba174c2aa410dab6e3ca205ec0790ec501ce0c8897701221ae201ec1771429001e00380730396011433085fb08c657844d1968f01ee0a1cac987eb0d02569c211803d2d4a0434b8280bc821b01cc02280f703960a1cac984632bc2268c10894f5302900f62fd80f703de05e4310879304224834a7a8eaf2802207a003c0730396011433085fb01ee07bc0bc815308c657844d1968f2b4e1b942648d3f050e564c3f5868101160a4495583f31012201c409814109ca17cc26e82110c36065430695cd007a0434003914922b609ea086cf771f123f5c7e88fa71f7a3f4c1c788c0807b020c8bd810c800f037c0898039007a001c2348e4520962c6c823411381be11d475b88db0c76044c29584f709f244fa089d141010644ca086c5df19dd020e1cc81430bce10b2039c0450116569c9d3876b06a601cc0c3875b027901ce9ce818e808b0b1ca598e751cf20a1cbca837108da0114039818903160a1c3e787d30f8e17e42fa85b30b76171cb299555017e1dac723838507ae5a6cae683ff0a260c6a039c60b008a01cc23685b3078e020c1b88b8e8107011414388510c1652ccba8808280e752cc1438851008a5d44039860b010717d47168ccb199e172c66c407386e211b402285b30741011614388510c161444118828729660b1c02281f907ae072c48d88512d1e1984228846d0fd61adc3e480731cf239d408980f10a3207741b8860b017a497c97081f50c9a36f4086829301060714684429399d607165b988690c660b02086ce2d19960714086863315ad08c603985fc808b01cc2368231008a17f2118c2c729aa459411893a6808b072c0224231877609bcb904045808a57844d14211ab8a0a4a022d4b3058e0a1c4288e752f2a11b41c2807306e2182c73c85110b8e594c92f80bd0ebe51c4108968f09de01140ee95c5045259044bb91e50446085c6954223af9e0e2210bcc571a662d8468386ed0385020e2f585ed046101ce2fd846d01060a1c0398e7928e2171c30588510a2101ce163860b00e6085c05e981480e70b1ca59828710a25e5423681f910b20dcc7238e750c16020c1eb80730fa21fac35b87c907fe39e41c283b12e565a6c2a484330a3a075c111941080e707e414383d700e65cbc28840838c160a743f5846d29660b1c13784a9050e5e5434587a91cf221443e685e10ed616b41eb87d50e92085c4d180bd2822020cbb0812e8e9311b4a5982c704de12a414397950d161ea442883710bc21dac1eb8e75070a0eec736851b023e108a2f0c26f0fd617843e546659a22266c68545599a5a36fc3b440bd8316594c05e446d850e5e541b8860b103d0dc673a88a1100e00420a8d37701ae356c03d8e4c802339d44508e79082e004461a9375258a04540a889a300fa497cb2083ba8023))))) (q (q (q (ReplayFast.packedGroup 6 0x1473e95430a1a141c1618075217243940568015012611946da40ada1ca434413482752186437404fc3a5071e0e2c83581d921e1024e72f812501d2056c0028e7d0a1a141c03a90e5058642e4044806121fe550c0d684a901b237dc0aa809320d6005436a8465220e0b747fe4015824a03a40ad80051cfa143472f8507058601d414884a91bee024c83584f12172022403090ff21ca055400a90d100b6017486e923107560e3c3d990c305a226842e74005824a03a404480d91cbe001430380ac800b397c06c815b024a03a409890dd05060b4c254805b28be05cc26d84e1046e163400283050e16430c878817500fa09bc85c809f06ae04d49a241758d1e1a2c40c87850dbe09dcc0a4173824a03a406c94f882630a0c0448e5f0262058611b80ac82631c2c908412582b612a402d80d91cbe019c39c82730c8e058437281730b9e130c0d6813105e20bd417c90c321e2136487c81750daa119402191071ffa4d1c092906a82eb430c1698f1b04e60a4486e838b02ea0acc87281ab153d05d685c89ad10fa221443888f12866093c9a2860d02ea1a4488387b30971058672f815b02c205ce141813082c3301c283850d0e72146c13984a918c213bc178814882b7016c8818e2501ba039c78d815b05a60bc417a90c321e2058415a82b9217243940b990dd06b6027a0b9ce2501b21b042fe416181ba440c07395771e35056e88180e71e363894139815b24cd005602f805d114622944638871041250cc0f880152186118431595be82b71cdc712413184e60364098415586c20d6c7fe817321b9024e06c8e068083037c7ce831301d2022471280412b7243e2020d0c301be3e7418980e90082024c148957681274424307843703e6080c06f8f9d062603a40448e2500be017406c8e5f2c1a21bc43c887b120222e485982350cde43fc31587b3076651149aa850b00c202e423d8627084a2edc2228093050617fc26486668083442430784912186095c18982d305b63e740aa960d10f221c4480866f0cd618ac8e2832311221ecc71290c305b243c416d8f9d221200ec24881552c1a21c432e815b0082441a0adc16102b63ff46b7906a82ab0b6c7ce91090c1e10dc101829105323c6c0aa97072839010621b82570082439414b83248083095c87c90c300820eca0aac29106260b4c16d8f9d1cfa50747618d1880834424307849100760d5c1b7955d1ffa21e443889010cba19ac0aa862b238a010483542238d661a9c16582cc81bb037488180e11f39085671282712d6e17f2108c29b15210836409841e83df42a478381af183a3f520f6c241003d05de2088566827b1f1c3eb873081fb03f409e8abc81cb0d347c5403784be00dc07283351351053e7de8f7706be3e820a0c8950ef902563f5934301ea191404a4025804a061c2a084a4804b150440d85110a8a205429d871d0a821cbc39d872301720da4b298589089e259c9298a652c9d002e40a800b24a617d43f587230e6a1af4012969703aa05044b340258fd6002c397873b0e460d2c9298025041a06640a7964e80171aec40d8541001504ae1708fa705b23ec202ac0910b221662012c0770bea0d2c05c87eb0e461cec39a872f004a05cc0b683830a7604ac35e863502825a5c068830b03ea483402a93ec828305049ec81ee825705b403e8287051a0a2c7bd93e927b2233a012c72f0e6a1c8c2fa834b01721fac4d1837d02d204ac1c381ed02ee502401281f70d7a07be9aa8598804b1cbc39a872300fa00942c293e92b2a16620f6c7230e6a1cec71041778e5e1cd439d872300fa01142cc959527d2299401893d91709053e133826306f9050e1388a5081fb208455e40a9824602a41ff9165080205dc084965f06de050c07e8def09ae20741dc414381520ffc8b281092cbe0fc4aee8ad50bf60dd40c381c924e220f4416413d810e2ba2054c0a9024711c456a41098ab62b52054c1770d3e061c05483b2820b0a2cb3e40ff87da2a02051c177027901ae0358b4f16a6175c540406b8146203c5b1806b16ae2d4c2e68a8080d758b4051806b16a2291402cd62d00b1030e084980a81472d4c5b085d9150101ae5aa85eb0f3a2d4c3fc86e110322d7c1e0877510362d7417397b916b2254c4a8878911ca24248f097ab27c25a343dc826115022d740908215167a22ac599889515ba2d2202cc4c10fd21b749ce92bf108614cc275965301160474226858f086a491c1449542807f5f3c1118cf8805f00bc30284c503ea4b22006c4f909ea3f1a005d25f0a21002609a800b0006050c00681ef01fe03c4b4795c500d604f4004803f1dee3cec76e81a904224ea40c28f4c807f000c0d581a7206a3dcc81493a9030a40fa004c00b000617e40a1800d03de03fc07880d92d1e5714035813d240a00fc27c80090356069c269805920560b54aff93a911ae07b442081c12b39016627c8059206e407c9d4904105be07045a88b3919162d3a02cc03709f2011c0b384932bfe5a5446c825d04a6096441b900f2006028c14894da8013002c0019205027a5a3cae2806b03de036407880ff001a050c01f85f900b23bb477c81671dd6097427c8047000619840048577018638044bc81c11de24ea4777812329ea114a061c4932d2a175c2104009892613e4023814f1dca06f42bf8009130a4d8202cc003240a04f4b4795c500d6) (ReplayFast.packedGroup 6 0x83c315835b2d124372020c0350056430c0078e5f050601047ce80df01264342020c303046e263a01ac0150056430c0078e5f006a3e7406f90d104ca024c19c4035aaee003a00ac02b2186003c06c8e5f0e76434406f8f9d011200d405780151ead00d639d90d101be3e7401590c3001e397c4c784db0a6a163473e402b806a3e7406f90d10e7600ac01a8f9d01be4344002910901b2214c86e80410f6e4eea020c00f006a3e7406f90d10056120c85c81f3111e439406c885321ba0d6c02e80410522082443888a500b60eaa020c0351f3a037c86887c3005700d47ce80df21a2003c72f802b0e661c9c195808d00cd00ae02190dd00560b4c01a8f9d01be434428f800f00ba0364020871105ee379487890f9071608e4442890100da25d4883406d801e001488487b703c258a485c4043806a3e7406f90d1001e397c07c80351f3a037c868827105a6003c002910901b21a9c3888705008643fc6f290f900da42cc0f881f321720ad49f4406d90fa22f421384a7220e003c002910900be15b40e88447056a183c85c40438e161c1438886b30d4e129c883805b01b2397c24d87bf08f611fc333872b21f210942bb84c91ffa4184221402b806a3e7406f90d1000a016c06c8e5f0c56471424d80410d4e1acc28487bf0e0a11ec23f90f90cce00ac21285770992010c036809e808743e47ce80df21a2003c002910921ba019c14882b505720c9c85c90e50b6a010cb064067801e03649074041806a3e7406f90d1001e397c07c4035801e001472f8089008218ac8e2806126aa00d486882f905da1b3c3574035808218ac00291c5021643e424d850b08fe15dc23d84250062003c044859100c202d428f805b00ce1a9c182870521e2146c264807501020e4c8358035013f15a48834081a1f218ac002910901b2020462787810c1e1a742dc8a1521710206b85862514060eda03ac005238a211c878974f221218bc316863121ba0e2c03a8c470a0223544aa80810ca2195c3fd8c4f1ae2324203ac0750a0223544aa809f0103020463e409f863a1fec5d440819b56323a03acba5063a319a033c00f0112001402091c500c218ac9aa8e5f0fe501060078089045e001402d8e5f00ce010486e80ad1cfa550c03085070c92020486880b705220b0c03a90b9013e439205bce7d0a0e0224030878b1a420c7418c8b9e815b019c007808901b2397c0b08067001e397c35d87f280830104040c00f1cbe191a020c0d9008243c4abc8067001e022406c8e5f05fa0582020d0d1001e022411780051cbe0ffc0408715008242e413680ad0aa64accae78e0c815b022491b8e7d00c21b1428382af0f15020686882d900ce003c044822f000a0204030864917c1020686883ff045e0014184828305160204b70969b17460c7406a40819a420c745dc4067801e397c35386b30d8a0be4868830521e20b4c28680052212016c02e93bb0102019c86e4081860a43c4382870b05f20b4c06c80810726585c8354081a1a2003cb0d81ad01b214b4441885d015a55f4b098080815b4344007961b035a0364690831d177257ccb099221010341acaa68ffc80cf1edc1c584310751003e0078f1b01b603a407391030a1a0be41f0400f9e3602b400780db01d2019c3d78c1d1015019e00280e91e36036c0739103015a003c9dd881301b2041c86196e10102019c03191c51a45018e24d806280cf44243db865f21ba55041388e9721e20ecc74693dd00ce313a040d1091a521edc86e954104e23a5c87883b31d1a4f740338c4f0f02321a007c0810f663c6c073910301b603a4002910901b2397c9dd81072186003c86e954104e21f443e48291067a0b4c17c969b016e162c153851b217243fc0f990b310fa221443888f12c1a122487c861320d502de78d80e7220600148848e5f26aa43fc05b88e7039e15dc2c0811920d502de78d80e72206016c25c80eb21f1003e06c80e91e36036c07391030102001460e90f11cbe430c1c5800f04d65a0415b833d0b6e0be4b4d8c5126aa4712007c0e91e36036c0408c1d21e2430c1c587b300b6017485c81f3001e0cdc16980b70465003e86190b903e603a478d80db01ce440c0408005183a43c41c587b32212016c72f8291001e1954627835706b6183c87290f905760aa425085cf3052130c26c800305f20422040c0e91e36036c093867f2186039c881954121ba0cdc17a90f107160b4c02e9681217207cc119888511e20bb417c966901020014884805b1cbe4eec40f87b7097249d487c84d908ad049e78d80e7000a442440f843922064eec2fa812702623ff48308ac4826304b486e87b70f422aba093cc31268d04963d4864a820f09946f340ad81d23c6c073873b22050056044830305f61aba002c005002a434407480df2aee3e72033c393071641ac0b690dc802b00141f4815a800b056c0028f9d01be43440a4815b0a3e25d40ad80051f3a037c8688e5f002a437406d8f1b056a42e403382b921ca055414880432866430c049c2f301f1010e1698f9d10de21d443d884f00863ff40b4906b19c6430c17790f103b606ec0354043a0c206a4ac04015800a036c78d8f9d01be434415a90b902b6019c15c90e502aa09cc14884a900b6017406c84a708ca010c7fe906b020e41840938757109e183443a820e800b0a440ad84a900b6036472f812501d2)) (q (ReplayFast.packedGroup 6 0x4e7419f86ab0bfa01ec233807080f3003cbd0834b00420e741de88151026035ca2f871d08ee010c2fe939d07021c7c038c0c11b7e38b466a4015801e2d9400a80d726b24c44145870f061201e41ca4015801e2d9400a828b0e1e01b618880412c82386200ac06500b6003c8b28815101e0054035405b80ca00841ce800f102a204c9ef92c500b64a9403e8077262258e4bd0833d16ca092403891651346576c035867d047e01b2038c08303f604ac3d240658ffa0084007881300ca01d4044965f00e10226032880f016225dc00788130042019403a9165102a01c41e7870f06221334020407580063a82038c065001e2d94010881300e201d45498ea1153e2b345689165090101d60328071001e204c40a818716ca000c8b284b70d86174c2aa8c4d17ba34443dd8d0c80e320540c397eb1a1e174cbf34065abc2003c010839d0bf62d94409880f102a17e4330968f00e24594b3d808900ea571471c82490d1e393c23d95dd06ae01940468a9310be05bc1ce82551c9200e40af81a71516087c5598cad257215bc4278e30811b204c00780210bf617e440a8b652d1e5714347866100e24594b3d95dd011201d471c847b04920e74727806506960e04049882b011a1c6c7244093865e08fa046c81518a6003c5b288132b8a1984b47807122ca59ec0448e3904921a3c1b28c89189e086c3b3817a80cb2f5c623816f073a0954724803902be2a2c10f969525d20194269808711e237d479785d72b7a0d92044c34b00420e744ce95e100860e02038c021101e204c0154021806a008404480b9022e003c8b285f90bf6203c40995c500e24f1cb2f80432bc21d02038c99d16ca1984b4795c500ea11ec9e382490b321f84038809317dd022601087fd0042204c1d98035001e17e42fd880f16ca1f9c04489770d024b74ab885510a2102265b286612d1e01d423d859901261f8466f407596ca55c471f407188f6166404987e11ae6318c5928b6e80831c3c9384021801e0084038880f008206b4b1786172549016eab892a48083016c407806b0006061c0204063a54a05f2020c8e1158900860078063101e024402095712f421ebc73e95ed01ae008419d404180e2203c40a80630122003c02d8075000602c4af680410bf901d63b2809116ca035c06795431ab64b7403c80770bfa09240608c53011201d409c808d2112178c686408d82722c9484485e317f902265fc8dbb164a2e02031d6390c6e204c40a800f05161c3c5b292ab07b24fcc3c8963900e2016c4078089011a17f428f8063012636346c78d931b2230b4375878c812704dc84390890afa420a046d639102a030467a408996ca20544078813186202242d180c11a52314c6908d2b2e6a307c95d87bd0c061f742a68934811317f48bd80f50fce13642508a1d089e02c433040818102488c981868e810312ac25485fc80eb2a0409a83f480e3016c336406d9d0601b40e081b91f1d01b67d881b521a1016e01a806b001e2d9402d803506962054409806d012201c41c0810f031e4b74b19931080e302448b296e728764ddc068828b0e1e0c2496e9641017a091a037c34b08d501b602d80350696003c40a880f102601b49ba846a80db4594b17806d00de5e84b29876700ba53541b78d172d0a0f14aed406fa2ca0052036c28b0e1e5b9c1864015866e0054364405b801e2d9440a800f006a010c409805a80cf08fc364405ba2ca016c35986bb079e202cbb487af254a025c35d86612902054408781972876576c02fce4700ba2a0202dd165066e1f9c929836d06ee016c02f83f5047e45148a481b9218d017e2cb95db2c5e01dc962405b866e2a041fb854a8087003c8b2881505161c3cb41821b04422d9438787c1048e38da01ac80f0539008641e8510801f105c0108813101e2054404880700d60f441e583d3082e10541ff87e700b6003caa195f926ee1d946ad8045287617f411f873108be252a007c3cb07a6105c20a87e700ce003c9ba863d258a268c2fe8b371d42010c0228034801f0f2c20b84150fce017403683b3001e02e42d6805e80db58bc4d18ea080cf0f441e583d3082e10543f3812927be043c2fe804300ba017c00780452c5e148459b98291d42050c2d0405f8be65904304405d866e08fc5c9405b80be0184378805b0086017441d4061a54a4f7c08a92c500e2033202dc05b034606740db96bb27be3db202fd5431ab6033402ec1290bf9016e02d85fd008603349ef86f080b718f409488332d7d010e11b8f8c80830304bf54021902a105420b96af0042204cae293c7101e368c1e580072bba00ac0868035847e117c8a1402b80de3a82010c813082e57149e388070fce02e42c983cb13450056089823e802308fc4db813a801f10541d9943b2c060fbca438010800b005406e800f1c4a001415a9576800b003c00a80dd01123894002805f01b2397c85c95770156263c2cb8291057a0aac872802b21ba0d6c3cd834f06fa0d340c98d490042109486185b72866034c43784f10a1e231c87f91c508c100ae10a8015801e00d43538e5f00821acc3628f9d01be434401590c304ca005406c833c806b010401a82910056430c00780052212017c02e80d91cbe03e486880df1f3a02244c7806101a656e426484e309b614dc15890ff09e243e41c390e5084e42e4b9684990c1e230c464887708c2) (q (ReplayFast.packedGroup 6 0x594c02081d503a6061c2ab8115051e497c04c802b002a01c440d873b0d363bf403c83b300ea0fe41ef916680f31aec0c9844b04262d6c10083fb06a901c60c38abd1cce4d0202ec0430bea17ec8f29653008207540e98145030e155c08a828f24be1ac435d802b02462e64001859f061a137c0cc966f0f5610e440f4043ac5a155c3f480430056497c0c384d1038e0604038881b00ba16c42da85f9048a558c46e80790006137c2a387b12c4a02044c781d71c8e4d041fd87190745020635881db083a0cb45a2868d0e7901e656283bf0baa149a02ec0711036010c0e384d1030e479401585fd0ffa07ac02e81cb287a5114a0b8ff9169a000c03a83df0246459a038c043038e061c01580150de501b600184ec8087010cb9787fd0d41010e02187fd00cb18f42fe40438aae477c032806d008617f42d180151a52314c3cc83ff0056207c20f976524be05946df86ab2752504c5f987f712a63b543b793d480db010c1ff962d102a107c21180650bfa16c42da832d1036497c011873d2ac64ea431489a30d2e54940668a8108be3a8449b4065ad1e01762ab85f92ca6040a021c0430aae4794b29968f0bf2040a021c0150bfa16d402195af1d1a09d4a1d806b00ba497c8f297a10e7a2e0c6298d29047a3e9202ec0150056497c39e8c531a52103c44c405ba102435c0d99174808717f4021962d007d010e92f80992ca600540b2881b18a634a400b8dbf2ac6010c5e58ed514921a12021d175205a43740ce8374802b0054355925e802b58b402195a7002a5cbc38a8557005617e42fd91e5290606542cc95952ce6320caf0805b010e03f456f8ae915ae332c5728187076a17c4540405b80b6332c321805d034e41642b6904e80bb3d842b68f5880b7175c61b8e0920aa069c7ae4043802a5cbcb16802b23ca594c02095630bea010c02d805d0bae35b4291806d197501760158cda80b7479400a96530082010cb1685f52ac65cbc02d805d00e2176c2eb856505d2148c4e9898f2a4a019421c8003093d01c62eb806d0a463372036c18713a6263c0358065898e06746fe405d80b6479400a96530082010c2fa95632e5e019402e81870bae35a45bd85230be225d40ce905280cb175c637405d8bae32dc20286cb00ba0f946d7405d8f3e49e44a891e10d960f0c1ec83411841016e00a972f2c5a335cb16801523ca332cb2980410086497c12295630b461dd402d8c5b00ba061c0118b410be2221c9a382e70c9e5494b7f8c4e80bb58b400a972f0c29016eb16801523ca594c02085a32e5e016c30a802b00ba2fcc047405d8e2a207a02dc6ed19961dd400b80ef081e32540c3806a808758b41ee40418aae520c2cc8b850bf9005638a80350e2a58b42ab925f23ca061c35881d52782005404380fd15422ba455b87ab10321b2c26f87d8802b075492f86b12782074c3fe80990d56061cb2991e5028e1c54b168557000602e426f81930f2a1ec4b1285950bfa3e34733837f002a0b149a3934105ca1a1c27d8dd91d6a160a00ace67002a0b5a01ad62d23ca1ff431e8a1b258900ae0088815101e204c015803504a232046248c99069201040218cf316ca0ffc20c82a5090e2b12021cc491932010cba792f90549010e0638ac4808300ac008880f1026094464c8c4900d6100c01a87710692205464086c30df900d6015881319ed00ae008880f102609443bd8035087602c4035802b18aa329462f8bbd0ee6010a015c0111026203c12880410022204c01a843b23ca00aa01ac0350022203c4098251102a32042e581e500b612b4257925f0c2a019402e80c707d501964098011101e094440a8c810d86016c351877b18aa32941a4856b104d016e4098011101e094440a80350b9607943bd805b00d6019462a8ca518be100c5de85d50c2a58b430c8f2d254a106c9544065902600444078251102a320401a804300bb01ac2e581e52c5a3cb406092a50b4a42ac09c85d9153d016e1288c810d86172c0f2805d00061e6c568805b0f5e5d3c3f28835153d017612885cb03ca134405c834d0d06031c568805b9902030479682510d86172c0f286ef0fba1694aeb8ec70d9a17545b287070f5a5e3c30a84190d4a019413e82a4806b0044407881304a201044098011101e094401a843b00b601ac40a8c8100ba2d94bd080c71e5a2b44aeb8acc80bb204c008880f04a200d421d805b00d601740218065ac5a1ab202ec0111026203c12880350876016c0358419054a201c1ff84d10052594c40a8c810d861f9c9fe861f0af2155c2ba849c80b717b42f38f2d03ca58b4021c5d50c2900d6008880f1026094401a91e50083172c0f240358022203c4098251016201ac79685e303ca60bc015d1df023a4b746bc8011102a203c058841b102632040608f2d00d61694c04848b0bf612d2010c1830265004601a8010802b4d1c16284fb05c90046010880f102600ac007805b00ca20544078813002a4b74ab88011012222a41a58021073a010c0c7810f0701004638692dd16ca5b7c008828b00d900468b2833700222e4c0354015801e459402d8065077a205400a8079008201c440a833716ca204c03584b7172601742ec846e80e336fc629806b08162f8a020c065002a01e400796530ece53540c480692f42459405c8b65077a2054409870f0622010423b804304765da404097f12cde) (ReplayFast.packedGroup 6 0x62c3ea805f0516564c1638e471502117c03394d526ca041405e801f23a6261c15184732621019e3f483d10d6e01cc17f8c8480bf061c913937526ee019c1e99593008a017a033c18726ee489c9ba87c90fd21f442d6818b29aa007c2ae86b707aa564c1638e4700ce2a02039c76b0abe15740c58831003d0156160822515f5011e00a83e2800338d40d6800100e60152000d09d1c6a06b47f2800109aa418c33081b71f06011c38e85390a6632342279096808f069c04d909d1c6a17f40158047191a5af484b404789d220f45b884a32a3225bc36e9749100100067f28087035a3f9400085fb213220140d480f701164234913921d008d021e84e802b0bf2426c2b78b070bde17a457e8083801633ba02ad5e1002a42740d69063282e558c0db80771f0600ac98885fd15aa015429985ef111901ceaf08082808f41c4023842e800357847f286611c6a01cc4ce89770d020a2c38884f11e0a17ec84c8001212e5a3c4b7408389aa0684831404784b200ec7c180e1213a13e40db9063008e17e484d816709265a5426484d32b4e215a040c25d04ae446a03cc3450fba254c4a892fb10461a52038c015302901b600a8b9b0272324a02ec34d0da5014e563823f22a641ec2bf9154801b46b40068fc909f646aa024c0b900a64592021cb03010e332a017c3dd159d005e22e91de802b206c015881911ba005400b806d005e34a46818043017210e41f895e92c3a2eec6bc8cd5159e012404e8f0300d6061c2e88d0e80870ef460f80fb00d61564207940302721d144a9402f80da005c00a88190056028446e86ed00e200bc36d878929ea0f6403c80810ff6254c041806b081e010c02e82068087010c54c40838f36000c021c04315a102061d08003171d01e6015881911ba01b400a80a100f249e40c3840f00d501e601794f507b2005446587890db601c4015881911ba1bb403680170fbe02844aa89531226227444f80791426285c6108d05177a2b441a186c7000601ac2078139258e0e5c129848f04f615343c18825166a283410282030c462d1c327831d062a52c48f5880280f3254c021879b182e01acbc38c148087242444e88b52d160d8a017c81900e2005c0218953005e242468d87f119fe5a34678404380e200ac40c88dd00da00540509279081e01ac0c38042805f01c403680170056206446e8953121201e4001806b081e0204610802f1a0902064a98909127214c4b2188390b4a305203cca992c862b42038c06d002e005440c802b0142237405c843907e257a41a588952c3a08b46bc83ff24f201e44cd8bbd19ae34140f18d11030e54940388ad080f32edc67f8cd103c6342c0c39525159601c67b2806a80db005440c802b0142237440d8c5318aa01b4015881911ba206c6298017189631540388c4f18122a7c001806b0bde603c6244071981200ac40c88dd1036314c00b8c4b18aa1b6c3c48a9f000601ac2f797b912a6312409097aa802f00540058017189a2a7c2e6820680db10e41f895e90696225411683ff0f1e313a00bc00b002a206c03680b907e2587400b8071040d005e40c802b0142206c00a806d2bd20ffc46e927907e2005c0058bf30d7e0d2c33280b92c3a10e4103853f0b925a5c6688cd7027622da038c7971a1d01b600b800b008700540218206802f002c00a802b103223743ef881b112a232ca7a83d9040e005c207840d00d6050403a879b00061e0c5678ad11592153c6608acd0f62032c3858ac32ea61794327944e802f028446e801704fe017693c85cd12a610b460c889d12c9005e5678ad115321e8437692790eee0d0c07789530ade506200ac02b00da01c40358819002a206ca7a83d900ba237400b807919365e1c1ac407180f22064015807080f300ac40c800b1c26005440d94f507b2017403688dd002e32642e684ec80db2064015881b002a53d41ec805d1dea01b45d188dd187e13b403c97b929e610245cc806b018e002c709875d0ba25a9c6224079987e2374376895512a247848f4806b018e002c7098add0ba226545cc8c4509665a9c3a3406da9ea0f6446e843900da13b40358e6329e6254c4a8889d23c201e460483c3187d01e646e8017181a0e7c4b2835880bb23746528c551a5210145e186ed12a25f148f0805c802b00ac40c88dd103600546528c551a5210145e1895123c22c1402ecbbd087230841e184ec802b00ac40c83590056017440d8ef51032237400a806b1cc62f24a79401580f2206c0158ef5103213b406380150ced01e640c802b06b101b621c806c80e3031c276405d993e5d9462740439036206402e87df00861e6c0018ac9159e2b2c568854f0c02197c4ad8a9e80bb00ac6e940439032206c03580430b9a343c60c8d0b1a225e943aa94f2808700ac5648ad515322b3c5658ad10bd2603a020cc3b021e022c3af921f186201dc05f95da806b00ac40f402f9a6233dc68d86ed0bde153430088668017010c2fa85fb23ca594c020805d006a206c40e925f2c5a03ac9ba93df2686045404c86b10d761aac01587e91f1a19a4038800b00de0f2c017807900c22a0456a8a9301762b0457c85d515d501e653f867d00d501c69ba93df00e20b149a383f5030a0182038cea122f62b1202ed25f002a155c2bb805d0f56207440c84df00065c4c58185d51651017602e962d00863e342fa85fb23ca)))) (q (q (ReplayFast.packedGroup 6 0xbe2d180ee805b072c8b2402180da026200fc1bd10d9003e3f581ad0cc21bc441d808b021e30ec020801f0b8e1aac35884bb0d121d2c1054005801e00141d683af0fae20740058021016a17f40cf85a1005d008601087d70fa21f24002800f0016207401583ad075e1fa43ea802d27ba00dc1ec804b033e1684bae859b00e6017c021841f262a02ec02a875281131fa422e8578806f001401680210fae1f443e4800f103a0eb41d785fd0fd2067c2d085a7001600ac01b8073083e4c547c6934080e70fbc7c68044805b1f5c3e887c9000a003c3f4800b023220741d683af0096067c2d0807301120234059802d1c8e0f2c38e837b00d502360058037805621fc56a82ad006d02263f485a680e71fa406b85ad0e3a04bc25a84c70ade0232025c7d7001e17f201bc02b15aa2b1455380cb0a5e44f2016c02b083e4c540568047268221cc56240218fae0014007881d075a0084b3785fc80431f5c002800f103a0eb4010833d020217f2010c7d70fa21f24002800f103a0eb41d787e9064e00842688c29005a12ec372819f0b365d24273804b2c52029c2248672805b00141d787d527ba1f5c3e887c9001e2074015802d05ee459498a8036805b0ca43eb800f0bfa00b403540378fd2166caef803708aa01cc021403789fa012c9a0402d8fa21f2400287e9001604643eb800f103a00ac1d78a1d0b360e3401684cb268e010c1ba8073183a2042016c02b1a122b5467585ed268d008600287c90fd200c4014964d0af20bcc2e2869900b9003e00787c9000a171426f400f805a003c3e887c9000a0ebc1d690ef0cc600c43f480210ca61f5c3ea9227074e5a3c2c9802b01e203dc445836d2c4201ac01b80a900e62b1201bc4e9005600dc1cd805389d20e442078e2d188900de2e181a710ad00b600787d10f9200141d783ad21de198c0168029006200840ee87e90faa00cc05f828d244e05341d3968f2b4a164c015881d01e2108c245811f0796259c0fe821b03f20c2c22996d50dd200dc044806b00a6314c2208e0f0352385a044c02b0735014eaf18ccd099638b201bc02b15022b5456381c301a500ce015841e801f003c3f48005075e1f440108653075a1f243eb87d50056207400598052ca6171c2d68593257a57743b3876b031a083498a80ad008e025c4c38053172e069401b400f804200141d787e90f921f443eb87d527ba00ac40e85fb2ca6171c2c99227029a5a3c95e8767134a03dc11182171126083498a92e100e600340218633001d00860108033050a1342019c021000a1f2435d85c7030e1dac3f480ad0cb607dc2684021800a0eb41d787c90fa2594c2688029005a43bc33181cb030e0724af08089015a011c6dc8033060e00840638a928113207406d86e509a21f2404487e9000a0ebc1d690ef00ba0f640e4818703961f4433183ad005617ec3b080b5247e02a456a8515001a2ae457a86cb1545036e26887c90fd200141d783ad21de01741ec964d045e1f549ee95e1030e072c3e886632ca600a42bc87d7073a351401580b501522b540398aa50d6a2aea044c0050f92594c3f484d1005217142bc4037804242347e08f432322465401b914c800b00140c38088802b00540e240d9802a223206bc01501fd035600a886a81a7005444d40d1802a1a4a065c0150e05007600a801c818300542c340bd802a121205dc0151d4d02de00a84f2816b00541e340b1802a39fa057c0150a2100d600a8034815b00541fd40ab802a2ffa051c01517cd028600a8bfa813f0054596409d802a2b4a04dc0151b65026600a8dc2812700546c3408f802a358a033c0151a5500fe00a8d3680730054373400f802a35aa002c089001e0f2c00a800f0fd20ff41d8800526ee4c443038027802a00fa002c015001e02241d89227079a0f3c3e487d10336019cb9587e90d52155c38b96532afa1f5c2e285ad07fa01ac3ea87b3096a0dac04785fd000a4b8421995cd004e5b6a002c4c70ade054c24b85af11d223f43f485ff0072062c2e091fb02de5d8426485dd0cfa06740d380ab057e48d46f684d525da037c7458004811f0ec491384c70ade0ec49138ac5034e125426a408d8bfa067c2d08f8d1a2e010a044c01507f2003a043c01507f101ce7c9856d0ade40f2033ca152b46080202fc7f51c8d003e015800e807b12c40c6400f802a207401e800f07be1fa43e487d10fae1f54088965300ce028c02f4067802a1f243f487d10b5a20740079653022200f41ef80670006380a033c7d10fae1f5402fcad52e5658845468abb16061b2c552403d802a207401587c90fd21f442d6800f07be1f5c09696532b221adc331803d023217f402f8067031a288c98a809126822de454040678006076c56395bb05c5017e00a85c507be1fa420f81d700ce10740018333023e600456389b305c5003e3e887c90fd216b40c58889030e4dd402f803d2e561f443eb891b0f921fa42d6881d03161f541e886b70cc615742e2801f03ea5734092806700e6061c007842280e700541ff84150bfa01ccb428e4708be0b8c5634073802a17f402289b10b2e18448fd80731502096c1718a8d16ed01ce64284c703520c6a033c3b104da3c4c19f82b705d5017e40e87e90f921f441d885ad00be019c1e8872d00e61ada033c18b1111017e00a812d030e20741d8922726ea1f243f487d10b5a) (ReplayFast.packedGroup 6 0x8401180b50025008602186fb006e035c009cad10bfa1ddc017400f804a02c40158423006e02ec04981010069000e012800300d60ffc1d9801d0012008400981bd001e04940304021804a000c02240139ed606a40588fb4801f3f840d480b120fd00260128013000601ac3f5801d0766003c004817102d640b4844803b1f7a00840d4916c8077165c2b04021837602c48ba401b80d60304010400f804a0ecc00e8013000601ac3f590dd001e06d40d88fbd2112165c8fe824a801f0094009801d0766000c0359175079601140074013803600ac012801d153200dc00980d50176104c01d401380861494041810927f6254c44f804d002608bc9c18a9e809b1bec55f8ad08027010c0848083006e2b443278a9f27f6254c472889f00262b34069864901f2116456389971589006e012801d15321fac01b80430a4a0dd43ff8953113e24245688777087e193c0268a9f0686006c11780f900a22a4c0098acc80a303ac05d806d26860472026c025153201ac0218ad106ea14943ff8953113e2b1c3a18a9e8093069c0d480151e9101161e587eb0b2e011201dc02500062b540c38023052200741d9805101b60124033835100760b4c9398057018a074c0e485fd068e1b8c0ab85b514e643748a4808103d100ee1348003035a5b7408480df0c8245c48a291170ec245bc076803b04ae435c026815302ba04d48124067850e0a4415f81f5022202840848f3722e2451405284d3102e20fc0e981c911be45d484090d70a5217ac0424051830e03fc0574049804a0ecc00e800315aa008c08982870fd6036c024811700a2015c0bf8609131d01469c480a10212451440b8e9f1cf9012632783b3003a0afc1379601045213a471e80fd02160932011c113009202b4a6a8023015d0126143810d01d21fac065838701ce193c1018035043207d400385fd0b4601242cb811a80930ffc01280030826020c03a8ad50a4a5de44aa89531216242439f809f2cae2c7a01ac7eb019603a4143810d070e039c1378025045203f421e8113004600d40bf8609015d00d6143810d01961fac2cb94e30235009614387eb07de494c01b80cb004a027408680e9273e012401a85970146044c0738051011e056431f806681470a1c1f7810124a500d601b83ef013a03a410e8034813b00dc1f780a30176023c01ac0352d6e558c4d1408f850e0fbc92980fb084500b61f7802d000e053490281711345021e42d8f08807b48a423981ec806700f40918032807b00f46d1809d0246577c0c88087016e5a3c00485f90056054c0b5812b00b2569c22785fb09e24c548c99191231e42347a1918d0afe0de4047412b810e027401e8123016e00240b5802b00d625dc98a84fe807b021c09189bd013a01ac05b803d091a165c642403d813a00f40438e46807b027405b8087024601ac8fe810f007904a60c89809268602a2093c01f037207047bc412582d6002204ec02b02422ad4091806b013a21842bd41238056000c04e8ab50f362b5454a8a9e80830e6c0204073801601ac03980550bb235942f78d6c8243002c023401d84f600742ec8ea080cf0a04033411f8e2a052a08ec50300cd00960128066823715c40334095812a019a08cd74b00cd045ebcc8066822b0b3c03341138b0a019a049c09300cd0446959806680af015c033410daf2a019a085c71900cd03160628066820f1c54b3741058e2a53ea081c2a100cd0406380806681ff388403340fda802019a07dc81500cd03e6b62806681eb154c03340ef8b52019a075c5ff00cd03a6b23806681cf57f403340e18ce2019a06fc67900cd037640e806681b71cd403340d98e52019a06bc72300cd0356382806681a71bfc03340cb8db2019a063c6d700cd02f638a871281770cac03340b58e76019a059c54100cd02ae29d806681470cc403340398e2a00e2050d1650ef9020e54994890145017e05080b3016a017c00580aa80bf02d404185d5016a017c0058bea80bf58b402f8a92816b17a403540a1814202ce0158be8814301ac25f85ef0be202845f78059199a13242f785db01b102b6a6a93a706a61822054c55f0b8d029e0158d08813700ac6754019830e006200fc1bf003d02661f78366812f1fa42d6409385120b22026c04d03bd023e073827880cf33d403385d9159d016602c811a811b3214b17835d098d011660e80448117288c25e40158c66005404785d7013501e6137835080e702f4049406d8d765f5a02fc5d92bed00d61f7802d0069017600580b4806b17f401280348097031c023cac70ac62ad404e8ad5008e2a4c02586d11521012e55a8563008e2a4c203827d15aa1e7404e857700962e3c2f58ac3158a1dec2a6977912a201e48f08a990baa2b04b2997b300b9012e0238a93156a158c56a879d14ae25448f0840700961d34917404b808e2a4c55a856315aa1e74804809d0fde011c5498ab50ac62b543ce8a5712a62b142a6804a80bb1b943f4939d0a661d7cb3b805d0111011e04e80470e49012e3bc8a9e808f1fa42b18ad50f3a017c567804b0e221304023858b004d011e04e8ac50ef62b5402381232eed012e567856315aa027455a8ac307ba49fc4a888232baa2a640258a9128822b12025d27f12aa2444a578acd121e60b4025405f903a10aa025d6e31595010e0158ad480830354583400f80c2003a01bc7150069)) (q (ReplayFast.packedGroup 5 0x3214378829b008e0074548401f802e06b401580010bfa0374b29959900463214012802100321bc400e805508b6010c5618a912f2e1f7c37c801f01c60a6c14a829f12aa058c0d781ef1c225c7c7e940258056107c00e8eb92bb5008e0d6802b275100660d68ead008e345c33a810f051d005e00792a48003005c0008036802f003c00580ef003201dc9bb80170dee036403f8031020611f41208dc52b99005e07780912ca6005a00cc0ef020602ac00092bd23ca539c2fe400f80ba061c090400181ba130400c925f005a0164035800f017200a401295630b7a204c3f495970bea1f1cb2991df012e5af43b6876b0122165cc048023027a032407983cb006a017c0178177000100d69a38a7f1ca100be0d981bf1e2a43a46468e2e805b061c025400f8982006492f802d004a594c3b68033030e062c01180f301921fa42cb80dd00d600a4ab185bd1026108c017804314fe003c728402f80d600cc3bf80cd02ee017a016c5f5004900a63e98025803217f48ef80050ed651c40128029282e29bc2d040298032204c2fe84c12ca6497c01483330ece01ac09492a5083e004a014c4c124be00a40258eac805300a403e80250032477c00294710c9e1d7c40984c10bfa02a4299853d0a3e594c06e925f0fd201a40c380bf00d619640168eaf04360dfcad5806f06a24adc432802f006a010431980c0806b19640358deb0e421352017c04306ea37aa016c03903fe0412012c01923be0014a3885fd0982594c614925f006630c43b3818700c614f42d08b0b00f1008e7e6804f0186033a00cc5fb003200cc005804700ba577c75684c1004603c40488fcd01125a3cac340238032002c023805d2bbe538428a8709105100660c380190b66594c0114019804a062c0c484c10fd217ec002965323be479403495c52d1e1d9c00c875f28e2089c078899d1f9a1c4401e95ab06a23abc4c0804508510096b2980dd0ece162400580230696578402c85fb000a00b48ef838128e2086c11380390c0a2672011c5f702f24af43b64021a74636740d981b71da1007e3a8884c8027004c093801f1f0606dc831401d81ba000a009c0871f49002604684c710662a62001c003030e01c2001c003004a0ecc00e80090fd60084011801d076601ac0098597133a25dc30380370bf6045407a810b023a03841c240238012009400e83b3000600840e6803701960254032402180d600843fe80232d8e3eda011c1c103723e42010c42f038206fc7bf401380b606e428b4003804a30c4001400f8bd217bc563800b1591000e00181d70089000e01280b1001e072c209808300060ffc01580251532007401b80430df6) (q (ReplayFast.packedGroup 4 0x1acb298479089e00541e5805300190056af095a712ee005431980491c5a4cf401f400d802a5762003c00500220102002c013001e06240c5801100125a3cae2800b027e00044bb806b006e4e7442384bb2bc21d643b5875f0aba17ec3b38017000a577407b85431d0a17cc04c87db2b5a1ba430e8eaf136202f41798301000e0f64006809b014e03442f6880c801b01ac0008b3b0032304c2f880e3001a006c361902f298100660358001003201cc18b8f0e803317c4071800d0376053a009c00f03160024b4795c5001601ac01b81dd00020f749ce84bb0eb21d7c2ae85fb002e001407b85431d0a1f6cad680430c9e3abc5638ac3121e578c5554009801600ac007801300120004988871d00f601dc2fe80dd0b7d004e0008009001e517c38e931100f6005c00983dc802f4e7442489a509d1004e007800100121c742fe931100f6517cb2984792ac60b949a389d309ea01ca004c02b001e01ac00b8013035a4ea400f9563002e594c00c818b003a1a14004401d803a001401b4019835a011c0108018803f005c00981ad003a17f49d4801e804320cc0f384c6803f594c01b8005003e1d9c011874f01ca041c5c99685190a00843788210804730c4004401faaa2004a00ec017001e01ac009802b002e06b400f80b31f1a02d45c993a90042) (ReplayFast.packedGroup 2 0x71001e00242fd80010012009c06e80c7273a0464b3b855f2bba000c0c64001800a00cc0078ead2bbe0024b478001273a1d7c2af80890bf6022a000c00f001200ac002800b000200dcad395e1008e083498a800c800b0024007968f000a001caf08001023e569c00980110016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34107 : (runProg 6 (evenMask 217) (s34107,get4 s34107 0) p34107).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h32 h46 h64 h77 h78 h91 h96 h106 h111 h112 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34107 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3235 u64 64),Z7082,(R u1 Z4 1)⟩,⟨Z859,(R (R Z4438 u32 32) u96 96),Z859,Z859⟩,⟨Z1564,Z5301,Z1564,Z1564⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6034,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z173 68),Z3503,Z7239,(R u68 Z173 68)⟩,⟨(R u53 Z1043 53),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1817,(R Z5487 u91 91),Z1817,Z1817⟩,⟨Z2707,Z6458,Z2707,Z2707⟩⟩,⟨⟨(R u68 Z379 68),Z3756,Z7472,(R u68 Z379 68)⟩,⟨Z1173,(R (R Z4862 u78 78) u106 106),Z1173,Z1173⟩,⟨Z2002,(R (R Z5620 u32 32) u96 96),Z2002,Z2002⟩,⟨(R u117 Z2834 117),Z6753,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u77 Z638 77),Z4080,Z7713,(R u77 Z638 77)⟩,⟨Z1338,Z5025,Z1338,Z1338⟩,⟨Z2198,Z5731,Z2198,Z2198⟩,⟨(R u57 Z2955 57),Z6907,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3317,(R Z7115 u111 111),(R u65 Z25 65)⟩,⟨Z905,(R (R Z4464 u32 32) u96 96),Z905,Z905⟩,⟨(R Z1603 u96 96),(R (R Z5349 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2607,Z6127,Z2607,Z2607⟩⟩,⟨⟨Z250,Z3577,Z7266,Z250⟩,⟨Z1098,(R (R Z4801 u78 78) u91 91),Z1098,Z1098⟩,⟨(R u68 Z1857 68),(R (R Z5516 u32 32) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2732 53),Z6538,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z459,Z3827,Z7537,Z459⟩,⟨Z1205,(R Z4894 u78 78),Z1205,Z1205⟩,⟨Z2031,(R (R Z5643 u32 32) u96 96),Z2031,Z2031⟩,⟨Z2891,Z6809,Z2891,Z2891⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4201 u32 32) u96 96),Z7757,(R u46 Z667 46)⟩,⟨Z1403,(R (R Z5075 u32 32) u96 96),Z1403,Z1403⟩,⟨(R Z2241 u111 111),(R Z5775 u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z3013 57),(R Z6956 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3382,Z7140,(R u68 (R u65 Z63 65) 68)⟩,⟨Z956,Z4548,Z956,Z956⟩,⟨Z1729,(R Z5423 u91 91),Z1729,Z1729⟩,⟨Z2649,Z6226,Z2649,Z2649⟩⟩,⟨⟨Z304,Z3637,Z7417,Z304⟩,⟨Z1120,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1120,Z1120⟩,⟨(R u117 Z1911 117),Z5557,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2754 53),Z6654,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z518,Z3873,(R Z7620 u111 111),Z518⟩,⟨Z1235,(R Z4954 u91 91),Z1235,Z1235⟩,⟨(R u112 Z2070 112),(R Z5668 u106 106),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2916 57),Z6837,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z725,(R (R (R Z4320 u32 32) u91 91) u96 96),(R Z7809 u111 111),Z725⟩,⟨Z1469,(R (R Z5126 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2295,Z5815,Z2295,Z2295⟩,⟨(R Z3077 u64 64),Z6992,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3465,Z7192,(R u4 Z156 4)⟩,⟨(R u4 Z990 4),Z4620,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1788,(R (R Z5454 u91 91) u106 106),Z1788,Z1788⟩,⟨Z2678,Z6342,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z341 4),Z3708,Z7444,(R u4 Z341 4)⟩,⟨Z1146,(R Z4844 u78 78),Z1146,Z1146⟩,⟨Z1963,(R (R Z5600 u32 32) u96 96),Z1963,Z1963⟩,⟨(R u117 Z2787 117),(R Z6728 u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z561 4),(R Z3987 u78 78),(R Z7675 u111 111),(R u4 Z561 4)⟩,⟨Z1305,(R (R Z4989 u32 32) u96 96),Z1305,Z1305⟩,⟨(R Z2131 u106 106),Z5703,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2938 121),Z6876,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z780 u48 48),Z4386,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1508,(R (R Z5242 u32 32) u96 96),Z1508,Z1508⟩,⟨Z2413,Z5962,Z2413,Z2413⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7042,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u128 Z3246 128),Z7089,(R u1 Z9 1)⟩,⟨Z885,(R (R Z4450 u32 32) u96 96),Z885,Z885⟩,⟨Z1569,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1569,Z1569⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6070,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z202 65),Z3531,(R Z7245 u111 111),(R u65 Z202 65)⟩,⟨(R u117 Z1062 117),(R Z4743 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1827 4),(R Z5500 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2714,Z6474,Z2714,Z2714⟩⟩,⟨⟨(R u1 Z395 1),Z3778,(R Z7486 u111 111),(R u1 Z395 1)⟩,⟨Z1177,(R Z4868 u78 78),Z1177,Z1177⟩,⟨Z2009,(R (R Z5624 u32 32) u96 96),Z2009,Z2009⟩,⟨(R u117 Z2844 117),Z6757,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u77 Z644 77),Z4112,(R Z7724 u111 111),(R u77 Z644 77)⟩,⟨Z1344,Z5034,Z1344,Z1344⟩,⟨Z2215,(R Z5753 u106 106),Z2215,Z2215⟩,⟨(R u121 Z2977 121),(R Z6914 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3351,Z7122,(R u65 Z29 65)⟩,⟨Z914,Z4472,Z914,Z914⟩,⟨(R u1 Z1666 1),Z5369,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2611,Z6150,Z2611,Z2611⟩⟩,⟨⟨Z270,Z3585,(R Z7280 u111 111),Z270⟩,⟨Z1104,(R (R Z4805 u78 78) u91 91),Z1104,Z1104⟩,⟨(R u68 Z1863 68),(R (R Z5520 u32 32) u96 96),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2738 117),Z6582,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z466,Z3833,(R Z7575 u111 111),Z466⟩,⟨Z1211,(R Z4899 u78 78),Z1211,Z1211⟩,⟨(R Z2051 u48 48),(R (R Z5647 u32 32) u96 96),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u128 Z2896 128),Z6819,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u46 Z671 46),(R Z4214 u106 106),(R Z7773 u111 111),(R u46 Z671 46)⟩,⟨(R Z1419 u32 32),(R Z5101 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2258,(R Z5780 u106 106),Z2258,Z2258⟩,⟨(R u121 Z3027 121),Z6972,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3388,Z7146,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z968 u91 91),(R Z4566 u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1739,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1739,Z1739⟩,⟨Z2662,Z6306,Z2662,Z2662⟩⟩,⟨⟨Z317,Z3644,Z7424,Z317⟩,⟨Z1124,(R (R (R Z4830 u32 32) u78 78) u96 96),Z1124,Z1124⟩,⟨Z1924,(R (R Z5587 u32 32) u96 96),Z1924,Z1924⟩,⟨(R u53 Z2758 53),(R Z6678 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z540 u91 91),Z3877,(R Z7640 u111 111),(R Z540 u91 91)⟩,⟨(R u57 Z1248 57),(R (R Z4966 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2079,Z5675,Z2079,Z2079⟩,⟨(R u57 Z2921 57),(R Z6845 u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u77 Z733 77),(R Z4338 u91 91),(R Z7824 u111 111),(R u77 Z733 77)⟩,⟨(R Z1473 u13 13),Z5170,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u46 Z2353 46),Z5836,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u128 Z3085 128),Z7003,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3471,Z7197,(R u68 Z161 68)⟩,⟨(R u68 Z1006 68),Z4682,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1793,(R Z5463 u91 91),Z1793,Z1793⟩,⟨Z2684,Z6370,Z2684,Z2684⟩⟩,⟨⟨(R u4 Z351 4),Z3726,Z7453,(R u4 Z351 4)⟩,⟨Z1156,(R Z4848 u78 78),Z1156,Z1156⟩,⟨(R Z1972 u110 110),(R (R Z5606 u32 32) u96 96),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2806,Z6734,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z3997 u32 32) u78 78) u96 96),Z7689,(R u68 Z574 68)⟩,⟨Z1316,Z5000,Z1316,Z1316⟩,⟨(R u46 Z2141 46),(R Z5714 u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z2943 121),Z6889,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R (R Z4422 u32 32) u96 96),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨Z1518,(R (R Z5246 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2417,Z5981,Z2417,Z2417⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7048,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u128 Z3295 128),Z7096,(R u1 Z14 1)⟩,⟨Z891,(R (R Z4456 u32 32) u96 96),Z891,Z891⟩,⟨Z1573,(R (R Z5340 u32 32) u96 96),Z1573,Z1573⟩,⟨Z2581,(R Z6089 u111 111),Z2581,Z2581⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3546,Z7252,(R u77 (R u65 Z212 65) 77)⟩,⟨Z1076,(R (R (R Z4755 u32 32) u78 78) u96 96),Z1076,Z1076⟩,⟨(R u4 Z1834 4),(R Z5507 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2718,Z6501,Z2718,Z2718⟩⟩,⟨⟨(R u65 Z421 65),Z3789,Z7503,(R u65 Z421 65)⟩,⟨Z1181,(R Z4874 u78 78),Z1181,Z1181⟩,⟨Z2022,(R (R Z5629 u32 32) u96 96),Z2022,Z2022⟩,⟨(R u117 Z2848 117),Z6782,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R u77 Z648 77) u78 78),(R (R Z4138 u32 32) u96 96),Z7736,(R (R u77 Z648 77) u78 78)⟩,⟨Z1355,Z5046,Z1355,Z1355⟩,⟨Z2224,(R Z5758 u106 106),Z2224,Z2224⟩,⟨Z2999,Z6935,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3357,Z7128,(R u65 Z33 65)⟩,⟨Z935,Z4492,Z935,Z935⟩,⟨(R u65 Z1698 65),Z5404,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,Z6186,Z2623,Z2623⟩⟩,⟨⟨(R Z279 u78 78),Z3593,Z7400,(R Z279 u78 78)⟩,⟨Z1110,(R (R Z4811 u78 78) u91 91),Z1110,Z1110⟩,⟨(R u53 Z1879 53),Z5534,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2744 117),Z6606,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3841,Z7580,(R Z490 u106 106)⟩,⟨Z1221,(R Z4903 u78 78),Z1221,Z1221⟩,⟨(R Z2056 u48 48),(R (R Z5651 u32 32) u96 96),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u128 Z2900 128),(R Z6826 u111 111),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z711,Z4290,(R Z7788 u111 111),Z711⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z5117 u32 32) u96 96) u106 106),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 Z2273 112),(R Z5787 u106 106),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u121 Z3039 121),(R Z6979 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3418,(R Z7155 u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z976 4),(R Z4574 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1761,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1761,Z1761⟩,⟨Z2667,Z6315,Z2667,Z2667⟩⟩,⟨⟨Z329,Z3661,(R Z7431 u111 111),Z329⟩,⟨Z1128,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1128,Z1128⟩,⟨Z1937,(R (R Z5592 u32 32) u96 96),Z1937,Z1937⟩,⟨(R u53 Z2762 53),Z6714,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z545 u91 91),Z3882,(R Z7649 u111 111),(R Z545 u91 91)⟩,⟨(R u121 Z1279 121),(R (R Z4980 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2091 57),Z5693,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2929 57),(R Z6853 u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z739,(R Z4358 u91 91),Z739,Z739⟩,⟨(R u77 Z1485 77),(R Z5220 u91 91),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u46 Z2357 46),Z5860,(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨(R u128 Z3091 128),(R Z7013 u111 111),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3489,Z7206,(R u68 Z165 68)⟩,⟨(R u68 Z1013 68),Z4692,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1802,(R (R Z5471 u91 91) u106 106),Z1802,Z1802⟩,⟨Z2693,Z6410,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z365 68),Z3732,(R Z7458 u111 111),(R u68 Z365 68)⟩,⟨Z1161,(R Z4853 u78 78),Z1161,Z1161⟩,⟨Z1977,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1977,Z1977⟩,⟨(R u53 Z2810 53),Z6739,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4013 u78 78),Z7699,(R u68 Z583 68)⟩,⟨Z1327,Z5004,Z1327,Z1327⟩,⟨Z2151,Z5719,Z2151,Z2151⟩,⟨(R u57 Z2947 57),Z6893,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z811,(R (R (R Z4429 u32 32) u96 96) u106 106),Z811,Z811⟩,⟨Z1533,Z5266,Z1533,Z1533⟩,⟨Z2421,Z5998,Z2421,Z2421⟩,⟨(R Z3180 u64 64),Z7071,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 (R u112 Z3302 112) 128),Z7107,(R u65 Z20 65)⟩,⟨Z897,(R (R Z4460 u32 32) u96 96),Z897,Z897⟩,⟨Z1599,(R (R Z5344 u32 32) u96 96),Z1599,Z1599⟩,⟨Z2600,Z6114,Z2600,Z2600⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3563,Z7259,(R u77 (R u65 Z219 65) 77)⟩,⟨Z1088,(R (R (R Z4786 u32 32) u78 78) u96 96),Z1088,Z1088⟩,⟨(R u68 Z1848 68),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2726 53),Z6514,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3805,Z7514,(R u65 Z428 65)⟩,⟨Z1192,(R Z4882 u78 78),Z1192,Z1192⟩,⟨(R Z2027 u111 111),(R (R Z5639 u32 32) u96 96),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2878,Z6787,Z2878,Z2878⟩⟩,⟨⟨Z663,Z4184,(R Z7745 u111 111),Z663⟩,⟨Z1365,Z5054,Z1365,Z1365⟩,⟨(R Z2237 u111 111),(R Z5764 u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3003 57),Z6940,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3375,(R Z7134 u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨Z942,Z4508,Z942,Z942⟩,⟨Z1713,Z5409,Z1713,Z1713⟩,⟨Z2645,Z6206,Z2645,Z2645⟩⟩,⟨⟨Z295,Z3613,(R Z7408 u111 111),Z295⟩,⟨Z1116,(R Z4815 u78 78),Z1116,Z1116⟩,⟨(R u117 Z1903 117),(R Z5549 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2749 117),Z6630,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z512,Z3860,Z7599,Z512⟩,⟨Z1231,(R (R Z4924 u32 32) u96 96),Z1231,Z1231⟩,⟨(R u112 Z2061 112),(R Z5663 u106 106),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2904,Z6831,Z2904,Z2904⟩⟩,⟨⟨Z715,(R Z4314 u91 91),Z7801,Z715⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5122 u32 32) u96 96),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2278,Z5795,Z2278,Z2278⟩,⟨(R Z3073 u64 64),Z6985,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3425,Z7165,(R u4 Z151 4)⟩,⟨(R u4 Z984 4),(R Z4588 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1765,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1765,Z1765⟩,⟨Z2672,Z6326,Z2672,Z2672⟩⟩,⟨⟨Z334,Z3690,Z7437,Z334⟩,⟨Z1134,(R (R Z4839 u78 78) u106 106),Z1134,Z1134⟩,⟨Z1951,(R (R Z5596 u32 32) u96 96),Z1951,Z1951⟩,⟨(R u117 Z2783 117),Z6720,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3886,Z7661,(R u4 Z554 4)⟩,⟨Z1290,(R (R Z4985 u32 32) u96 96),Z1290,Z1290⟩,⟨(R u121 Z2123 121),Z5698,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2933 121),Z6861,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z748,(R (R Z4372 u32 32) u96 96),Z748,Z748⟩,⟨Z1500,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1500,Z1500⟩,⟨(R u46 Z2367 46),Z5899,(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨Z3098,(R Z7034 u111 111),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3496,Z7228,(R u68 Z169 68)⟩,⟨(R u53 Z1027 53),Z4704,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1813,(R Z5478 u91 91),Z1813,Z1813⟩,⟨Z2698,Z6442,Z2698,Z2698⟩⟩,⟨⟨(R u68 Z372 68),Z3739,(R Z7465 u111 111),(R u68 Z372 68)⟩,⟨Z1165,(R Z4857 u78 78),Z1165,Z1165⟩,⟨Z1986,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1986,Z1986⟩,⟨(R u53 Z2820 53),Z6743,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4069 u32 32) u96 96),Z7706,(R u68 Z590 68)⟩,⟨Z1334,(R Z5013 u106 106),Z1334,Z1334⟩,⟨Z2190,Z5723,Z2190,Z2190⟩,⟨(R u57 Z2951 57),Z6902,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4433 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5281,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u128 (R u112 Z2499 112) 128),(R Z6018 u111 111),(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,⟨Z3211,Z7076,Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3237,Z7083,(R u1 Z5 1)⟩,⟨Z864,(R (R Z4439 u32 32) u96 96),Z864,Z864⟩,⟨Z1565,Z5305,Z1565,Z1565⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6042,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z174 68),Z3505,Z7241,(R u68 Z174 68)⟩,⟨(R u117 Z1053 117),(R Z4739 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1818,(R Z5494 u91 91),Z1818,Z1818⟩,⟨Z2709,Z6462,Z2709,Z2709⟩⟩,⟨⟨Z384,Z3763,(R Z7476 u111 111),Z384⟩,⟨Z1174,(R (R Z4864 u78 78) u106 106),Z1174,Z1174⟩,⟨Z2003,(R (R Z5621 u32 32) u96 96),Z2003,Z2003⟩,⟨(R u117 Z2835 117),Z6754,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u77 Z639 77),(R Z4084 u106 106),(R Z7715 u111 111),(R u77 Z639 77)⟩,⟨Z1339,Z5027,Z1339,Z1339⟩,⟨Z2207,Z5746,Z2207,Z2207⟩,⟨(R u57 Z2956 57),Z6908,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3331,Z7118,(R u65 Z26 65)⟩,⟨Z908,(R (R Z4466 u32 32) u96 96),Z908,Z908⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5350 u32 32) u96 96),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2608,Z6130,Z2608,Z2608⟩⟩,⟨⟨Z251,Z3581,(R Z7269 u111 111),Z251⟩,⟨Z1100,(R (R Z4802 u78 78) u91 91),Z1100,Z1100⟩,⟨(R u68 Z1859 68),(R (R Z5517 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2735 53),(R Z6557 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z461,Z3828,(R Z7558 u111 111),Z461⟩,⟨(R Z1207 u32 32),(R Z4895 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2033,(R (R Z5644 u32 32) u96 96),Z2033,Z2033⟩,⟨(R u128 Z2893 128),Z6813,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u46 Z668 46),(R (R Z4202 u32 32) u96 96),(R Z7760 u111 111),(R u46 Z668 46)⟩,⟨Z1404,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1404,Z1404⟩,⟨Z2242,(R Z5776 u106 106),Z2242,Z2242⟩,⟨(R u57 Z3014 57),Z6961,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3384,(R Z7142 u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z964 u91 91),Z4552,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1734,(R Z5429 u91 91),Z1734,Z1734⟩,⟨Z2658,Z6294,Z2658,Z2658⟩⟩,⟨⟨Z306,Z3639,(R Z7420 u111 111),Z306⟩,⟨Z1121,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1121,Z1121⟩,⟨(R u117 Z1913 117),Z5564,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2755 53),(R Z6662 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z523,Z3874,Z7633,Z523⟩,⟨(R u57 Z1239 57),(R (R Z4956 u91 91) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 Z2071 112),(R Z5669 u106 106),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2917 57),Z6839,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z728 u13 13),(R Z4322 u91 91),Z7810,(R Z728 u13 13)⟩,⟨(R Z1470 u13 13),Z5136,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R Z2321 u13 13),Z5816,(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨(R Z3078 u64 64),(R Z6998 u111 111),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3467,Z7193,(R u4 Z157 4)⟩,⟨(R u68 Z999 68),Z4674,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1789,(R Z5455 u91 91),Z1789,Z1789⟩,⟨Z2680,Z6350,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z345 4),Z3710,Z7447,(R u4 Z345 4)⟩,⟨Z1151,(R Z4845 u78 78),Z1151,Z1151⟩,⟨Z1966,(R (R Z5603 u32 32) u96 96),Z1966,Z1966⟩,⟨(R u117 Z2788 117),Z6729,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z563 4),(R Z3988 u78 78),Z7676,(R u4 Z563 4)⟩,⟨Z1310,(R (R Z4990 u32 32) u96 96),Z1310,Z1310⟩,⟨(R u46 Z2137 46),Z5707,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u121 Z2939 121),Z6884,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z781 u32 32) u48 48),Z4398,(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨Z1509,(R (R Z5243 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2414,Z5970,Z2414,Z2414⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7043,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3263 u111 111),(R Z7092 u111 111),(R u1 Z10 1)⟩,⟨Z887,(R (R Z4452 u32 32) u96 96),Z887,Z887⟩,⟨Z1570,(R Z5319 u91 91),Z1570,Z1570⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6074,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z3536,Z7246,(R u77 (R u65 Z206 65) 77)⟩,⟨(R u117 Z1064 117),(R Z4746 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1828 4),(R Z5501 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2715,(R Z6482 u111 111),Z2715,Z2715⟩⟩,⟨⟨(R u1 Z396 1),Z3780,Z7490,(R u1 Z396 1)⟩,⟨Z1178,(R Z4871 u78 78),Z1178,Z1178⟩,⟨Z2010,(R (R Z5626 u32 32) u96 96),Z2010,Z2010⟩,⟨(R u117 Z2845 117),Z6759,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u77 Z645 77),Z4116,(R Z7730 u111 111),(R u77 Z645 77)⟩,⟨Z1346,Z5035,Z1346,Z1346⟩,⟨Z2217,(R Z5755 u106 106),Z2217,Z2217⟩,⟨(R u121 Z2979 121),Z6915,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3352,Z7123,(R u65 Z30 65)⟩,⟨Z915,(R Z4474 u106 106),Z915,Z915⟩,⟨(R u65 Z1689 65),Z5370,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z6162,Z2613,Z2613⟩⟩,⟨⟨(R Z275 u78 78),Z3586,(R Z7284 u111 111),(R Z275 u78 78)⟩,⟨Z1105,(R (R Z4808 u78 78) u91 91),Z1105,Z1105⟩,⟨(R u68 Z1864 68),(R Z5522 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2740 117),(R Z6589 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z469,Z3835,Z7576,Z469⟩,⟨Z1212,(R Z4900 u78 78),Z1212,Z1212⟩,⟨(R Z2052 u48 48),(R (R Z5648 u32 32) u96 96),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2897,Z6820,Z2897,Z2897⟩⟩,⟨⟨(R u46 Z672 46),(R Z4254 u91 91),Z7776,(R u46 Z672 46)⟩,⟨(R Z1420 u32 32),(R (R Z5102 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2264 u48 48),(R Z5783 u106 106),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u121 Z3028 121),Z6973,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3412,Z7147,(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z969 u91 91),(R Z4568 u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1744,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1744,Z1744⟩,⟨Z2663,Z6310,Z2663,Z2663⟩⟩,⟨⟨Z322,Z3645,Z7425,Z322⟩,⟨Z1125,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1125,Z1125⟩,⟨Z1928,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1928,Z1928⟩,⟨(R u53 Z2759 53),Z6682,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z541,Z3879,Z7641,Z541⟩,⟨(R u121 Z1268 121),(R Z4969 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,Z5678,Z2083,Z2083⟩,⟨(R u57 Z2922 57),Z6846,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u77 Z734 77),(R Z4346 u91 91),Z7825,(R u77 Z734 77)⟩,⟨(R u77 Z1476 77),(R (R Z5195 u32 32) u96 96),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u46 Z2354 46),Z5854,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3086,(R Z7006 u111 111),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3472,(R Z7199 u111 111),(R u68 Z162 68)⟩,⟨(R u68 Z1008 68),Z4684,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1796,(R (R Z5464 u91 91) u106 106),Z1796,Z1796⟩,⟨Z2689,Z6382,Z2689,Z2689⟩⟩,⟨⟨(R u4 Z352 4),Z3727,Z7454,(R u4 Z352 4)⟩,⟨Z1157,(R (R Z4849 u78 78) u106 106),Z1157,Z1157⟩,⟨(R Z1974 u110 110),(R (R Z5607 u32 32) u96 96),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2807 53),Z6736,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z3998 u32 32) u78 78) u96 96),Z7691,(R u68 Z577 68)⟩,⟨Z1319,Z5001,Z1319,Z1319⟩,⟨Z2145,(R Z5715 u106 106),Z2145,Z2145⟩,⟨(R u121 Z2944 121),Z6890,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u112 Z791 112),(R (R Z4424 u32 32) u96 96),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1519,Z5250,Z1519,Z1519⟩,⟨Z2418,Z5982,Z2418,Z2418⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7050 u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 (R u112 Z3296 112) 128),Z7098,(R u1 Z15 1)⟩,⟨Z892,(R (R Z4457 u32 32) u96 96),Z892,Z892⟩,⟨Z1593,(R (R Z5341 u32 32) u96 96),Z1593,Z1593⟩,⟨Z2582,(R Z6090 u111 111),Z2582,Z2582⟩⟩,⟨⟨(R u65 Z213 65),Z3547,(R Z7254 u111 111),(R u65 Z213 65)⟩,⟨Z1077,(R (R (R Z4771 u32 32) u78 78) u96 96),Z1077,Z1077⟩,⟨(R u4 Z1836 4),(R Z5508 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2721 53),Z6502,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3800,Z7504,(R u65 Z422 65)⟩,⟨Z1182,(R Z4875 u78 78),Z1182,Z1182⟩,⟨(R Z2024 u111 111),(R (R Z5630 u32 32) u96 96),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2857,Z6783,Z2857,Z2857⟩⟩,⟨⟨(R (R u77 Z649 77) u78 78),Z4166,(R Z7738 u111 111),(R (R u77 Z649 77) u78 78)⟩,⟨Z1358,Z5048,Z1358,Z1358⟩,⟨Z2225,(R Z5759 u106 106),Z2225,Z2225⟩,⟨(R u57 Z3000 57),Z6936,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3359,Z7129,(R u65 Z34 65)⟩,⟨Z938,Z4496,Z938,Z938⟩,⟨(R u65 Z1700 65),Z5405,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,Z6194,Z2634,Z2634⟩⟩,⟨⟨(R Z280 u78 78),Z3594,Z7402,(R Z280 u78 78)⟩,⟨Z1113,(R (R Z4812 u78 78) u91 91),Z1113,Z1113⟩,⟨(R u53 Z1885 53),Z5541,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2745 117),Z6610,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3854,Z7582,(R (R Z491 u78 78) u106 106)⟩,⟨Z1224,(R (R Z4908 u32 32) u96 96),Z1224,Z1224⟩,⟨(R u112 Z2058 112),(R (R Z5652 u32 32) u96 96),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2901,Z6827,Z2901,Z2901⟩⟩,⟨⟨Z712,Z4298,(R Z7794 u111 111),Z712⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z5118 u32 32) u96 96),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u112 Z2274 112),(R Z5788 u106 106),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3052,Z6980,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3420,(R Z7160 u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z978 4),(R Z4576 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1762 u106 106),(R (R (R Z5439 u32 32) u91 91) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2668,Z6316,Z2668,Z2668⟩⟩,⟨⟨Z330,Z3675,Z7432,Z330⟩,⟨Z1129,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1129,Z1129⟩,⟨(R u46 Z1939 46),(R (R Z5593 u32 32) u96 96),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2763 53),Z6716,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z546,Z3883,Z7655,Z546⟩,⟨(R u121 Z1280 121),(R (R (R Z4981 u32 32) u96 96) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2093 57),Z5694,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2930 121),Z6854,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u77 Z742 77),(R Z4362 u91 91),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R u77 Z1487 77),(R (R Z5222 u32 32) u96 96),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u46 Z2358 46),Z5864,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u128 Z3095 128),(R Z7019 u111 111),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3491,Z7216,(R u68 Z166 68)⟩,⟨(R u68 Z1015 68),Z4694,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1803,(R (R Z5472 u91 91) u106 106),Z1803,Z1803⟩,⟨Z2694,Z6414,Z2694,Z2694⟩⟩,⟨⟨(R u68 Z366 68),Z3735,Z7459,(R u68 Z366 68)⟩,⟨Z1162,(R Z4854 u78 78),Z1162,Z1162⟩,⟨Z1978,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1978,Z1978⟩,⟨(R u53 Z2817 53),Z6740,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4029 u78 78),Z7700,(R u68 Z586 68)⟩,⟨Z1328,Z5010,Z1328,Z1328⟩,⟨(R u46 Z2154 46),Z5720,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z2948 57),Z6895,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1535,Z5267,Z1535,Z1535⟩,⟨(R Z2423 u48 48),Z6002,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨(R u128 Z3197 128),Z7072,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 (R u112 Z3304 112) 128),Z7108,(R u65 Z21 65)⟩,⟨Z899,(R (R Z4461 u32 32) u96 96),Z899,Z899⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5346 u32 32) u96 96),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2601,Z6122,Z2601,Z2601⟩⟩,⟨⟨Z228,Z3564,Z7260,Z228⟩,⟨Z1090,(R Z4794 u78 78),Z1090,Z1090⟩,⟨(R u68 Z1851 68),(R (R Z5512 u32 32) u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2728 53),(R Z6522 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z3806,(R Z7519 u111 111),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1195,(R Z4889 u78 78),Z1195,Z1195⟩,⟨(R Z2028 u111 111),(R (R Z5640 u32 32) u96 96),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z2880 u64 64),(R Z6790 u111 111),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z664,(R Z4193 u91 91),Z7749,Z664⟩,⟨Z1367,Z5056,Z1367,Z1367⟩,⟨(R Z2238 u111 111),(R Z5765 u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3010 57),Z6941,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3376,Z7135,(R u4 (R u1 Z38 1) 4)⟩,⟨Z944,Z4512,Z944,Z944⟩,⟨Z1715,Z5411,Z1715,Z1715⟩,⟨Z2646,Z6210,Z2646,Z2646⟩⟩,⟨⟨Z301,Z3620,Z7409,Z301⟩,⟨Z1117,(R (R Z4816 u78 78) u106 106),Z1117,Z1117⟩,⟨(R u117 Z1905 117),(R Z5550 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2751 117),Z6634,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z514,Z3861,(R Z7602 u111 111),Z514⟩,⟨(R Z1232 u96 96),Z4926,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u112 Z2064 112),(R Z5664 u106 106),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u128 Z2905 128),Z6833,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z722,(R (R (R Z4317 u32 32) u91 91) u96 96),Z7803,Z722⟩,⟨(R Z1446 u96 96),(R (R Z5123 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u112 Z2285 112),Z5807,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3074 u64 64),Z6986,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3427,(R Z7170 u111 111),(R u4 Z152 4)⟩,⟨(R u4 Z986 4),Z4600,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1771,(R Z5443 u91 91),Z1771,Z1771⟩,⟨Z2673,Z6330,Z2673,Z2673⟩⟩,⟨⟨(R u4 Z335 4),Z3691,Z7438,(R u4 Z335 4)⟩,⟨Z1135,(R Z4840 u78 78),Z1135,Z1135⟩,⟨Z1954,(R (R Z5597 u32 32) u96 96),Z1954,Z1954⟩,⟨(R u117 Z2784 117),Z6722,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z3915 u91 91),(R Z7664 u111 111),(R u4 Z555 4)⟩,⟨Z1299,(R (R Z4986 u32 32) u96 96),Z1299,Z1299⟩,⟨(R u121 Z2125 121),Z5699,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2934 121),(R Z6871 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z756 u111 111),Z4374,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1505,(R (R Z5238 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u46 Z2368 46),Z5923,(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨Z3102,Z7038,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3498,Z7229,(R u68 Z170 68)⟩,⟨(R u53 Z1032 53),Z4722,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1814,(R Z5479 u91 91),Z1814,Z1814⟩,⟨Z2700,Z6449,Z2700,Z2700⟩⟩,⟨⟨(R u68 Z373 68),Z3741,Z7466,(R u68 Z373 68)⟩,⟨Z1167,(R Z4858 u78 78),Z1167,Z1167⟩,⟨Z1995,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1995,Z1995⟩,⟨(R u53 Z2821 53),(R Z6745 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4071 u32 32) u96 96),Z7707,(R u68 Z592 68)⟩,⟨Z1335,(R Z5018 u106 106),Z1335,Z1335⟩,⟨Z2193,Z5724,Z2193,Z2193⟩,⟨(R u57 Z2952 57),Z6904,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4434 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5283,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u128 (R u112 Z2500 112) 128),Z6022,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,⟨(R Z3232 u64 64),Z7077,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 Z3242 128),Z7084,(R u1 Z6 1)⟩,⟨Z869,(R (R Z4440 u32 32) u96 96),Z869,Z869⟩,⟨Z1566,Z5312,Z1566,Z1566⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6054,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z175,Z3506,Z7242,Z175⟩,⟨(R u117 Z1056 117),(R Z4740 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1822 4),(R Z5495 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2710,Z6466,Z2710,Z2710⟩⟩,⟨⟨Z387,Z3775,Z7477,Z387⟩,⟨Z1175,(R (R Z4866 u78 78) u106 106),Z1175,Z1175⟩,⟨Z2004,(R (R Z5622 u32 32) u96 96),Z2004,Z2004⟩,⟨(R u117 Z2836 117),Z6755,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u77 Z640 77),Z4085,(R Z7720 u111 111),(R u77 Z640 77)⟩,⟨Z1340,Z5028,Z1340,Z1340⟩,⟨Z2210,Z5751,Z2210,Z2210⟩,⟨(R u121 Z2974 121),Z6910,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3337,Z7119,(R u65 Z27 65)⟩,⟨Z911,(R (R Z4467 u32 32) u96 96),Z911,Z911⟩,⟨Z1659,(R (R Z5351 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2609,Z6138,Z2609,Z2609⟩⟩,⟨⟨Z254,Z3582,(R Z7275 u111 111),Z254⟩,⟨Z1101,(R (R (R Z4803 u78 78) u91 91) u106 106),Z1101,Z1101⟩,⟨(R u68 Z1860 68),(R (R Z5518 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2736 53),Z6562,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z462,Z3829,Z7567,Z462⟩,⟨(R Z1208 u32 32),(R Z4896 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2036,(R (R Z5645 u32 32) u96 96),Z2036,Z2036⟩,⟨(R u128 Z2894 128),Z6816,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z669,(R (R Z4203 u32 32) u96 96),(R Z7766 u111 111),Z669⟩,⟨(R Z1415 u32 32),(R Z5091 u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2245,(R Z5777 u106 106),Z2245,Z2245⟩,⟨(R u57 Z3015 57),Z6964,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3385,Z7143,(R u68 (R u65 Z65 65) 68)⟩,⟨Z966,(R Z4554 u106 106),Z966,Z966⟩,⟨Z1735,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1735,Z1735⟩,⟨Z2660,Z6298,Z2660,Z2660⟩⟩,⟨⟨Z315,Z3641,Z7421,Z315⟩,⟨Z1122,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z1122,Z1122⟩,⟨(R u117 Z1914 117),Z5565,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2756 53),Z6666,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z526,Z3875,Z7634,Z526⟩,⟨(R u57 Z1242 57),(R Z4961 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2073 112),(R Z5670 u106 106),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2918 57),Z6842,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z729 u13 13),(R (R Z4330 u91 91) u106 106),(R Z7815 u111 111),(R Z729 u13 13)⟩,⟨(R Z1471 u13 13),(R Z5149 u106 106),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R u77 Z2339 77),Z5830,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨(R u128 Z3083 128),Z6999,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3469,Z7195,(R u4 Z158 4)⟩,⟨(R u68 Z1002 68),Z4676,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1790,(R Z5456 u91 91),Z1790,Z1790⟩,⟨Z2681,Z6358,Z2681,Z2681⟩⟩,⟨⟨(R u4 Z346 4),Z3719,(R Z7450 u111 111),(R u4 Z346 4)⟩,⟨Z1154,(R Z4846 u78 78),Z1154,Z1154⟩,⟨Z1969,(R (R Z5604 u32 32) u96 96),Z1969,Z1969⟩,⟨(R u117 Z2789 117),Z6731,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z3990 u78 78) u91 91),(R Z7679 u111 111),(R u4 Z564 4)⟩,⟨Z1311,Z4991,Z1311,Z1311⟩,⟨Z2138,(R Z5708 u106 106),Z2138,Z2138⟩,⟨(R u121 Z2940 121),Z6886,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z782 u32 32) u48 48),Z4406,(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨Z1510,(R (R Z5244 u32 32) u96 96),Z1510,Z1510⟩,⟨Z2415,Z5974,Z2415,Z2415⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7044,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u128 Z3292 128),Z7093,(R u1 Z12 1)⟩,⟨Z888,(R (R Z4454 u32 32) u96 96),Z888,Z888⟩,⟨Z1571,(R (R Z5327 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2560,Z6078,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z207 65),Z3540,Z7248,(R u65 Z207 65)⟩,⟨(R u117 Z1067 117),(R Z4749 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1831 4),(R Z5504 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2716,Z6486,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z415 65),Z3784,Z7501,(R u65 Z415 65)⟩,⟨Z1179,(R Z4872 u78 78),Z1179,Z1179⟩,⟨Z2013,(R (R Z5627 u32 32) u96 96),Z2013,Z2013⟩,⟨(R u117 Z2846 117),(R Z6761 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),Z4118,Z7733,(R (R u77 Z646 77) u78 78)⟩,⟨Z1347,Z5042,Z1347,Z1347⟩,⟨Z2219,(R Z5756 u106 106),Z2219,Z2219⟩,⟨(R u121 Z2981 121),Z6933,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3353,(R Z7125 u111 111),(R u65 Z31 65)⟩,⟨Z916,(R Z4476 u106 106),Z916,Z916⟩,⟨(R u65 Z1692 65),(R Z5373 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,Z6174,Z2620,Z2620⟩⟩,⟨⟨(R Z276 u78 78),Z3589,(R Z7290 u111 111),(R Z276 u78 78)⟩,⟨Z1107,(R (R Z4809 u78 78) u91 91),Z1107,Z1107⟩,⟨Z1871,Z5530,Z1871,Z1871⟩,⟨(R u117 Z2741 117),Z6594,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z487 u78 78),Z3837,Z7578,(R Z487 u78 78)⟩,⟨Z1215,(R Z4901 u78 78),Z1215,Z1215⟩,⟨(R Z2054 u48 48),(R (R Z5649 u32 32) u96 96),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z2898,Z6823,Z2898,Z2898⟩⟩,⟨⟨Z705,(R (R Z4262 u32 32) u96 96),(R Z7779 u111 111),Z705⟩,⟨Z1435,(R (R Z5115 u32 32) u96 96),Z1435,Z1435⟩,⟨(R Z2267 u48 48),(R Z5785 u106 106),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 Z3036 121),Z6975,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3413,(R Z7149 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨Z970,(R Z4570 u106 106),Z970,Z970⟩,⟨Z1750,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1750,Z1750⟩,⟨Z2665,Z6313,Z2665,Z2665⟩⟩,⟨⟨Z327,Z3647,Z7427,Z327⟩,⟨Z1126,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1126,Z1126⟩,⟨Z1931,(R (R Z5589 u32 32) u96 96),Z1931,Z1931⟩,⟨(R u53 Z2760 53),(R Z6702 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z543 u91 91),Z3880,Z7643,(R Z543 u91 91)⟩,⟨(R u121 Z1270 121),Z4977,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2086 57),Z5681,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2927 57),Z6850,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z736,(R Z4350 u91 91),(R Z7834 u111 111),Z736⟩,⟨(R u77 Z1479 77),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R u46 Z2355 46),Z5855,(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨(R u128 Z3089 128),Z7009,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3475,Z7200,(R u68 Z163 68)⟩,⟨(R u68 Z1010 68),Z4688,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1797,(R (R Z5465 u91 91) u106 106),Z1797,Z1797⟩,⟨Z2690,Z6394,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z353 4),Z3729,Z7455,(R u4 Z353 4)⟩,⟨Z1158,(R Z4850 u78 78),Z1158,Z1158⟩,⟨(R Z1975 u110 110),(R (R (R Z5608 u32 32) u96 96) u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2808 53),Z6737,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4000 u32 32) u78 78) u96 96),(R Z7694 u111 111),(R u68 Z580 68)⟩,⟨Z1325,(R Z5002 u106 106),Z1325,Z1325⟩,⟨(R u46 Z2147 46),(R Z5716 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2945 121),Z6891,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u112 Z793 112),(R (R Z4426 u32 32) u96 96),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1520,Z5256,Z1520,Z1520⟩,⟨Z2419,Z5985,Z2419,Z2419⟩,⟨Z3158,Z7068,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u128 (R u112 Z3298 112) 128),Z7100,(R u1 Z17 1)⟩,⟨Z894,(R (R Z4458 u32 32) u96 96),Z894,Z894⟩,⟨Z1594,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1594,Z1594⟩,⟨Z2585,Z6094,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z214 65),Z3548,Z7255,(R u65 Z214 65)⟩,⟨Z1084,(R Z4773 u78 78),Z1084,Z1084⟩,⟨(R u4 Z1837 4),(R (R Z5509 u32 32) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2722 53),Z6506,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z3801,Z7510,(R u77 (R u65 Z424 65) 77)⟩,⟨Z1186,(R Z4878 u78 78),Z1186,Z1186⟩,⟨(R Z2025 u111 111),(R (R Z5631 u32 32) u96 96),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2859,Z6784,Z2859,Z2859⟩⟩,⟨⟨(R (R u77 Z650 77) u78 78),Z4174,Z7739,(R (R u77 Z650 77) u78 78)⟩,⟨Z1363,Z5049,Z1363,Z1363⟩,⟨Z2235,(R Z5762 u106 106),Z2235,Z2235⟩,⟨(R u57 Z3001 57),Z6937,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨Z35,Z3372,Z7131,Z35⟩,⟨Z940,Z4504,Z940,Z940⟩,⟨(R u65 Z1703 65),Z5407,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2635,Z6200,Z2635,Z2635⟩⟩,⟨⟨Z281,Z3595,Z7404,Z281⟩,⟨Z1114,(R (R (R Z4813 u32 32) u78 78) u96 96),Z1114,Z1114⟩,⟨Z1893,(R Z5543 u106 106),Z1893,Z1893⟩,⟨(R u117 Z2747 117),(R Z6618 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3858,Z7586,(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1229 u96 96),Z4919,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2059,(R Z5653 u106 106),Z2059,Z2059⟩,⟨(R u128 Z2902 128),Z6829,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z713,Z4306,Z7797,Z713⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R Z5119 u32 32) u96 96),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u112 Z2275 112),Z5793,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3068,Z6982,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3422,Z7161,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z980 4),(R Z4580 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1763 u106 106),(R (R (R Z5440 u32 32) u91 91) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2669,Z6318,Z2669,Z2669⟩⟩,⟨⟨Z332,Z3684,Z7434,Z332⟩,⟨Z1130,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1130,Z1130⟩,⟨(R u46 Z1942 46),(R (R Z5594 u32 32) u96 96),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2780 117),Z6718,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3884,(R Z7657 u111 111),(R u4 Z548 4)⟩,⟨(R Z1282 u91 91),(R (R Z4982 u32 32) u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2095 57),Z5695,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2931 121),Z6858,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u77 Z743 77),(R Z4366 u91 91),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R u77 Z1490 77),(R (R Z5235 u32 32) u96 96),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R u46 Z2365 46),Z5866,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u128 Z3096 128),(R Z7024 u111 111),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3493,Z7220,(R u68 Z167 68)⟩,⟨(R u68 Z1016 68),Z4696,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1805,(R Z5476 u91 91),Z1805,Z1805⟩,⟨Z2696,Z6418,Z2696,Z2696⟩⟩,⟨⟨(R u68 Z367 68),Z3737,Z7461,(R u68 Z367 68)⟩,⟨Z1163,(R Z4855 u78 78),Z1163,Z1163⟩,⟨Z1982,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1982,Z1982⟩,⟨(R u53 Z2818 53),Z6741,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4042 u78 78),(R Z7702 u111 111),(R u68 Z587 68)⟩,⟨Z1330,Z5011,Z1330,Z1330⟩,⟨Z2160,Z5721,Z2160,Z2160⟩,⟨(R u57 Z2949 57),Z6896,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1544,(R Z5273 u106 106),Z1544,Z1544⟩,⟨(R u128 (R u112 Z2497 112) 128),Z6006,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,⟨(R u128 Z3199 128),Z7073,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 (R u112 Z3307 112) 128),Z7112,(R u65 Z22 65)⟩,⟨Z901,(R (R Z4462 u32 32) u96 96),Z901,Z901⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5347 u32 32) u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2602,Z6125,Z2602,Z2602⟩⟩,⟨⟨Z248,Z3566,(R Z7262 u111 111),Z248⟩,⟨Z1093,(R Z4795 u78 78),Z1093,Z1093⟩,⟨(R u68 Z1853 68),(R (R Z5513 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2729 53),Z6526,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z3823,Z7520,(R u77 (R u65 Z431 65) 77)⟩,⟨Z1198,(R Z4890 u78 78),Z1198,Z1198⟩,⟨(R Z2029 u111 111),(R (R Z5641 u32 32) u96 96),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2881 u64 64),Z6791,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u46 Z665 46),(R Z4194 u91 91),(R Z7751 u111 111),(R u46 Z665 46)⟩,⟨Z1394,(R (R Z5060 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2239,(R Z5766 u106 106),Z2239,Z2239⟩,⟨(R u57 Z3011 57),(R Z6943 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3378,Z7137,(R u4 (R u1 Z39 1) 4)⟩,⟨Z947,(R Z4516 u106 106),Z947,Z947⟩,⟨Z1724,Z5412,Z1724,Z1724⟩,⟨Z2647,Z6214,Z2647,Z2647⟩⟩,⟨⟨Z302,Z3633,Z7412,Z302⟩,⟨Z1118,(R Z4822 u78 78),Z1118,Z1118⟩,⟨(R u117 Z1907 117),Z5555,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2752 117),(R Z6642 u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z515,Z3866,(R Z7609 u111 111),Z515⟩,⟨(R Z1233 u96 96),(R (R Z4939 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u112 Z2065 112),(R Z5666 u106 106),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2908,Z6834,Z2908,Z2908⟩⟩,⟨⟨Z723,(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z7805 u111 111),Z723⟩,⟨Z1447,(R (R Z5124 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u112 Z2287 112),Z5809,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3075 u64 64),(R Z6989 u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3428,Z7190,(R u4 Z153 4)⟩,⟨(R u4 Z987 4),Z4608,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1782,(R Z5450 u91 91),Z1782,Z1782⟩,⟨Z2674,(R Z6338 u111 111),Z2674,Z2674⟩⟩,⟨⟨(R u4 Z339 4),Z3692,(R Z7441 u111 111),(R u4 Z339 4)⟩,⟨Z1136,(R Z4841 u78 78),Z1136,Z1136⟩,⟨Z1957,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1957,Z1957⟩,⟨(R u117 Z2785 117),Z6725,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z3982 u78 78),Z7665,(R u4 Z557 4)⟩,⟨Z1300,(R (R Z4987 u32 32) u96 96),Z1300,Z1300⟩,⟨(R u121 Z2126 121),Z5700,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2936 121),Z6872,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z758,Z4378,Z758,Z758⟩,⟨Z1506,(R (R Z5239 u32 32) u96 96),Z1506,Z1506⟩,⟨(R (R u46 Z2370 46) u48 48),Z5954,(R (R u46 Z2370 46) u48 48),(R (R u46 Z2370 46) u48 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7039,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3500,(R Z7235 u111 111),(R u68 Z171 68)⟩,⟨(R u53 Z1038 53),Z4726,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1815,(R Z5484 u91 91),Z1815,Z1815⟩,⟨Z2701,Z6450,Z2701,Z2701⟩⟩,⟨⟨(R u68 Z377 68),Z3743,Z7468,(R u68 Z377 68)⟩,⟨Z1169,(R (R Z4859 u78 78) u106 106),Z1169,Z1169⟩,⟨Z1998,(R (R Z5617 u32 32) u96 96),Z1998,Z1998⟩,⟨(R u53 Z2822 53),Z6746,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z595,(R (R Z4072 u32 32) u96 96),(R Z7709 u111 111),Z595⟩,⟨Z1336,(R Z5019 u106 106),Z1336,Z1336⟩,⟨Z2194,Z5729,Z2194,Z2194⟩,⟨(R u57 Z2953 57),Z6905,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4435 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5288,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u112 (R (R Z2502 u110 110) u111 111) 112),Z6030,(R u112 (R (R Z2502 u110 110) u111 111) 112),(R u112 (R (R Z2502 u110 110) u111 111) 112)⟩,⟨(R Z3233 u64 64),(R Z7079 u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u128 Z3244 128),Z7087,(R u1 Z7 1)⟩,⟨Z882,(R (R Z4446 u32 32) u96 96),Z882,Z882⟩,⟨Z1568,(R Z5313 u91 91),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6062,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z176 1),Z3527,Z7243,(R u1 Z176 1)⟩,⟨(R u117 Z1058 117),(R (R Z4741 u78 78) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1825 4),(R Z5499 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2713,Z6470,Z2713,Z2713⟩⟩,⟨⟨(R u1 Z389 1),Z3776,(R Z7480 u111 111),(R u1 Z389 1)⟩,⟨Z1176,(R (R Z4867 u78 78) u106 106),Z1176,Z1176⟩,⟨Z2007,(R (R Z5623 u32 32) u96 96),Z2007,Z2007⟩,⟨(R u117 Z2843 117),Z6756,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u77 Z641 77),Z4088,Z7721,(R u77 Z641 77)⟩,⟨Z1343,Z5032,Z1343,Z1343⟩,⟨Z2212,Z5752,Z2212,Z2212⟩,⟨(R u121 Z2976 121),Z6912,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3341,Z7120,(R u65 Z28 65)⟩,⟨Z913,(R (R Z4468 u32 32) u96 96),Z913,Z913⟩,⟨(R u1 Z1663 1),(R Z5353 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2610,Z6146,Z2610,Z2610⟩⟩,⟨⟨Z264,Z3583,Z7276,Z264⟩,⟨Z1103,(R (R Z4804 u78 78) u91 91),Z1103,Z1103⟩,⟨(R u68 Z1862 68),(R (R Z5519 u32 32) u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2737 117),Z6570,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z464,Z3830,Z7568,Z464⟩,⟨Z1209,(R Z4898 u78 78),Z1209,Z1209⟩,⟨Z2040,(R (R Z5646 u32 32) u96 96),Z2040,Z2040⟩,⟨Z2895,Z6818,Z2895,Z2895⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4204 u32 32) u96 96),Z7771,(R u46 Z670 46)⟩,⟨Z1418,(R Z5100 u91 91),Z1418,Z1418⟩,⟨Z2256,(R Z5779 u106 106),Z2256,Z2256⟩,⟨(R u121 Z3026 121),(R Z6968 u111 111),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3386,Z7145,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z967 u91 91),(R Z4556 u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1736,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1736,Z1736⟩,⟨Z2661,Z6302,Z2661,Z2661⟩⟩,⟨⟨Z316,Z3642,Z7423,Z316⟩,⟨Z1123,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1123,Z1123⟩,⟨(R u117 Z1917 117),Z5574,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2757 53),(R Z6677 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z532,Z3876,Z7635,Z532⟩,⟨(R u57 Z1244 57),(R Z4964 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u112 Z2076 112),Z5672,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2920 57),Z6843,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u77 Z732 77),(R (R Z4332 u91 91) u106 106),Z7821,(R u77 Z732 77)⟩,⟨(R Z1472 u13 13),Z5163,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R (R Z2342 u110 110) u111 111),Z5833,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u128 Z3084 128),Z7002,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3470,Z7196,(R u68 Z160 68)⟩,⟨(R u68 Z1004 68),Z4680,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1791,(R Z5460 u91 91),Z1791,Z1791⟩,⟨Z2683,Z6362,Z2683,Z2683⟩⟩,⟨⟨(R u4 Z347 4),Z3725,Z7451,(R u4 Z347 4)⟩,⟨Z1155,(R Z4847 u78 78),Z1155,Z1155⟩,⟨(R Z1971 u110 110),(R (R Z5605 u32 32) u96 96),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2805,Z6733,Z2805,Z2805⟩⟩,⟨⟨(R u4 Z566 4),(R Z3994 u78 78),Z7688,(R u4 Z566 4)⟩,⟨Z1313,(R Z4992 u106 106),Z1313,Z1313⟩,⟨Z2140,(R Z5709 u106 106),Z2140,Z2140⟩,⟨(R u121 Z2942 121),Z6888,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z4414,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1517,(R (R Z5245 u32 32) u96 96),Z1517,Z1517⟩,⟨Z2416,Z5978,Z2416,Z2416⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7047,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u128 (R u112 Z3293 112) 128),Z7095,(R u1 Z13 1)⟩,⟨Z890,(R (R Z4455 u32 32) u96 96),Z890,Z890⟩,⟨Z1572,(R Z5330 u106 106),Z1572,Z1572⟩,⟨Z2576,Z6082,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z208 65),Z3545,Z7250,(R u65 Z208 65)⟩,⟨(R u117 Z1069 117),(R Z4750 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1833 4),(R Z5505 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2717,Z6494,Z2717,Z2717⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z3787,Z7502,(R u77 (R u65 Z418 65) 77)⟩,⟨Z1180,(R Z4873 u78 78),Z1180,Z1180⟩,⟨Z2016,(R (R Z5628 u32 32) u96 96),Z2016,Z2016⟩,⟨(R u117 Z2847 117),Z6781,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R u77 Z647 77) u78 78),Z4120,Z7735,(R (R u77 Z647 77) u78 78)⟩,⟨Z1349,Z5044,Z1349,Z1349⟩,⟨Z2223,(R Z5757 u106 106),Z2223,Z2223⟩,⟨(R Z2998 u106 106),Z6934,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3355,Z7126,(R u65 Z32 65)⟩,⟨Z917,Z4480,Z917,Z917⟩,⟨(R u65 Z1694 65),(R Z5380 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2622,Z6182,Z2622,Z2622⟩⟩,⟨⟨Z277,Z3591,Z7399,Z277⟩,⟨Z1108,(R (R Z4810 u78 78) u91 91),Z1108,Z1108⟩,⟨(R u53 Z1874 53),(R Z5532 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2742 117),Z6602,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3839,Z7579,(R (R Z488 u78 78) u106 106)⟩,⟨Z1218,(R Z4902 u78 78),Z1218,Z1218⟩,⟨(R Z2055 u48 48),(R (R Z5650 u32 32) u96 96),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u128 Z2899 128),Z6824,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z710,(R Z4274 u106 106),(R Z7784 u111 111),Z710⟩,⟨Z1436,(R (R Z5116 u32 32) u96 96),Z1436,Z1436⟩,⟨(R Z2268 u48 48),(R Z5786 u106 106),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u121 Z3037 121),Z6976,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3417,Z7150,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z973 4),(R Z4572 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1760 u106 106),(R (R (R Z5437 u32 32) u91 91) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2666,Z6314,Z2666,Z2666⟩⟩,⟨⟨Z328,Z3651,Z7428,Z328⟩,⟨Z1127,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1127,Z1127⟩,⟨(R u46 Z1935 46),(R (R Z5590 u32 32) u96 96),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2761 53),Z6713,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z544 u91 91),Z3881,Z7647,(R Z544 u91 91)⟩,⟨(R u121 Z1271 121),(R (R Z4979 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2089 57),Z5685,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2928 57),Z6851,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z737,(R Z4354 u91 91),Z7835,Z737⟩,⟨(R u77 Z1481 77),(R (R Z5212 u91 91) u106 106),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R u46 Z2356 46),Z5858,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u128 Z3090 128),Z7010,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3488,Z7202,(R u68 Z164 68)⟩,⟨(R u68 Z1012 68),Z4690,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1799,(R (R Z5470 u91 91) u106 106),Z1799,Z1799⟩,⟨Z2692,Z6402,Z2692,Z2692⟩⟩,⟨⟨(R u68 Z361 68),Z3730,Z7456,(R u68 Z361 68)⟩,⟨Z1160,(R Z4851 u78 78),Z1160,Z1160⟩,⟨(R Z1976 u110 110),(R (R (R Z5609 u32 32) u96 96) u106 106),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2809 53),Z6738,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4002 u78 78),Z7698,(R u68 Z581 68)⟩,⟨Z1326,Z5003,Z1326,Z1326⟩,⟨(R u46 Z2149 46),Z5717,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z2946,Z6892,Z2946,Z2946⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4428 u32 32) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1531,Z5259,Z1531,Z1531⟩,⟨Z2420,Z5986,Z2420,Z2420⟩,⟨(R u46 Z3177 46),Z7070,(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 Z3301 128),Z7101,(R u1 Z18 1)⟩,⟨Z895,(R (R Z4459 u32 32) u96 96),Z895,Z895⟩,⟨Z1595,(R (R Z5343 u32 32) u96 96),Z1595,Z1595⟩,⟨Z2599,Z6110,Z2599,Z2599⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3550,Z7257,(R u77 (R u65 Z218 65) 77)⟩,⟨Z1087,(R Z4780 u78 78),Z1087,Z1087⟩,⟨(R u4 Z1838 4),(R (R Z5510 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2725 53),Z6510,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3803,Z7513,(R u65 Z427 65)⟩,⟨Z1189,(R Z4881 u78 78),Z1189,Z1189⟩,⟨Z2026,(R (R Z5638 u32 32) u96 96),Z2026,Z2026⟩,⟨Z2869,Z6786,Z2869,Z2869⟩⟩,⟨⟨(R u77 Z651 77),Z4182,Z7743,(R u77 Z651 77)⟩,⟨Z1364,Z5052,Z1364,Z1364⟩,⟨(R Z2236 u111 111),(R Z5763 u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3002 57),Z6939,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3373,Z7132,(R u4 (R u1 Z36 1) 4)⟩,⟨Z941,Z4506,Z941,Z941⟩,⟨Z1712,Z5408,Z1712,Z1712⟩,⟨Z2639,Z6202,Z2639,Z2639⟩⟩,⟨⟨Z289,Z3596,Z7405,Z289⟩,⟨Z1115,(R Z4814 u78 78),Z1115,Z1115⟩,⟨(R u117 Z1900 117),(R Z5548 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2748 117),Z6622,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z493,Z3859,Z7588,Z493⟩,⟨(R Z1230 u96 96),(R Z4922 u91 91),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2060,Z5661,Z2060,Z2060⟩,⟨(R u128 Z2903 128),Z6830,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z714,Z4309,(R Z7800 u111 111),Z714⟩,⟨(R Z1444 u91 91),(R (R Z5121 u32 32) u96 96),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2276,Z5794,Z2276,Z2276⟩,⟨Z3072,Z6983,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3424,(R Z7164 u111 111),(R u4 Z147 4)⟩,⟨(R u4 Z982 4),(R Z4582 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1764 u106 106),(R (R (R Z5441 u32 32) u91 91) u96 96),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2671,Z6322,Z2671,Z2671⟩⟩,⟨⟨Z333,Z3689,Z7435,Z333⟩,⟨Z1132,(R Z4838 u78 78),Z1132,Z1132⟩,⟨Z1947,(R (R Z5595 u32 32) u96 96),Z1947,Z1947⟩,⟨(R u117 Z2782 117),Z6719,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3885,Z7658,(R u4 Z551 4)⟩,⟨Z1288,(R (R Z4983 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u121 Z2121 121),Z5696,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2932 121),(R Z6860 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u77 Z745 77),(R (R Z4370 u32 32) u96 96),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨Z1495,(R (R Z5236 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u46 Z2366 46),Z5869,(R u46 Z2366 46),(R u46 Z2366 46)⟩,⟨(R u128 Z3097 128),(R Z7028 u111 111),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3495,Z7221,(R u68 Z168 68)⟩,⟨Z1023,Z4700,Z1023,Z1023⟩,⟨Z1808,(R Z5477 u91 91),Z1808,Z1808⟩,⟨Z2697,Z6430,Z2697,Z2697⟩⟩,⟨⟨(R u68 Z371 68),Z3738,Z7462,(R u68 Z371 68)⟩,⟨Z1164,(R Z4856 u78 78),Z1164,Z1164⟩,⟨Z1984,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1984,Z1984⟩,⟨(R u53 Z2819 53),Z6742,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4044 u78 78),Z7703,(R u68 Z589 68)⟩,⟨Z1331,(R Z5012 u106 106),Z1331,Z1331⟩,⟨Z2189,Z5722,Z2189,Z2189⟩,⟨(R u57 Z2950 57),(R Z6898 u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5275 u106 106),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u112 Z2498 112),Z6010,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨(R Z3209 u110 110),Z7075,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 (R Z3312 u96 96) 128),Z7113,(R u65 Z24 65)⟩,⟨Z903,(R (R Z4463 u32 32) u96 96),Z903,Z903⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5348 u32 32) u96 96),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2606,Z6126,Z2606,Z2606⟩⟩,⟨⟨Z249,Z3575,Z7263,Z249⟩,⟨Z1096,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z1096,Z1096⟩,⟨(R u68 Z1854 68),(R (R Z5515 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2731 53),Z6534,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z440,Z3826,(R Z7536 u111 111),Z440⟩,⟨(R Z1203 u32 32),(R Z4891 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2030,(R (R Z5642 u32 32) u96 96),Z2030,Z2030⟩,⟨(R Z2883 u64 64),Z6794,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z666,Z4198,(R Z7756 u111 111),Z666⟩,⟨Z1398,Z5068,Z1398,Z1398⟩,⟨(R Z2240 u111 111),(R Z5774 u106 106),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z3012 57),Z6944,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3380,Z7139,(R u68 (R u65 Z62 65) 68)⟩,⟨Z950,Z4520,Z950,Z950⟩,⟨Z1726,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1726,Z1726⟩,⟨Z2648,(R Z6222 u111 111),Z2648,Z2648⟩⟩,⟨⟨Z303,Z3635,Z7414,Z303⟩,⟨Z1119,(R Z4824 u78 78),Z1119,Z1119⟩,⟨(R u117 Z1909 117),Z5556,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2753,Z6646,Z2753,Z2753⟩⟩,⟨⟨Z517,Z3868,(R Z7615 u111 111),Z517⟩,⟨(R Z1234 u96 96),(R (R (R Z4953 u32 32) u91 91) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u112 Z2067 112),(R Z5667 u106 106),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2914 57),(R Z6836 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z724,(R (R (R Z4319 u32 32) u91 91) u96 96),Z7806,Z724⟩,⟨Z1448,(R (R Z5125 u32 32) u96 96),Z1448,Z1448⟩,⟨(R Z2292 u106 106),Z5812,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3076,Z6990,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3430,Z7191,(R u4 Z154 4)⟩,⟨(R u4 Z989 4),Z4616,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1787,(R Z5452 u91 91),Z1787,Z1787⟩,⟨Z2677,(R Z6340 u111 111),Z2677,Z2677⟩⟩,⟨⟨(R u4 Z340 4),Z3696,Z7442,(R u4 Z340 4)⟩,⟨Z1137,(R Z4843 u78 78),Z1137,Z1137⟩,⟨Z1962,(R (R Z5599 u32 32) u96 96),Z1962,Z1962⟩,⟨(R u117 Z2786 117),Z6726,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z3986 u78 78),(R Z7670 u111 111),(R u4 Z560 4)⟩,⟨Z1302,(R (R Z4988 u32 32) u96 96),Z1302,Z1302⟩,⟨(R u121 Z2128 121),Z5702,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2937 121),(R Z6875 u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z779 u32 32),(R Z4382 u106 106),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1507,(R (R Z5241 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2412,Z5958,Z2412,Z2412⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7040,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3501,Z7238,(R u68 Z172 68)⟩,⟨(R u53 Z1041 53),(R (R Z4736 u78 78) u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1816,(R Z5486 u91 91),Z1816,Z1816⟩,⟨Z2705,Z6454,Z2705,Z2705⟩⟩,⟨⟨(R u68 Z378 68),Z3754,(R Z7471 u111 111),(R u68 Z378 68)⟩,⟨Z1172,(R (R Z4860 u78 78) u106 106),Z1172,Z1172⟩,⟨Z2001,(R (R Z5619 u32 32) u96 96),Z2001,Z2001⟩,⟨(R u117 Z2833 117),Z6749,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u77 Z637 77),Z4076,Z7712,(R u77 Z637 77)⟩,⟨Z1337,(R Z5020 u106 106),Z1337,Z1337⟩,⟨Z2196,Z5730,Z2196,Z2196⟩,⟨(R u57 Z2954 57),Z6906,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4436 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1553,Z5290,Z1553,Z1553⟩,⟨Z2507,Z6032,Z2507,Z2507⟩,⟨(R Z3234 u64 64),Z7080,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34107 ok34107)
