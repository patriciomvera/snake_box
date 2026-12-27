import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s32551 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506467) (lf 1044939574134423612) (lf 90117)) (node (lf 3288670245) (lf 1144026464598868044) (lf 3288670245) (lf 3288670245)) (node (lf 14564270277) (lf 8265123228703135580212) (lf 14564270277) (lf 14564270277)) (node (lf 57731273252903) (lf 990868890009731084) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1646745) (lf 3424597) (lf 1646745) (lf 1646745)) (node (lf 105015240155303) (lf 1117018060974129252) (lf 105015240155303) (lf 105015240155303)) (node (lf 15101206733) (lf 1117018059967332406) (lf 15101206733) (lf 15101206733)) (node (lf 1859787) (lf 8117540248023215046670) (lf 1859787) (lf 1859787))) (node (node (lf 46732801155093) (lf 3539321) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025301) (lf 981879282807242796) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571222) (lf 9371909871923351961676) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023669) (lf 96767358402586) (lf 2023669) (lf 2023669))) (node (node (lf 14966546575) (lf 1035926877187244037) (lf 14966546575) (lf 14966546575)) (node (lf 17114325167) (lf 1026916379263664174) (lf 17114325167) (lf 17114325167)) (node (lf 15101321435) (lf 9150593986731289870426) (lf 15101321435) (lf 15101321435)) (node (lf 16376496348) (lf 8560145024297365651492) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 1204363) (lf 3522863) (lf 7969876249829001691198) (lf 1204363)) (node (lf 1400875) (lf 126450682986501) (lf 1400875) (lf 1400875)) (node (lf 1663115) (lf 9150620987438333214772) (lf 1663115) (lf 1663115)) (node (lf 66527500755045) (lf 990868890009960460) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9887652990688889487364) (lf 3473755) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11216124826914660876304) (lf 1144050653250650119) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6107586579) (lf 9371864826031473524794) (lf 6107586579) (lf 6107586579)) (node (lf 15906676941) (lf 7231952420594004721684) (lf 15906676941) (lf 15906676941))) (node (node (lf 1253401) (lf 810742499852582956) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 9371927868729675431980) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622509769) (lf 8855473095452583051340) (lf 123709622509769) (lf 123709622509769)) (node (lf 7852433461) (lf 891809487940616224) (lf 7852433461) (lf 7852433461))) (node (node (lf 1297089471455625232) (lf 123154362794038) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13356277955) (lf 8855446057362144362542) (lf 13356277955) (lf 13356277955)) (node (lf 2089183) (lf 8855473106447699329120) (lf 2089183) (lf 2089183)) (node (lf 3162371) (lf 11140562982) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3277113) (lf 118760409858116) (lf 1105927)) (node (lf 33538124898341) (lf 1117010364392734806) (lf 33538124898341) (lf 33538124898341)) (node (lf 121510062301381) (lf 981896874993221686) (lf 121510062301381) (lf 121510062301381)) (node (lf 128108608659657) (lf 7305586271203111387150) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 2214731791) (lf 3359079) (lf 2214731791) (lf 2214731791)) (node (lf 3691421747) (lf 8264952087519248678956) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610133) (lf 8486484160886587736122) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114718439) (lf 738672804677025814) (lf 17114718439) (lf 17114718439))) (node (node (lf 14564139161) (lf 1116987274514333740) (lf 14564139161) (lf 14564139161)) (node (lf 16711622825) (lf 810743594062610478) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357961290) (lf 1144034160575987796) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 7986667575) (lf 12751192096) (lf 7986667575) (lf 7986667575))) (node (node (lf 88255274414891845003001860) (lf 1008908577555300357) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 1144013269854765108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709890961617) (lf 15234875406) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178765) (lf 101166881374256) (lf 3178765) (lf 3178765)))) (node (node (node (lf 598033) (lf 3260741) (lf 598033) (lf 598033)) (node (lf 130303739076749) (lf 1026943867054456837) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966907023) (lf 1026938369496236086) (lf 14966907023) (lf 14966907023)) (node (lf 909411) (lf 7969786151448175050766) (lf 909411) (lf 909411))) (node (node (lf 1812111379) (lf 3441009) (lf 1812111379) (lf 1812111379)) (node (lf 31339638579221) (lf 8043618180232095678508) (lf 31339638579221) (lf 31339638579221)) (node (lf 52232641372183) (lf 9150666026733141884986) (lf 52232641372183) (lf 52232641372183)) (node (lf 132506789224625) (lf 96767089967126) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14698111115) (lf 1035923578652311557) (lf 14698111115) (lf 14698111115)) (node (lf 104466155454618) (lf 837765193840148526) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101305051) (lf 8412697199984778100822) (lf 15101305051) (lf 15101305051)) (node (lf 13872496543862660726840) (lf 8560081973902582349860) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 88859811084653856798556166) (lf 112159112200268) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 9150503893848021368884) (lf 1646665) (lf 1646665)) (node (lf 107598678076773038304280644) (lf 1007676) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162391) (lf 114361021104176) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 155659) (lf 3260709) (lf 13153894460) (lf 155659)) (node (lf 7046832169) (lf 119852807913477) (lf 7046832169) (lf 7046832169)) (node (lf 15638143177) (lf 9150566944242804670516) (lf 15638143177) (lf 15638143177)) (node (lf 131407277777095) (lf 90169349013516) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1006739467) (lf 3359063) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 1080990361923141639) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174948553) (lf 1144040757645852726) (lf 16174948553) (lf 16174948553)) (node (lf 1941613) (lf 127552879132686) (lf 1941613) (lf 1941613))) (node (node (lf 12147925139) (lf 3359103) (lf 12147925139) (lf 12147925139)) (node (lf 1098979476296319124) (lf 1080958476085788716) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1777753) (lf 8855419052257054507084) (lf 1777753) (lf 1777753)) (node (lf 2023635) (lf 792723697592205344) (lf 2023635) (lf 2023635))) (node (node (lf 14966841495) (lf 1116991671687872519) (lf 14966841495) (lf 14966841495)) (node (lf 17114325167) (lf 1144009971320127534) (lf 17114325167) (lf 17114325167)) (node (lf 15101321431) (lf 9150612001129799385178) (lf 15101321431) (lf 15101321431)) (node (lf 16376496348) (lf 8560172045895129923620) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 1597587) (lf 3375413) (lf 108864402407486) (lf 1597587)) (node (lf 3959775243) (lf 136347495596037) (lf 3959775243) (lf 3959775243)) (node (lf 44535388921925) (lf 9372062981116543303732) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642341) (lf 7969849200743446724620) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13758734477) (lf 3318163) (lf 13758734477) (lf 13758734477)) (node (lf 132503030849705) (lf 7527055302971760164908) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698569923) (lf 1026922976333430842) (lf 14698569923) (lf 14698569923)) (node (lf 15906480301) (lf 990873288056471572) (lf 15906480301) (lf 15906480301))) (node (node (lf 5972893719) (lf 837764097751072812) (lf 5972893719) (lf 5972893719)) (node (lf 31339772813353) (lf 9150593961442522431532) (lf 31339772813353) (lf 31339772813353)) (node (lf 136903762043033) (lf 9372062994310682837068) (lf 136903762043033) (lf 136903762043033)) (node (lf 2007269) (lf 11811553312) (lf 2007269) (lf 2007269))) (node (node (lf 3422855203) (lf 131950321729590) (lf 3422855203) (lf 3422855203)) (node (lf 14161600707) (lf 9150611976940543574062) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018385) (lf 9372026976508780085344) (lf 53332690018385) (lf 53332690018385)) (node (lf 3416479) (lf 104464745218086) (lf 3416479) (lf 3416479)))) (node (node (node (lf 581639) (lf 3440955) (lf 8560226107782356140102) (lf 581639)) (node (lf 26941055082509) (lf 1008926172358901850) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 1080976068271767606) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789388457) (lf 84671925010446) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3288473613) (lf 3506535) (lf 3288473613) (lf 3288473613)) (node (lf 3691405347) (lf 9371756731943835041836) (lf 3691405347) (lf 3691405347)) (node (lf 102762974708232082422267924) (lf 8412724206189379584058) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114718383) (lf 82467398877206) (lf 17114718383) (lf 17114718383))) (node (node (lf 1270046982567772170) (lf 95666437537838) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 34638710399003) (lf 8264952088618760306734) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584825607806998102042) (lf 1117015860944044116) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17114783975) (lf 1044943972181000224) (lf 17114783975) (lf 17114783975))) (node (node (lf 6641602578041397330052) (lf 1026922978548154426) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 8264979113515059462196) (lf 1630279) (lf 1630279)) (node (lf 123709958095056) (lf 811040) (lf 123709958095056) (lf 123709958095056)) (node (lf 3293453) (lf 1044931877553012784) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1187975) (lf 3227975) (lf 1187975) (lf 1187975)) (node (lf 1062944631225090188) (lf 1080987063388209159) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1071978771065159822) (lf 1008926169741606966) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 811083) (lf 990869989521588238) (lf 811083) (lf 811083))) (node (node (lf 5570256915) (lf 3391859) (lf 5570256915) (lf 5570256915)) (node (lf 33538930286613) (lf 9150422824656682041388) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110882003) (lf 981896874993287244) (lf 122610110882003) (lf 122610110882003)) (node (lf 1085498367919390896) (lf 10066821142) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14832328845) (lf 1144009971924451374) (lf 14832328845) (lf 14832328845)) (node (lf 33539064504365) (lf 8412553062806469427246) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101305037) (lf 8412724221582542372950) (lf 15101305037) (lf 15101305037)) (node (lf 136905641238745) (lf 7969822192339821985828) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 127004935774371) (lf 1026932874152804428) (lf 127004935774371) (lf 127004935774371)) (node (lf 7047028807) (lf 1008905279020630068) (lf 7047028807) (lf 7047028807)) (node (lf 130307766132933) (lf 14496325720) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293463) (lf 122057602613296) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548883) (lf 3375405) (lf 990910671452045372) (lf 548883)) (node (lf 12416524455) (lf 123151745449989) (lf 12416524455) (lf 12416524455)) (node (lf 6107521091) (lf 8855446060660679245876) (lf 6107521091) (lf 6107521091)) (node (lf 135805189808295) (lf 8117360102938608271372) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5033385995) (lf 3178841) (lf 5033385995) (lf 5033385995)) (node (lf 8781505959783715651726) (lf 1144040757645852677) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8855446076609772716176) (lf 918836584202731578) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7315693645) (lf 81367887249428) (lf 7315693645) (lf 7315693645))) (node (node (lf 47832447000599) (lf 3473791) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772796967) (lf 8265105209906579554348) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348809) (lf 8486511192379956658252) (lf 53332287348809) (lf 53332287348809)) (node (lf 1728691) (lf 990882084149297184) (lf 1728691) (lf 1728691))) (node (node (lf 122058542629014) (lf 1144013269854748679) (lf 122058542629014) (lf 122058542629014)) (node (lf 1556656) (lf 9371909855430677545006) (lf 1556656) (lf 1556656)) (node (lf 14967070935) (lf 9371981937213971415130) (lf 14967070935) (lf 14967070935)) (node (lf 14093884496544902398014) (lf 120957285662756) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 106501) (lf 3359031) (lf 118760007204926) (lf 106501)) (node (lf 11611234443) (lf 139646903238740) (lf 11611234443) (lf 11611234443)) (node (lf 51132727140365) (lf 1008908577555300406) (lf 51132727140365) (lf 51132727140365)) (node (lf 66527500738601) (lf 8117450174931155845132) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9961448974183116652550) (lf 3490145) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 132503030833321) (lf 8412499018511429255212) (lf 132503030833321) (lf 132503030833321)) (node (lf 48933972369477) (lf 1144016568389894202) (lf 48933972369477) (lf 48933972369477)) (node (lf 7584210991) (lf 8560145015501272629268) (lf 7584210991) (lf 7584210991))) (node (node (lf 3825475609) (lf 94566926155820) (lf 3825475609) (lf 3825475609)) (node (lf 66524279119897) (lf 9150611975841031946284) (lf 66524279119897) (lf 66524279119897)) (node (lf 1117012018962432152) (lf 1080981565829988436) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8523817079) (lf 107756703416352) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013838499) (lf 139646903238710) (lf 12013838499) (lf 12013838499)) (node (lf 55531042021443) (lf 9372062977818008420398) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332555800609) (lf 9150666049822886068324) (lf 53332555800609) (lf 53332555800609)) (node (lf 3547567) (lf 108862791794726) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1630343) (lf 3244349) (lf 127557308317776) (lf 1630343)) (node (lf 90673421238059478307651596) (lf 1080983764853276677) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854107422429315212) (lf 119852807913526) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150666052579048063144) (lf 828740400520101902) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5436219409) (lf 3391851) (lf 5436219409) (lf 5436219409)) (node (lf 12148170915) (lf 981879282806997036) (lf 12148170915) (lf 12148170915)) (node (lf 52232775721043) (lf 9371954898024021098554) (lf 52232775721043) (lf 52232775721043)) (node (lf 62129454063665) (lf 990874387567869974) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1532059) (lf 837765192095219719) (lf 1532059) (lf 1532059)) (node (lf 34638576050203) (lf 918829986595913774) (lf 34638576050203) (lf 34638576050203)) (node (lf 990912328639266970) (lf 1117018059967332436) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 66528440295481) (lf 14496235552) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 8412526040113757855876) (lf 1080966174076698682) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12027736550504384708614) (lf 9150422829054728552500) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 843875) (lf 11812167728) (lf 843875) (lf 843875)) (node (lf 3244303) (lf 104465416306736) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1187973) (lf 3440973) (lf 1187973) (lf 1187973)) (node (lf 26941189316623) (lf 1144037459580928096) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192781) (lf 1117012562409111606) (lf 62128917192781) (lf 62128917192781)) (node (lf 109412288176133264657432618) (lf 104463134605326) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14161191059) (lf 3539315) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 8043699245025388494892) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653084887) (lf 1080976068271833164) (lf 135804653084887) (lf 135804653084887)) (node (lf 958547) (lf 114359276273686) (lf 958547) (lf 958547))) (node (node (lf 14765211796) (lf 98961684070405) (lf 14765211796) (lf 14765211796)) (node (lf 34638576148527) (lf 9371783754641110941742) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826911) (lf 9371972927815693402198) (lf 1826911) (lf 1826911)) (node (lf 1121531563521933528) (lf 972867685371576356) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1035920284480454790) (lf 1080976069815566412) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973352521) (lf 1116991671688134708) (lf 5973352521) (lf 5973352521)) (node (lf 134705543946405) (lf 6493893502061884063756) (lf 134705543946405) (lf 134705543946405)) (node (lf 3277083) (lf 12348522552) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 1044957166320730172) (lf 1138823)) (node (lf 15637749925) (lf 125351037140997) (lf 15637749925) (lf 15637749925)) (node (lf 14698520779) (lf 8855464075059188760628) (lf 14698520779) (lf 14698520779)) (node (lf 9076843046387410583718) (lf 7231952416195958210572) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 13624254603) (lf 3342681) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688749) (lf 1117024657037197319) (lf 62125695688749) (lf 62125695688749)) (node (lf 5704933443) (lf 8412634134196832010298) (lf 5704933443) (lf 5704933443)) (node (lf 1974509) (lf 7969732111551181389844) (lf 1974509) (lf 1974509))) (node (node (lf 10256777044238889312262) (lf 8926167047) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 65425170178103) (lf 8412697176895033917484) (lf 65425170178103) (lf 65425170178103)) (node (lf 66526963769369) (lf 8486529206778466173004) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121131093) (lf 11140382752) (lf 8121131093) (lf 8121131093))) (node (node (lf 158331889188880) (lf 119855693643830) (lf 158331889188880) (lf 158331889188880)) (node (lf 4765294659) (lf 9150566940944269787182) (lf 4765294659) (lf 4765294659)) (node (lf 1827035) (lf 8486529217773582450784) (lf 1827035) (lf 1827035)) (node (lf 140204243271870) (lf 8560081975002093977638) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1155205) (lf 3506487) (lf 8560181070686570725444) (lf 1155205)) (node (lf 12550758563) (lf 1008923970718318599) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939109294114947084) (lf 1116994970222805046) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807751488355205487591464) (lf 118756651761676) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1171595) (lf 3424613) (lf 1171595) (lf 1171595)) (node (lf 16174686377) (lf 7527082324569524437036) (lf 16174686377) (lf 16174686377)) (node (lf 46734814781461) (lf 9150548933142830039098) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194343) (lf 120956211920916) (lf 16175194343) (lf 16175194343))) (node (node (lf 12416393367) (lf 1026915282100977708) (lf 12416393367) (lf 12416393367)) (node (lf 11511308765289616048152) (lf 9371981911925203976236) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 52233044189211) (lf 1026940568519524436) (lf 52233044189211) (lf 52233044189211)) (node (lf 8523800679) (lf 491552) (lf 8523800679) (lf 8523800679))) (node (node (lf 24741763391523) (lf 102263507550266) (lf 24741763391523) (lf 24741763391523)) (node (lf 97926681079912863791333380) (lf 1008905279020384308) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517664) (lf 9372026979807314968678) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3227913) (lf 127554489745446) (lf 3227913) (lf 3227913)))) (node (node (node (lf 335879) (lf 3424579) (lf 122060555403356) (lf 335879)) (node (lf 95119232770189) (lf 1117012562409111557) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027382927) (lf 136347495596086) (lf 14027382927) (lf 14027382927)) (node (lf 9150666052578913616040) (lf 9529720846) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 11879456909) (lf 3539307) (lf 11879456909) (lf 11879456909)) (node (lf 837768498751226002) (lf 1144008871808253996) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 65427317923927) (lf 9371972912422530613306) (lf 65427317923927) (lf 65427317923927)) (node (lf 13577312605488510795824) (lf 7305658333195195957270) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14698373275) (lf 963865986829303854) (lf 14698373275) (lf 14698373275)) (node (lf 94905178115550791936065562) (lf 1080959575597170734) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332555817037) (lf 1117024657037197396) (lf 53332555817037) (lf 53332555817037)) (node (lf 13872496543863466164312) (lf 7969741127546529169444) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 30239724199971) (lf 1116994971229945914) (lf 30239724199971) (lf 30239724199971)) (node (lf 15503777987) (lf 8043699249423435006004) (lf 15503777987) (lf 15503777987)) (node (lf 1892579) (lf 104460248924220) (lf 1892579) (lf 1892579)) (node (lf 3227925) (lf 107763951239216) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1253521) (lf 3260753) (lf 1253521) (lf 1253521)) (node (lf 91277957880799342247591950) (lf 1080989263820882020) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12396644407632368042000) (lf 1080987063388209206) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1941675) (lf 8117459183229922230286) (lf 1941675) (lf 1941675))) (node (node (lf 12013756563) (lf 3424633) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740181) (lf 8855355984270085161004) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976533143) (lf 8265105227498765598796) (lf 122609976533143) (lf 122609976533143)) (node (lf 811091) (lf 792718200034033690) (lf 811091) (lf 811091))) (node (node (lf 10403111055) (lf 981883683873701940) (lf 10403111055) (lf 10403111055)) (node (lf 12819325103) (lf 9150503890549486485550) (lf 12819325103) (lf 12819325103)) (node (lf 69825364451415) (lf 9372062999808240975958) (lf 69825364451415) (lf 69825364451415)) (node (lf 1121530463204868280) (lf 11006345252) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 2751782949) (lf 1117004866834595916) (lf 2751782949) (lf 2751782949)) (node (lf 14027399367) (lf 8412679166894570913844) (lf 14027399367) (lf 14027399367)) (node (lf 9003056068993060733092) (lf 8117234002149041668108) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277089) (lf 882809985133166652) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 12751192124) (lf 155653)) (node (lf 3825541157) (lf 117656670355540) (lf 3825541157) (lf 3825541157)) (node (lf 15638012101) (lf 8412697181293080428596) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563847118798918) (lf 6789140486433576091660) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1646761) (lf 3473749) (lf 1646761) (lf 1646761)) (node (lf 97318524477583) (lf 1144039658604183652) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948557) (lf 1144039658134208566) (lf 16174948557) (lf 16174948557)) (node (lf 1859755) (lf 118756785979406) (lf 1859755) (lf 1859755))) (node (node (lf 10182836929063844724740) (lf 3187075) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702322458773) (lf 1008900880974118956) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076770979996205891734) (lf 8265123241897275113548) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007267) (lf 10335256602) (lf 2007267) (lf 2007267))) (node (node (lf 14966841499) (lf 1080962875541815348) (lf 14966841499) (lf 14966841499)) (node (lf 2089151) (lf 1035923578652622894) (lf 2089151) (lf 2089151)) (node (lf 140202833862875) (lf 9371954915616207143002) (lf 140202833862875) (lf 140202833862875)) (node (lf 1999084) (lf 104464611000356) (lf 1999084) (lf 1999084)))) (node (node (node (lf 1335435) (lf 3244337) (lf 8117450202418946539582) (lf 1335435)) (node (lf 3154485291) (lf 126452763508820) (lf 3154485291) (lf 3154485291)) (node (lf 14698504387) (lf 9371981916323250487348) (lf 14698504387) (lf 14698504387)) (node (lf 57731273498697) (lf 999876089398919180) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9887797105876965343236) (lf 3490139) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879702701) (lf 1144050653854679160) (lf 11879702701) (lf 11879702701)) (node (lf 14698602707) (lf 963872580610719802) (lf 14698602707) (lf 14698602707)) (node (lf 15906676909) (lf 8191183112428646236180) (lf 15906676909) (lf 15906676909))) (node (node (lf 1677910037) (lf 810742499986800684) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855638) (lf 8412724198492798189612) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136904298930391) (lf 9371981929517390020684) (lf 136904298930391) (lf 136904298930391)) (node (lf 2040053) (lf 972874282441244704) (lf 2040053) (lf 2040053))) (node (node (lf 1297089471455625232) (lf 125353251864630) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13624713411) (lf 9150593962542034059310) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 9150621011627589025888) (lf 1843297) (lf 1843297)) (node (lf 3227907) (lf 7969849215037097885734) (lf 3227907) (lf 3227907)))) (node (node (node (lf 122887) (lf 3309881) (lf 120959433146436) (lf 122887)) (node (lf 24741897609229) (lf 1144031962022789206) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323589) (lf 1008918473160097846) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905372803303) (lf 8117243010447808053262) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3288473615) (lf 3408231) (lf 3288473615) (lf 3288473615)) (node (lf 3959857203) (lf 8412526040109193527340) (lf 3959857203) (lf 3959857203)) (node (lf 51132995510293) (lf 8855419042361449857082) (lf 51132995510293) (lf 51132995510293)) (node (lf 1958119) (lf 747680004065984534) (lf 1958119) (lf 1958119))) (node (node (lf 1269787) (lf 1144008872278605868) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 6862999539014284247086) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608357357961242) (lf 1026943867054456916) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17114800375) (lf 990899676335603744) (lf 17114800375) (lf 17114800375))) (node (node (lf 125905692565667) (lf 1008908580038639674) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026930679425286276) (lf 7527109350565335220276) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1013431976714764496) (lf 6644269088) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3195149) (lf 882802288551755824) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598041) (lf 3342661) (lf 598041) (lf 598041)) (node (lf 792728653582860428) (lf 1026943867054456839) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1071978771065159878) (lf 1080981565829988406) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1007727) (lf 8117360104038119899150) (lf 1007727) (lf 1007727))) (node (node (lf 3422724115) (lf 3457393) (lf 3422724115) (lf 3422724115)) (node (lf 33538661834773) (lf 8264979109117012951084) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511432038939215151174) (lf 9372026955618059157562) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1085498367919587536) (lf 7969822184643240591382) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14698373275) (lf 1080959577006932014) (lf 14698373275) (lf 14698373275)) (node (lf 104466155389082) (lf 7896044228741662457902) (lf 104466155389082) (lf 104466155389082)) (node (lf 14832853197) (lf 8855419057754612645974) (lf 14832853197) (lf 14832853197)) (node (lf 13872496542763149099064) (lf 96768029491236) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 88859811120682653817520134) (lf 112155823800327) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4899528773) (lf 9371864822732938641460) (lf 4899528773) (lf 4899528773)) (node (lf 107598678076773038304280612) (lf 882809987213590590) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211543) (lf 8560262124484747264048) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286731) (lf 3227943) (lf 990900775847247932) (lf 286731)) (node (lf 7046897705) (lf 119855693643860) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 9371927873127721943092) (lf 1663051) (lf 1663051)) (node (lf 131407277777063) (lf 91268860657676) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1812045835) (lf 3408215) (lf 1812045835) (lf 1812045835)) (node (lf 7010555477762724118670) (lf 1080990363466727526) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16175079633) (lf 1117024657037197366) (lf 16175079633) (lf 16175079633)) (node (lf 7584194661) (lf 7969669061156398088212) (lf 7584194661) (lf 7584194661))) (node (node (lf 12147957909) (lf 3383707) (lf 12147957909) (lf 12147957909)) (node (lf 1098977826827436180) (lf 1116987273641623596) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287348821) (lf 9150566957436944203852) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023603) (lf 828752495148040224) (lf 2023603) (lf 2023603))) (node (node (lf 14966841487) (lf 1116991672695062580) (lf 14966841487) (lf 14966841487)) (node (lf 12819308721) (lf 8043744282121173909550) (lf 12819308721) (lf 12819308721)) (node (lf 17114603743) (lf 9371972930014716657754) (lf 17114603743) (lf 17114603743)) (node (lf 2089087) (lf 107763145932836) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597603) (lf 3424565) (lf 114361960628286) (lf 1597603)) (node (lf 11745468587) (lf 136348368306260) (lf 11745468587) (lf 11745468587)) (node (lf 42336231399437) (lf 918836583665713206) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454227529) (lf 8191210129628363997196) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7527046280383705464964) (lf 3375457) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702673) (lf 783720898799976492) (lf 11879702673) (lf 11879702673)) (node (lf 14698569875) (lf 1035930175722389562) (lf 14698569875) (lf 14698569875)) (node (lf 1957999) (lf 1044916484390223892) (lf 1957999) (lf 1957999))) (node (node (lf 2214797333) (lf 918828887084204037) (lf 2214797333) (lf 2214797333)) (node (lf 66524279136309) (lf 9371954890327439704108) (lf 66524279136309) (lf 66524279136309)) (node (lf 1117015867454570696) (lf 981902372551442516) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2007221) (lf 891813885987192864) (lf 2007221) (lf 2007221))) (node (node (lf 87650737709102135901454371) (lf 131948911968263) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8338874188302428700867) (lf 9371972905825460846638) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018337) (lf 9372063005305799114848) (lf 53332690018337) (lf 53332690018337)) (node (lf 3449251) (lf 7969876236634862157862) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1171591) (lf 3473723) (lf 118761215164496) (lf 1171591)) (node (lf 33538393350157) (lf 1026940570734198874) (lf 33538393350157) (lf 33538393350157)) (node (lf 121509793800333) (lf 1117004865827602486) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905372803273) (lf 738668406630514702) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5435957261) (lf 3228009) (lf 5435957261) (lf 5435957261)) (node (lf 3691405331) (lf 837764092583657516) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726246480931749908) (lf 8486511182484352008250) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1958063) (lf 855766396733489174) (lf 1958063) (lf 1958063))) (node (node (lf 1270064574753816586) (lf 95666571755566) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 33539064487963) (lf 9150395804158429397038) (lf 33539064487963) (lf 33539064487963)) (node (lf 122610245066907) (lf 1144037459110920276) (lf 122610245066907) (lf 122610245066907)) (node (lf 17114783959) (lf 13288128544) (lf 17114783959) (lf 17114783959))) (node (node (lf 8412490009117514285188) (lf 1026922978682372154) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027664485213765386246) (lf 8412553066105004310580) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 123709958062288) (lf 855775195309785126) (lf 123709958062288) (lf 123709958062288)) (node (lf 3326221) (lf 11811651632) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1253511) (lf 3260743) (lf 1253511) (lf 1253511)) (node (lf 1062946280693858444) (lf 1117015861816655968) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1071978771065127054) (lf 1026940568519524406) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 811051) (lf 9529950222) (lf 811051) (lf 811051))) (node (node (lf 10134659219) (lf 3424627) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 9371783753541599313964) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748167) (lf 1008918473160163404) (lf 119311441748167) (lf 119311441748167)) (node (lf 1085498367650955440) (lf 8117423158830949711894) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14832279693) (lf 98964972421172) (lf 14832279693) (lf 14832279693)) (node (lf 173726931304500) (lf 8486340039101441851438) (lf 173726931304500) (lf 173726931304500)) (node (lf 15101305037) (lf 8855446079352376918102) (lf 15101305037) (lf 15101305037)) (node (lf 136905641238713) (lf 8560118002699601379364) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 127005338427555) (lf 1026932871938015239) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416069) (lf 1026919677798547508) (lf 5436416069) (lf 5436416069)) (node (lf 134705812644037) (lf 14764761180) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326231) (lf 127555160834096) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440941) (lf 14496235580) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 123154228576340) (lf 15637749927) (lf 15637749927)) (node (lf 6107521035) (lf 9150593965840568942644) (lf 6107521035) (lf 6107521035)) (node (lf 9076870068535266394310) (lf 8191147079233580695564) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9597722763) (lf 3211609) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715618958) (lf 1144040758115811430) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 7896125300132025040954) (lf 1728595) (lf 1728595)) (node (lf 7315693613) (lf 855765297221861396) (lf 7315693613) (lf 7315693613))) (node (node (lf 10256632912558071889926) (lf 3506559) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 31339772796951) (lf 9150548925446248644652) (lf 31339772796951) (lf 31339772796951)) (node (lf 66526963769431) (lf 8855446073854818779212) (lf 66526963769431) (lf 66526963769431)) (node (lf 1108019663920054450) (lf 792724797103849504) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 122058542629006) (lf 1144013270459334708) (lf 122058542629006) (lf 122058542629006)) (node (lf 12752191664) (lf 8265123225404600696878) (lf 12752191664) (lf 12752191664)) (node (lf 140202699612375) (lf 9150666044325327929434) (lf 140202699612375) (lf 140202699612375)) (node (lf 14093884496544365527102) (lf 122056797306916) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 172037) (lf 3408183) (lf 120959030493246) (lf 172037)) (node (lf 11745452195) (lf 139646433132551) (lf 11745452195) (lf 11745452195)) (node (lf 51132458639373) (lf 1026922976333217846) (lf 51132458639373) (lf 51132458639373)) (node (lf 66528037642313) (lf 8560172032700990390284) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1215997189231337478) (lf 3514795) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 11879686289) (lf 9371729710346070769708) (lf 11879686289) (lf 11879686289)) (node (lf 48933972369429) (lf 8043744288718243676218) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523735143) (lf 104463537258516) (lf 8523735143) (lf 8523735143))) (node (node (lf 5972959257) (lf 981879285692973100) (lf 5972959257) (lf 5972959257)) (node (lf 11511025036863824265240) (lf 9371972904725949218860) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9150593986187843141784) (lf 1117010363385823316) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8121147495) (lf 108856349261856) (lf 8121147495) (lf 8121147495))) (node (node (lf 11476983971) (lf 139647037456438) (lf 11476983971) (lf 11476983971)) (node (lf 55530505183301) (lf 918833285130797108) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332555735073) (lf 9372026978707803340900) (lf 53332555735073) (lf 53332555735073)) (node (lf 3383707) (lf 8117540261217354580006) (lf 3383707) (lf 3383707)))) (node (node (node (lf 57349) (lf 3309885) (lf 8191345279398627213400) (lf 57349)) (node (lf 90673421238057828838834188) (lf 1080983766262743130) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966989003) (lf 123151745450038) (lf 14966989003) (lf 14966989003)) (node (lf 8855486620552901755048) (lf 78069352366094) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9731956877) (lf 3441003) (lf 9731956877) (lf 9731956877)) (node (lf 12148170899) (lf 1008900880973873196) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587207) (lf 8486529196882861523002) (lf 48934106587207) (lf 48934106587207)) (node (lf 13577312605488510992464) (lf 1044917583901622294) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1794203) (lf 837765197262700590) (lf 1794203) (lf 1794203)) (node (lf 32439015923739) (lf 95663149203502) (lf 32439015923739) (lf 32439015923739)) (node (lf 999919527894007962) (lf 1144039658134208596) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 66528306077785) (lf 14764703776) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1368103) (lf 1080966174210916410) (lf 1368103) (lf 1368103)) (node (lf 14430052551) (lf 9371783757939645825076) (lf 14430052551) (lf 14430052551)) (node (lf 811075) (lf 855785090914435128) (lf 811075) (lf 811075)) (node (lf 3260687) (lf 7305793455477668479024) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1253509) (lf 3457357) (lf 1253509) (lf 1253509)) (node (lf 34637904994319) (lf 1144037459110920199) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843418129) (lf 1144034160575987766) (lf 62127843418129) (lf 62127843418129)) (node (lf 1958125) (lf 7305793436785970806798) (lf 1958125) (lf 1958125))) (node (node (lf 10403111059) (lf 3252619) (lf 10403111059) (lf 10403111059)) (node (lf 93091568007182266614972436) (lf 8265060173910305767468) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 119311441649815) (lf 1117004865827668044) (lf 119311441649815) (lf 119311441649815)) (node (lf 974947) (lf 8117540252421261557782) (lf 974947) (lf 974947))) (node (node (lf 14765211788) (lf 98964972666932) (lf 14765211788) (lf 14765211788)) (node (lf 69823216705591) (lf 918829987132964910) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034775) (lf 8855473100950141190230) (lf 53332690034775) (lf 53332690034775)) (node (lf 1121531563521933496) (lf 990882084149493796) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1035923583082487942) (lf 1117004865827602437) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047094345) (lf 1144013269855010868) (lf 7047094345) (lf 7047094345)) (node (lf 9003074085041039229124) (lf 8117206980551277395980) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178785) (lf 104465953177656) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1204359) (lf 3408175) (lf 14898937916) (lf 1204359)) (node (lf 12416589993) (lf 125353251864660) (lf 12416589993) (lf 12416589993)) (node (lf 13758980235) (lf 9150611980239078457396) (lf 13758980235) (lf 13758980235)) (node (lf 9076870067985174806694) (lf 855760899175579660) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11476885643) (lf 3359067) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688745) (lf 1144046255673950320) (lf 62125695688745) (lf 62125695688745)) (node (lf 5704933395) (lf 8486421110491804434490) (lf 5704933395) (lf 5704933395)) (node (lf 16175177933) (lf 8560027921910960783380) (lf 16175177933) (lf 16175177933))) (node (node (lf 14429659287) (lf 126452897726469) (lf 14429659287) (lf 14429659287)) (node (lf 31339772698647) (lf 8486484153190006341676) (lf 31339772698647) (lf 31339772698647)) (node (lf 103971162662587912732344344) (lf 8855464088253328293964) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8121131061) (lf 828759092217905184) (lf 8121131061) (lf 8121131061))) (node (node (lf 1297089471455625232) (lf 123151745204229) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5570601027) (lf 9371927869829187059758) (lf 5570601027) (lf 5570601027)) (node (lf 17114587351) (lf 8855464099248444571744) (lf 17114587351) (lf 17114587351)) (node (lf 140204243140798) (lf 96768163708966) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1220741) (lf 3522871) (lf 108864805060676) (lf 1220741)) (node (lf 12550758539) (lf 1026938369496236039) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939107644646129676) (lf 1144016568389681206) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 108807751488355205353373736) (lf 127552744914956) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1433743) (lf 3457381) (lf 1433743) (lf 1433743)) (node (lf 16174686353) (lf 810742496564248620) (lf 16174686353) (lf 16174686353)) (node (lf 51133264076869) (lf 9371909862027747311674) (lf 51133264076869) (lf 51133264076869)) (node (lf 17114734831) (lf 8560289130689348747284) (lf 17114734831) (lf 17114734831))) (node (node (lf 14563877015) (lf 1035922479140667397) (lf 14563877015) (lf 14563877015)) (node (lf 12416622761) (lf 9150666019036560490540) (lf 12416622761) (lf 12416622761)) (node (lf 52232909905947) (lf 1035947767908483156) (lf 52232909905947) (lf 52232909905947)) (node (lf 8523800663) (lf 882809985133166624) (lf 8523800663) (lf 8523800663))) (node (node (lf 55528894341157) (lf 102263641767994) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115941660810297348) (lf 1026919677798301748) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600452128) (lf 9372063008604333998182) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3260681) (lf 828759092486406192) (lf 3260681) (lf 3260681)))) (node (node (node (lf 598023) (lf 3490115) (lf 598023) (lf 598023)) (node (lf 97318390243469) (lf 1117012563415990362) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845521) (lf 139646433132598) (lf 16040845521) (lf 16040845521)) (node (lf 893027) (lf 90169483231246) (lf 893027) (lf 893027))) (node (node (lf 14026940557) (lf 3285391) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 7527109346167288709164) (lf 1482805) (lf 1482805)) (node (lf 52232775720983) (lf 8855473085556978401338) (lf 52232775720983) (lf 52232775720983)) (node (lf 13577312604388730732592) (lf 91269531746326) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12550627475) (lf 981880385338818606) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124557991190806554) (lf 1116988373153005614) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 51133398294605) (lf 1144046255204073556) (lf 51133398294605) (lf 51133398294605)) (node (lf 13872496543863466164280) (lf 6789194542823244169252) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 56628540137507) (lf 1144016568860000314) (lf 56628540137507) (lf 56628540137507)) (node (lf 127008023044291) (lf 8265060178308352278580) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859779) (lf 114355853721660) (lf 1859779) (lf 1859779)) (node (lf 3277077) (lf 7969885249331675054128) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1384593) (lf 3342673) (lf 1384593) (lf 1384593)) (node (lf 91277957943850287122169870) (lf 1117018059967332357) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396716465226405969936) (lf 1117015860944044086) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1958115) (lf 8560181040999756775438) (lf 1958115) (lf 1958115))) (node (node (lf 14161240211) (lf 3449251) (lf 14161240211) (lf 14161240211)) (node (lf 99517816152213) (lf 9150503889449974857772) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 8412679180088710447180) (lf 135804116066455) (lf 135804116066455)) (node (lf 811059) (lf 990876586591125530) (lf 811059) (lf 811059))) (node (node (lf 12819062935) (lf 1008905281503756340) (lf 12819062935) (lf 12819062935)) (node (lf 1564859) (lf 963865983540953134) (lf 1564859) (lf 1564859)) (node (lf 1576312652513886294) (lf 8412724223781565628506) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 1040507) (lf 7231979450987862016036) (lf 1040507) (lf 1040507))) (node (node (lf 3288670247) (lf 1144026463994478597) (lf 3288670247) (lf 3288670247)) (node (lf 14564270279) (lf 8855401024664405458996) (lf 14564270279) (lf 14564270279)) (node (lf 9003074083391570215076) (lf 8191020978444014092300) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326241) (lf 936853181466918972) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 548869) (lf 3195173) (lf 990899676335603772) (lf 548869)) (node (lf 7046766629) (lf 117653516222471) (lf 7046766629) (lf 7046766629)) (node (lf 14564335817) (lf 8486484157588052852788) (lf 14564335817) (lf 14564335817)) (node (lf 108203214782563847118798886) (lf 7969732107153134878732) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7379454317793767374980) (lf 3490133) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 131403519221927) (lf 1144039658738401380) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027432081) (lf 1080990361923141686) (lf 14027432081) (lf 14027432081)) (node (lf 1663147) (lf 120955809267726) (lf 1663147) (lf 1663147))) (node (node (lf 10182981044251920580612) (lf 3219847) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 828761849185206420) (lf 1026915279752036396) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076798002144061472918) (lf 8412697194487219961932) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007251) (lf 8117459189826991996954) (lf 2007251) (lf 2007251))) (node (node (lf 12819030159) (lf 1116991671687872517) (lf 12819030159) (lf 12819030159)) (node (lf 12819325103) (lf 1080959575597416494) (lf 12819325103) (lf 12819325103)) (node (lf 15101321435) (lf 8486529214475047567450) (lf 15101321435) (lf 15101321435)) (node (lf 1999068) (lf 7674728330355460833316) (lf 1999068) (lf 1999068)))) (node (node (node (lf 1597579) (lf 3260721) (lf 107764890763326) (lf 1597579)) (node (lf 3959791659) (lf 131950321729620) (lf 3959791659) (lf 3959791659)) (node (lf 14698504331) (lf 9150666023434607001652) (lf 14698504331) (lf 14698504331)) (node (lf 66528037642343) (lf 1044912086343712780) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9887797121270329483268) (lf 3539291) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 132503030849709) (lf 783720896786710572) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134467) (lf 981886979388637242) (lf 14430134467) (lf 14430134467)) (node (lf 1941709) (lf 101165002326036) (lf 1941709) (lf 1941709))) (node (node (lf 2214797335) (lf 94566925910060) (lf 2214797335) (lf 2214797335)) (node (lf 93696104730988573316399126) (lf 8486511174787770613804) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622509721) (lf 9150666036628746534988) (lf 123709622509721) (lf 123709622509721)) (node (lf 16712114405) (lf 990888681219162144) (lf 16712114405) (lf 16712114405))) (node (node (lf 2617548835) (lf 126452897726518) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 9371954891426951331886) (lf 14161584323) (lf 14161584323)) (node (lf 53332690051161) (lf 9371981940512506298464) (lf 53332690051161) (lf 53332690051161)) (node (lf 3260675) (lf 8117423167627042734118) (lf 3260675) (lf 3260675)))) (node (node (node (lf 188423) (lf 3359035) (lf 122058944790596) (lf 188423)) (node (lf 33538124898317) (lf 1144031962157006934) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912724033677) (lf 1026932871938015286) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789404873) (lf 82472901722126) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5435957263) (lf 3424615) (lf 5435957263) (lf 5435957263)) (node (lf 3557187619) (lf 8855247897879028072492) (lf 3557187619) (lf 3557187619)) (node (lf 102762974726248130400632900) (lf 9150566947541339553850) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040911023) (lf 792716001010778134) (lf 16040911023) (lf 16040911023))) (node (node (lf 50031738707987) (lf 1144008872412823596) (lf 50031738707987) (lf 50031738707987)) (node (lf 1116994424494424216) (lf 810743596075876398) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 104576584825608357357895706) (lf 1035951066443415636) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130791) (lf 13153894432) (lf 16712130791) (lf 16712130791))) (node (node (lf 125906229436579) (lf 1008908577555300359) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026932878448541828) (lf 837768492375031860) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1013431976714764496) (lf 104460248924192) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3244301) (lf 972874282441343024) (lf 3244301) (lf 3244301)))) (node (node (node (lf 598057) (lf 3162439) (lf 598057) (lf 598057)) (node (lf 1062946280693907620) (lf 1035951066443415557) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 999913480043151502) (lf 1117010363385823286) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 909387) (lf 96766553096206) (lf 909387) (lf 909387))) (node (node (lf 5570207763) (lf 3482023) (lf 5570207763) (lf 5570207763)) (node (lf 29140480991253) (lf 8412553061706957799468) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151126) (lf 9372062984415078187066) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1085498367919587504) (lf 101165136543766) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10403094669) (lf 1116988374025961518) (lf 10403094669) (lf 10403094669)) (node (lf 102816283967642) (lf 8043618181331607306286) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832853197) (lf 9150566962934502342742) (lf 14832853197) (lf 14832853197)) (node (lf 136905775456473) (lf 828752495416639524) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 88859811120685952419553286) (lf 112159246417996) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436416071) (lf 963869282075836468) (lf 5436416071) (lf 5436416071)) (node (lf 107598678058756990325784612) (lf 891817186468347966) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3227927) (lf 118759067680816) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548875) (lf 3260711) (lf 13288128572) (lf 548875)) (node (lf 11342766245) (lf 119852807913479) (lf 11342766245) (lf 11342766245)) (node (lf 6107537483) (lf 8412724202890844700724) (lf 6107537483) (lf 6107537483)) (node (lf 128108608413863) (lf 6789194529629104635916) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2885787659) (lf 3424599) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959783715651750) (lf 1117019159478976517) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101206673) (lf 1144046255204073526) (lf 15101206673) (lf 15101206673)) (node (lf 7584194637) (lf 82473304375316) (lf 7584194637) (lf 7584194637))) (node (node (lf 810731505810817156) (lf 3408255) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098979476296204436) (lf 1144008871808499756) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 48934106603593) (lf 9371927886321861476428) (lf 48934106603593) (lf 48934106603593)) (node (lf 1859795) (lf 882795691481792544) (lf 1859795) (lf 1859795))) (node (node (lf 104463940632718) (lf 1144013269854748677) (lf 104463940632718) (lf 104463940632718)) (node (lf 12752191664) (lf 8265105211006091182126) (lf 12752191664) (lf 12752191664)) (node (lf 1843423) (lf 8855473103149164445786) (lf 1843423) (lf 1843423)) (node (lf 14093884496544902529118) (lf 114360215797796) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 7158066364012550996100) (lf 3473717) (lf 8117540274411494113342) (lf 7158066364012550996100)) (node (lf 11611234467) (lf 136347495596039) (lf 11611234467) (lf 11611234467)) (node (lf 51132727140421) (lf 102260219002934) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129454227497) (lf 104463000387596) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1171471) (lf 3408225) (lf 1171471) (lf 1171471)) (node (lf 16174686383) (lf 8043564137036567134252) (lf 16174686383) (lf 16174686383)) (node (lf 981902380672499858) (lf 1080966172667183162) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7584211047) (lf 9932603412) (lf 7584211047) (lf 7584211047))) (node (node (lf 3825410069) (lf 918828890909671468) (lf 3825410069) (lf 3825410069)) (node (lf 66524279136297) (lf 8486529189186280128556) (lf 66524279136297) (lf 66524279136297)) (node (lf 1008925627905540248) (lf 1008923970718318676) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16443547829) (lf 972878680487821344) (lf 16443547829) (lf 16443547829))) (node (node (lf 11208532131) (lf 131950455947318) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 8855473078959908634670) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 8855473108646722584676) (lf 53332689952801) (lf 53332689952801)) (node (lf 3482023) (lf 107763280150566) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1237127) (lf 3506491) (lf 120960238452816) (lf 1237127)) (node (lf 33538124849165) (lf 1026940570868416602) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854109071898132676) (lf 1144026463994478646) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905372803241) (lf 747675606019473422) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3288604689) (lf 3309929) (lf 3288604689) (lf 3288604689)) (node (lf 3959840787) (lf 918828887084285996) (lf 3959840787) (lf 3959840787)) (node (lf 102762974726248130400518164) (lf 8855446063959214129210) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1974385) (lf 891795194289324054) (lf 1974385) (lf 1974385))) (node (node (lf 1269907) (lf 837765192095219717) (lf 1269907) (lf 1269907)) (node (lf 34638576115755) (lf 9371756733043346669614) (lf 34638576115755) (lf 34638576115755)) (node (lf 999920078253867210) (lf 1035953265466703956) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 16577781975) (lf 13959299104) (lf 16577781975) (lf 16577781975))) (node (node (lf 8412526037914533249156) (lf 1035930177802911802) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027736542807803314182) (lf 8486340042399976734772) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 123709823844560) (lf 990888681689284656) (lf 123709823844560) (lf 123709823844560)) (node (lf 3162383) (lf 7305766433879904206896) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1384583) (lf 3342663) (lf 1384583) (lf 1384583)) (node (lf 1433647) (lf 1117015860944044039) (lf 1433647) (lf 1433647)) (node (lf 1071978770662473870) (lf 1035947767908483126) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1007659) (lf 7969849201842958352398) (lf 1007659) (lf 1007659))) (node (node (lf 10403094675) (lf 3473779) (lf 10403094675) (lf 10403094675)) (node (lf 33538661720085) (lf 918828887621337132) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441748119) (lf 1026932871938080844) (lf 119311441748119) (lf 119311441748119)) (node (lf 1085497268139327664) (lf 104463671476246) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10335977612) (lf 837768495663366196) (lf 10335977612) (lf 10335977612)) (node (lf 173726931255340) (lf 8855274920576303972398) (lf 173726931255340) (lf 173726931255340)) (node (lf 1843421) (lf 9150593984532266614870) (lf 1843421) (lf 1843421)) (node (lf 136905641107641) (lf 101166076067876) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 783718705347707014) (lf 1035940071326973957) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973286981) (lf 1035926877187506228) (lf 5973286981) (lf 5973286981)) (node (lf 134705812644005) (lf 14898978910) (lf 134705812644005) (lf 134705812644005)) (node (lf 3162395) (lf 882806686598266936) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 999920069864292412) (lf 1138821)) (node (lf 11879653541) (lf 123151745449991) (lf 11879653541) (lf 11879653541)) (node (lf 1679563) (lf 9371954894725486215220) (lf 1679563) (lf 1679563)) (node (lf 9076870068535266394278) (lf 8560081960708442816524) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403029131) (lf 3227993) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 1144040758250029158) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167571) (lf 8043699252721969889338) (lf 5839167571) (lf 5839167571)) (node (lf 7315497005) (lf 738671706776043540) (lf 7315497005) (lf 7315497005))) (node (node (lf 10256777027746147745798) (lf 3539327) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638441930791) (lf 9371909854331165917228) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287332425) (lf 9150593979034708475980) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007157) (lf 828753594659684384) (lf 2007157) (lf 2007157))) (node (node (lf 122058542596238) (lf 112159112134710) (lf 122058542596238) (lf 122058542596238)) (node (lf 1507504) (lf 8412697177994545545262) (lf 1507504) (lf 1507504)) (node (lf 14967070935) (lf 9372026973210245202010) (lf 14967070935) (lf 14967070935)) (node (lf 115457101795695841518534718) (lf 6789194543922755797030) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 303109) (lf 3424567) (lf 127556100358206) (lf 303109)) (node (lf 12550791339) (lf 139647037456468) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939109294114947140) (lf 1035930175722176566) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66528037642281) (lf 114358605185036) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11745239183) (lf 3375461) (lf 11745239183) (lf 11745239183)) (node (lf 16174686381) (lf 810742494550982700) (lf 16174686381) (lf 16174686381)) (node (lf 51132995625029) (lf 8265105217603160948794) (lf 51132995625029) (lf 51132995625029)) (node (lf 7449927727) (lf 8191237155624174780436) (lf 7449927727) (lf 7449927727))) (node (node (lf 5973155865) (lf 1008900883457245228) (lf 5973155865) (lf 5973155865)) (node (lf 94300641405253634983526424) (lf 8855473077860397006892) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1117015867454455960) (lf 1144031961552699476) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8121147479) (lf 114354578489376) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013854883) (lf 918836587491065914) (lf 12013854883) (lf 12013854883)) (node (lf 55531042086981) (lf 98961684086836) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332287299617) (lf 9372063007504822370404) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178761) (lf 8560262118987189125158) (lf 3178761) (lf 3178761)))) (node (node (node (lf 139271) (lf 3350935) (lf 120960775323736) (lf 139271)) (node (lf 97318390292645) (lf 1080983764853276679) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027415695) (lf 125351037141046) (lf 14027415695) (lf 14027415695)) (node (lf 9150634525732254580904) (lf 972855590743441422) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11879456911) (lf 3457387) (lf 11879456911) (lf 11879456911)) (node (lf 12550824099) (lf 1026915279751790636) (lf 12550824099) (lf 12550824099)) (node (lf 48934106587159) (lf 8855464078357723643962) (lf 48934106587159) (lf 48934106587159)) (node (lf 13577312605488510992432) (lf 10066591766) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14698111123) (lf 918829990421299246) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550665770) (lf 981880382318624814) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810525) (lf 1080990361923141716) (lf 1810525) (lf 1810525)) (node (lf 66528305946681) (lf 14898937888) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 30239321546787) (lf 1116994970222804997) (lf 30239321546787) (lf 30239321546787)) (node (lf 127008023060679) (lf 918833285667848244) (lf 127008023060679) (lf 127008023060679)) (node (lf 811043) (lf 990893079735795768) (lf 811043) (lf 811043)) (node (lf 3178773) (lf 7969876242132420296752) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1384581) (lf 3490125) (lf 1384581) (lf 1384581)) (node (lf 34637770711055) (lf 1144037459715145824) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192777) (lf 1026943867054456886) (lf 62128917192777) (lf 62128917192777)) (node (lf 1941731) (lf 8560172033800502018062) (lf 1941731) (lf 1941731))) (node (node (lf 12013723795) (lf 3375481) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025196665124454420) (lf 8412634126500250615852) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415255) (lf 1144026463994544204) (lf 135804250415255) (lf 135804250415255)) (node (lf 974931) (lf 118757322850326) (lf 974931) (lf 974931))) (node (node (lf 120956615032972) (lf 98961684070407) (lf 120956615032972) (lf 120956615032972)) (node (lf 69823216705583) (lf 8265060175009817395246) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701915) (lf 9150666042126304673878) (lf 69825498701915) (lf 69825498701915)) (node (lf 1121531563521802424) (lf 999889283538452516) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1035923583015338118) (lf 1117004866700378188) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047159881) (lf 8043744285419708792884) (lf 7047159881) (lf 7047159881)) (node (lf 9003074085041039229092) (lf 78074720927756) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211553) (lf 108863999754296) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1335431) (lf 3440943) (lf 15570108476) (lf 1335431)) (node (lf 15637815465) (lf 125351037140999) (lf 15637815465) (lf 15637815465)) (node (lf 1663171) (lf 9371972909123995729972) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 882782497342455820) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 3391835) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11215841098488869093392) (lf 1144046255808168048) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107619411) (lf 8855355991966666555450) (lf 6107619411) (lf 6107619411)) (node (lf 16175177901) (lf 90169885884436) (lf 16175177901) (lf 16175177901))) (node (node (lf 14429642899) (lf 136348502523909) (lf 14429642899) (lf 14429642899)) (node (lf 34638307581975) (lf 8855419034664868462636) (lf 34638307581975) (lf 34638307581975)) (node (lf 103972048137830297584074776) (lf 9150611993433217990732) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7852564565) (lf 96761050169376) (lf 7852564565) (lf 7852564565))) (node (node (lf 158336117121048) (lf 123154228576310) (lf 158336117121048) (lf 158336117121048)) (node (lf 5570650179) (lf 8412724199592309817390) (lf 5570650179) (lf 5570650179)) (node (lf 1827031) (lf 9150612004428334268512) (lf 1827031) (lf 1827031)) (node (lf 140203706269886) (lf 8560118003799113007142) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1351813) (lf 3211577) (lf 8560226106682844512324) (lf 1351813)) (node (lf 6862972516324592599178) (lf 1117010364258517078) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100344827939109294114897932) (lf 112155823800374) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789404901) (lf 81373390077966) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1187857) (lf 3506533) (lf 1187857) (lf 1187857)) (node (lf 8855234388183685070992) (lf 7896017206044386557996) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 51133264076821) (lf 8265123232001670463546) (lf 51133264076821) (lf 51133264076821)) (node (lf 1974511) (lf 122055723565076) (lf 1974511) (lf 1974511))) (node (node (lf 12416393365) (lf 1080958477495304236) (lf 12416393365) (lf 12416393365)) (node (lf 12416622745) (lf 9372026947921477763116) (lf 12416622745) (lf 12416622745)) (node (lf 52232909840411) (lf 1080983764853276756) (lf 52232909840411) (lf 52232909840411)) (node (lf 8523800631) (lf 891817184522125344) (lf 8523800631) (lf 8523800631))) (node (node (lf 88253503491431971867082756) (lf 963872583899070522) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907840311491) (lf 1080962874132054068) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025212121) (lf 9372063014101892137072) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293449) (lf 7231952435987167510576) (lf 3293449) (lf 3293449)))) (node (node (node (lf 204817) (lf 3195205) (lf 204817) (lf 204817)) (node (lf 130304007577765) (lf 1144034161046044762) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966988943) (lf 981902372551442486) (lf 14966988943) (lf 14966988943)) (node (lf 893003) (lf 8117315068041846112270) (lf 893003) (lf 893003))) (node (node (lf 14027202705) (lf 3375473) (lf 14027202705) (lf 14027202705)) (node (lf 33538930286643) (lf 837764094328520748) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106488855) (lf 9150620990736868098106) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192074449) (lf 7010555464011580047382) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14698111123) (lf 1008901982968873006) (lf 14698111123) (lf 14698111123)) (node (lf 105015911276699) (lf 1144009971319881774) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332555767885) (lf 1144050653250650196) (lf 53332555767885) (lf 53332555767885)) (node (lf 13872496543863466033208) (lf 7969786163542802956324) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 56628540203047) (lf 1144016568994218042) (lf 56628540203047) (lf 56628540203047)) (node (lf 15503909063) (lf 8412634130898297126964) (lf 15503909063) (lf 15503909063)) (node (lf 1876069) (lf 118753900298300) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 8560181059691454447664) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1646737) (lf 3375445) (lf 1646737) (lf 1646737)) (node (lf 91277957943849737030778894) (lf 1117018060839911524) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12396716473473078722576) (lf 1144037459110920246) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1958091) (lf 108861181181966) (lf 1958091) (lf 1958091))) (node (node (lf 1220629) (lf 3473785) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 9371864818334892130348) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571270) (lf 8855401037858544992332) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 679987) (lf 7969732114849716273178) (lf 679987) (lf 679987))) (node (node (lf 14966546583) (lf 1026919680013271092) (lf 14966546583) (lf 14966546583)) (node (lf 17114325179) (lf 981880382318870574) (lf 17114325179) (lf 17114325179)) (node (lf 1576329145255452758) (lf 8486511200076538052698) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 1007707) (lf 8117423166527531106340) (lf 1007707) (lf 1007707))) (node (node (lf 3825541159) (lf 1144026464464650316) (lf 3825541159) (lf 3825541159)) (node (lf 15638012103) (lf 9150548929844295155764) (lf 15638012103) (lf 15638012103)) (node (lf 1892455) (lf 81373255860236) (lf 1892455) (lf 1892455)) (node (lf 3359011) (lf 990896377800671292) (lf 3359011) (lf 3359011)))))) (node (node (node (node (node (lf 548871) (lf 3227941) (lf 1044942872669356092) (lf 548871)) (node (lf 3825606697) (lf 117656804573268) (lf 3825606697) (lf 3825606697)) (node (lf 15638077641) (lf 8855419039062914973748) (lf 15638077641) (lf 15638077641)) (node (lf 108203214782563297027211302) (lf 8191093036038052151308) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1138699) (lf 3539285) (lf 1138699) (lf 1138699)) (node (lf 131403519221903) (lf 1080990361923141637) (lf 131403519221903) (lf 131403519221903)) (node (lf 15101206729) (lf 1117019159478976566) (lf 15101206729) (lf 15101206729)) (node (lf 1071986468854513834) (lf 122055320911886) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 10182981059645284720644) (lf 3416479) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1098979476296319140) (lf 1035922479140995116) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798001593970114710) (lf 8486484170782192386124) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007219) (lf 8117540254620284813338) (lf 2007219) (lf 2007219))) (node (node (lf 14966513807) (lf 1116991672560844852) (lf 14966513807) (lf 14966513807)) (node (lf 17114325179) (lf 1116988373153251374) (lf 17114325179) (lf 17114325179)) (node (lf 15101321431) (lf 8855464095949909688410) (lf 15101321431) (lf 15101321431)) (node (lf 1933532) (lf 8117450188125295378468) (lf 1933532) (lf 1933532)))) (node (node (node (lf 1335443) (lf 3309873) (lf 8117459209618201296958) (lf 1335443)) (node (lf 3959808043) (lf 131950455947348) (lf 3959808043) (lf 3959808043)) (node (lf 1679437) (lf 9372026952319524274228) (lf 1679437) (lf 1679437)) (node (lf 62129454243881) (lf 9395732492) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13758472331) (lf 3162463) (lf 13758472331) (lf 13758472331)) (node (lf 11879702697) (lf 6862972516317008347180) (lf 11879702697) (lf 11879702697)) (node (lf 14430134419) (lf 1008908577555513402) (lf 14430134419) (lf 14430134419)) (node (lf 1941677) (lf 972858889278554132) (lf 1941677) (lf 1941677))) (node (node (lf 3825410071) (lf 837764097616855084) (lf 3825410071) (lf 3825410071)) (node (lf 1515577) (lf 8855446056262632734764) (lf 1515577) (lf 1515577)) (node (lf 136903762043081) (lf 9372026965513663807564) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712114357) (lf 1044931877552914464) (lf 16712114357) (lf 16712114357))) (node (node (lf 2885984291) (lf 131948911968261) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 8855464071760653877294) (lf 13624729795) (lf 13624729795)) (node (lf 53332690051105) (lf 9150666047623862812768) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326211) (lf 8560145025396877279270) (lf 3326211) (lf 3326211)))) (node (node (node (lf 319495) (lf 3391803) (lf 127556503011396) (lf 319495)) (node (lf 33538393350181) (lf 1008926172224684122) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510062301325) (lf 1035940071326974006) (lf 121510062301325) (lf 121510062301325)) (node (lf 136905372803301) (lf 8117261024846317568014) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 2214731789) (lf 3457383) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 9150395803058917769260) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632852) (lf 9371927876426256826426) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2089199) (lf 828744798566613014) (lf 2089199) (lf 2089199))) (node (node (lf 50031738707979) (lf 810743599364210734) (lf 50031738707979) (lf 50031738707979)) (node (lf 1531963) (lf 8043591159733843034158) (lf 1531963) (lf 1531963)) (node (lf 104576584816600607743361050) (lf 1080987063388209236) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16712130775) (lf 990900775847247904) (lf 16712130775) (lf 16712130775))) (node (node (lf 125906229502117) (lf 1008908580172857402) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026932878649892996) (lf 8043618184630142189620) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123709958095064) (lf 108858295500832) (lf 123709958095064) (lf 123709958095064)) (node (lf 3260685) (lf 999895880608219184) (lf 3260685) (lf 3260685)))) (node (node (node (lf 79791760605869320014184452) (lf 3211591) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1062946280693907596) (lf 1080987063388209157) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1071971074081079438) (lf 1144031961552699446) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 909355) (lf 101164599672846) (lf 909355) (lf 909355))) (node (node (lf 1812127763) (lf 3359091) (lf 1812127763) (lf 1812127763)) (node (lf 33538930286629) (lf 8855274919476792344620) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511405016791359471638) (lf 963882476215369804) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8892402629997261095088) (lf 990874387568099350) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14832328853) (lf 1116988373152940039) (lf 14832328853) (lf 14832328853)) (node (lf 855786745484361882) (lf 8264979110216524578862) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810651) (lf 9371927891819419615318) (lf 1810651) (lf 1810651)) (node (lf 136905775325369) (lf 7231952429390097743908) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 96218610196643) (lf 1026932871938015237) (lf 96218610196643) (lf 96218610196643)) (node (lf 5973286983) (lf 981883680853753908) (lf 5973286983) (lf 5973286983)) (node (lf 107598678076771388835266596) (lf 972881979761164350) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277079) (lf 120958090969136) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 286739) (lf 3309863) (lf 13959299132) (lf 286739)) (node (lf 11879653543) (lf 119855827861588) (lf 11879653543) (lf 11879653543)) (node (lf 5167996939) (lf 8486511179185817124916) (lf 5167996939) (lf 5167996939)) (node (lf 131407143297191) (lf 7969786150348663422988) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812062219) (lf 3490135) (lf 1812062219) (lf 1812062219)) (node (lf 8781442908838841073806) (lf 1117019160351539302) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16174948497) (lf 1144050653250650166) (lf 16174948497) (lf 16174948497)) (node (lf 7584194605) (lf 738671705165398036) (lf 7584194605) (lf 7584194605))) (node (node (lf 1237015) (lf 3441023) (lf 1237015) (lf 1237015)) (node (lf 34638441930803) (lf 8043744281021662281772) (lf 34638441930803) (lf 34638441930803)) (node (lf 66526426882133) (lf 8412724216084984234060) (lf 66526426882133) (lf 66526426882133)) (node (lf 1859763) (lf 891802890870751264) (lf 1859763) (lf 1859763))) (node (node (lf 122056126677134) (lf 1144013270325116980) (lf 122056126677134) (lf 122056126677134)) (node (lf 1556664) (lf 9150548926545760272430) (lf 1556664) (lf 1556664)) (node (lf 17114603743) (lf 9150621008329054142554) (lf 17114603743) (lf 17114603743)) (node (lf 14093884496544902529086) (lf 118758262374436) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1089541) (lf 3522869) (lf 8560262132181328658494) (lf 1089541)) (node (lf 12550774955) (lf 136348502523988) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 981886979388424246) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500738633) (lf 7674728317161321299980) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1215980696489771014) (lf 3440993) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 11879686313) (lf 8264925065921484406828) (lf 11879686313) (lf 11879686313)) (node (lf 51133264076883) (lf 1116994970223018042) (lf 51133264076883) (lf 51133264076883)) (node (lf 8523751535) (lf 7231979442191768993812) (lf 8523751535) (lf 8523751535))) (node (node (lf 5972893717) (lf 918828887084204039) (lf 5972893717) (lf 5972893717)) (node (lf 66524279136281) (lf 8855464070661142249516) (lf 66524279136281) (lf 66524279136281)) (node (lf 1117015867454570648) (lf 1026938369496236116) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2023543) (lf 12348489760) (lf 2023543) (lf 2023543))) (node (node (lf 11476967587) (lf 136348368306230) (lf 11476967587) (lf 11476967587)) (node (lf 46734412128323) (lf 9150666020136072118318) (lf 46734412128323) (lf 46734412128323)) (node (lf 53332555800657) (lf 9371981942711529554020) (lf 53332555800657) (lf 53332555800657)) (node (lf 3514795) (lf 7969885243834116915238) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1368199) (lf 3522875) (lf 122059750096976) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 1035947767908483077) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132620) (lf 117653516222518) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9150666052579048063176) (lf 792711602964267022) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5436088337) (lf 3359083) (lf 5436088337) (lf 5436088337)) (node (lf 12550840499) (lf 94563637575724) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 9150593969139103825978) (lf 1761367) (lf 1761367)) (node (lf 62129856913489) (lf 972859988789952534) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1269899) (lf 837765197128482862) (lf 1269899) (lf 1269899)) (node (lf 34638576115739) (lf 837765192095285294) (lf 34638576115739) (lf 34638576115739)) (node (lf 999920078253801626) (lf 1080989262411497556) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 2039929) (lf 990910671452045344) (lf 2039929) (lf 2039929))) (node (node (lf 8412526040113556504708) (lf 1035930177937129530) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504451858438) (lf 8855274923874838855732) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 827491) (lf 11811971120) (lf 827491) (lf 827491)) (node (lf 3211535) (lf 8117423173124600873008) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1646727) (lf 3375437) (lf 1646727) (lf 1646727)) (node (lf 34637904994343) (lf 1117015861950873696) (lf 34637904994343) (lf 34637904994343)) (node (lf 1712209) (lf 1080983764853276726) (lf 1712209) (lf 1712209)) (node (lf 614443) (lf 8117423154432903200782) (lf 614443) (lf 614443))) (node (node (lf 12013707411) (lf 3506547) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 7896125292435443646508) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881991) (lf 1035940071327039564) (lf 122610110881991) (lf 122610110881991)) (node (lf 974965) (lf 108861718052886) (lf 974965) (lf 974965))) (node (node (lf 120956615032972) (lf 918833288956182580) (lf 120956615032972) (lf 120956615032972)) (node (lf 1564735) (lf 9150422825756193669166) (lf 1564735) (lf 1564735)) (node (lf 1810637) (lf 9371954913417183887446) (lf 1810637) (lf 1810637)) (node (lf 136904835801273) (lf 882795691481989156) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8486285992611741450374) (lf 1080976069681348684) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028805) (lf 1080962874132299828) (lf 7047028805) (lf 7047028805)) (node (lf 128108474179749) (lf 639588115048153100) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244315) (lf 972878680487854136) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1335429) (lf 3522861) (lf 14764703804) (lf 1335429)) (node (lf 12416524453) (lf 123154362794068) (lf 12416524453) (lf 12416524453)) (node (lf 13758980291) (lf 8486529193584326639668) (lf 13758980291) (lf 13758980291)) (node (lf 8781695141208057757862) (lf 96766418878476) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11476770955) (lf 3277145) (lf 11476770955) (lf 11476770955)) (node (lf 1450033) (lf 1117024657037197317) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 8265060181606887161914) (lf 6107603027) (lf 6107603027)) (node (lf 16175177957) (lf 7231862348601457147924) (lf 16175177957) (lf 16175177957))) (node (node (lf 84023517546404981246148614) (lf 9060139013) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930775) (lf 8265123224305089069100) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769429) (lf 9371954907919625748556) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121131109) (lf 972868784883023904) (lf 8121131109) (lf 8121131109))) (node (node (lf 999903581216882830) (lf 8926167094) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 1597507) (lf 8855419035764380090414) (lf 1597507) (lf 1597507)) (node (lf 17114587355) (lf 9372063002007264231514) (lf 17114587355) (lf 17114587355)) (node (lf 140204243271902) (lf 8117360117232259432486) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 565253) (lf 3473719) (lf 7674737355146901635140) (lf 565253)) (node (lf 11745452171) (lf 981902375571374166) (lf 11745452171) (lf 11745452171)) (node (lf 100344237589254090412032012) (lf 1080966172666970166) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807751456828358694338600) (lf 8117540246923703418892) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1187983) (lf 3391845) (lf 1187983) (lf 1187983)) (node (lf 132503030833297) (lf 6862999537914772619308) (lf 132503030833297) (lf 132503030833297)) (node (lf 51132995624981) (lf 8486466146488078221370) (lf 51132995624981) (lf 51132995624981)) (node (lf 8523735087) (lf 107762072190996) (lf 8523735087) (lf 8523735087))) (node (node (lf 10268893333) (lf 1026915281966759980) (lf 10268893333) (lf 10268893333)) (node (lf 11511308765289750265880) (lf 9150620983040286703660) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1794139) (lf 1008926169741606996) (lf 1794139) (lf 1794139)) (node (lf 8121147447) (lf 120952453562400) (lf 8121147447) (lf 8121147447))) (node (node (lf 1351717) (lf 918836587625283642) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 981883680853508148) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12986944728738600517712) (lf 9150666050922397696102) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211529) (lf 118758396592166) (lf 3211529) (lf 3211529)))) (node (node (node (lf 204807) (lf 3547567) (lf 122060286967896) (lf 204807)) (node (lf 97318390292621) (lf 1080983766396960858) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966988999) (lf 131948912214070) (lf 14966988999) (lf 14966988999)) (node (lf 9150666052579047833768) (lf 1044913185855111182) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14026940559) (lf 3506539) (lf 14026940559) (lf 14026940559)) (node (lf 12550824083) (lf 1080958476085542956) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 9150611983537613340730) (lf 52232775721031) (lf 52232775721031)) (node (lf 111225344864161882050265136) (lf 7969732112650693017622) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12550627467) (lf 95666437783598) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 1008901980485500974) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555817045) (lf 1144040757645852756) (lf 53332555817045) (lf 53332555817045)) (node (lf 66527500640313) (lf 7010510435711887654948) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 30239724216359) (lf 1116994971095728186) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430036163) (lf 7896125296833490157620) (lf 14430036163) (lf 14430036163)) (node (lf 1876195) (lf 12348842040) (lf 1876195) (lf 1876195)) (node (lf 3195157) (lf 8560172052492199690288) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1646725) (lf 3244369) (lf 1646725) (lf 1646725)) (node (lf 91277957943850287122169894) (lf 1035953265466703877) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192721) (lf 1035951066443415606) (lf 62128917192721) (lf 62128917192721)) (node (lf 1941707) (lf 107761669537806) (lf 1941707) (lf 1941707))) (node (node (lf 14161207443) (lf 3408249) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 8486421102795223040044) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211661586583) (lf 8043744298613848326220) (lf 118211661586583) (lf 118211661586583)) (node (lf 974899) (lf 127553416003606) (lf 974899) (lf 974899))) (node (node (lf 14765162636) (lf 981883683739484212) (lf 14765162636) (lf 14765162636)) (node (lf 69823216672815) (lf 8412634127599762243630) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701911) (lf 9372026971011221946454) (lf 69825498701911) (lf 69825498701911)) (node (lf 1121531562716496056) (lf 1044925280483246116) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1384489) (lf 1117004865827602439) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 8265105214304626065460) (lf 13490512069) (lf 13490512069)) (node (lf 8707908163813707907236) (lf 6493920523659648335884) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244321) (lf 114361557975096) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1597575) (lf 3457327) (lf 7674728344649111994430) (lf 1597575)) (node (lf 15637881001) (lf 125353386082388) (lf 15637881001) (lf 15637881001)) (node (lf 1794251) (lf 8855473082258443518004) (lf 1794251) (lf 1794251)) (node (lf 62129454243941) (lf 972854491232043020) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1155085) (lf 3440987) (lf 1155085) (lf 1155085)) (node (lf 11216124826914795094032) (lf 1144050653720461432) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107586627) (lf 9150503897146556252218) (lf 6107586627) (lf 6107586627)) (node (lf 1941733) (lf 96766955749396) (lf 1941733) (lf 1941733))) (node (node (lf 963853893275631750) (lf 783720902088310828) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 65425170161703) (lf 9150566939844758159404) (lf 65425170161703) (lf 65425170161703)) (node (lf 103972048137830297449857048) (lf 9371972922318135263308) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 7852564533) (lf 882802288551657504) (lf 7852564533) (lf 7852564533))) (node (node (lf 158336117121040) (lf 123151745204231) (lf 158336117121040) (lf 158336117121040)) (node (lf 97322144410151951708749891) (lf 8486511175887282241582) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 17114587351) (lf 9371972933313251541088) (lf 17114587351) (lf 17114587351)) (node (lf 1148553160883421374) (lf 855775192826740774) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1613957) (lf 3227961) (lf 114362363281476) (lf 1613957)) (node (lf 1417261) (lf 1117010363385823239) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 963882476215304246) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835916005) (lf 675618011578810382) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1140973581) (lf 3539301) (lf 1140973581) (lf 1140973581)) (node (lf 1466419) (lf 8043591158634331406380) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 8412697184591615311930) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194287) (lf 8117261029244364079126) (lf 16175194287) (lf 16175194287))) (node (node (lf 14563877013) (lf 1116987273641295877) (lf 14563877013) (lf 14563877013)) (node (lf 16711622837) (lf 9372062976718496792620) (lf 16711622837) (lf 16711622837)) (node (lf 50033349713947) (lf 1117012562409111636) (lf 50033349713947) (lf 50033349713947)) (node (lf 7986798647) (lf 990896377800671264) (lf 7986798647) (lf 7986798647))) (node (node (lf 88255274378863047984037892) (lf 981886982408585274) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 918844288368394372) (lf 1116991671687888948) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123710025179345) (lf 855760901658624012) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326217) (lf 8560118009296671146032) (lf 3326217) (lf 3326217)))) (node (node (node (lf 335889) (lf 3227973) (lf 335889) (lf 335889)) (node (lf 130304007577741) (lf 1144034161180262490) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730767) (lf 1008923970718318646) (lf 16040730767) (lf 16040730767)) (node (lf 892971) (lf 91268994875406) (lf 892971) (lf 892971))) (node (node (lf 1543675923) (lf 3408241) (lf 1543675923) (lf 1543675923)) (node (lf 31339638579237) (lf 7896044227642150830124) (lf 31339638579237) (lf 31339638579237)) (node (lf 47834326425623) (lf 9371981919621785370682) (lf 47834326425623) (lf 47834326425623)) (node (lf 132507057856721) (lf 7969786155846221561878) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12550627467) (lf 1026916381478387758) (lf 12550627467) (lf 12550627467)) (node (lf 104466155454634) (lf 7527109347266800336942) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101305051) (lf 8265123247394833252438) (lf 15101305051) (lf 15101305051)) (node (lf 113643491687329514818043960) (lf 8191147092427720228900) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 88858040197222780681601030) (lf 112155823800325) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466154191170060422) (lf 8855355988668131672116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731139018789) (lf 811068) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326229) (lf 108863462883376) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1384601) (lf 3391829) (lf 1384601) (lf 1384601)) (node (lf 97318524510351) (lf 1117018059967332359) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432137) (lf 1080989262411497526) (lf 14027432137) (lf 14027432137)) (node (lf 1958059) (lf 114358739402766) (lf 1958059) (lf 1958059))) (node (node (lf 46732801122323) (lf 3506553) (lf 46732801122323) (lf 46732801122323)) (node (lf 134702591025317) (lf 963864884029325356) (lf 134702591025317) (lf 134702591025317)) (node (lf 8191327264458147414166) (lf 9150548943038434689100) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 111830139851395718072385586) (lf 91269800181786) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12819062927) (lf 1026919677798285319) (lf 12819062927) (lf 12819062927)) (node (lf 1564847) (lf 1008901980485746734) (lf 1564847) (lf 1564847)) (node (lf 123710025195735) (lf 8855446081551400173658) (lf 123710025195735) (lf 123710025195735)) (node (lf 1007675) (lf 8191210142822503530532) (lf 1007675) (lf 1007675))) (node (node (lf 7046766631) (lf 1144026463994478599) (lf 7046766631) (lf 7046766631)) (node (lf 14027399365) (lf 9371909858729212428340) (lf 14027399365) (lf 14027399365)) (node (lf 65427989127207) (lf 792710503452639244) (lf 65427989127207) (lf 65427989127207)) (node (lf 3391779) (lf 999903577189630012) (lf 3391779) (lf 3391779)))))))
set_option maxRecDepth 524288 in
private def p32551 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f36830889c9dbb1a9c1324909a202243a439c8e510e523162b482798d4a1e1a0afc37b118a30840af82210d0a08bc11a823904762b1c13c881985ae056c1b0427996960a6434785d90d5e07a40e9898b130e00b41ec8edd0c26187436a88dd0f6620644848279015a11b42b8859d0f1a1cec5fe4edd96961dec0e9898b0e5e1d345fe8bbf03da0ddc03f820f1f9a436c08f84e11db9057e36681e91316261c1af836322121c2c38881b505ae083c0af85d9083a0f641d586870c26100c2f48658a2130d7c1b182d7036a1c2c2ec81e913164424309821321d607b2884c98b130e0f640afc15f0059441e83388dca20b242c46e50bf8d5242fa87dc4970ab61502874c6af20d71dec3c748c5a1f617f44c588c520d643a486fc23521bd43f62eb87290d3e17d287dc98b0bfa2314874906b03de06cc86f50e9870a07ca462c7390bfa1744357877b03d2074c4c5820f21d243ac5a581f503661e3c48789110f561eb4462881f0c0a43dc30f8ac718361a8c13250eb817608d41c28290a1d3083c0f4836f0f622d2c05d8235052143062eb86a3217d20865a587b186ee2efa33dc7b1104107a60f4898b0d861b2c0fa41e9a1d206d487581e716962efc87e81e918421cfc10682130cf6306c2e786ab03a643ec860860522072074880c8fb118943f61b7837121f9430687586ab0cfe19cc0e990f721822b1a87bc223053209da875d0f721d543fe487878ca1fb43e45e850fb8c3a187c33d8c1aa1f319fc1af506fa0de19c287bc26d13161b0c0f950f58e7a2efa86dc79521b609da879c6711142239446a50f1815209a2877c2c706a943b611382c706b543ae3658b4aa1cb1254271467b8cf619cc87250e98d7a30923c6c77b0f19439e23786d2a1cb1ca42fa50e38a8210e4870c89b121621ba86fc15106cd4376472881ea1b7207c4728910a1b307b436281f0a1af03ac08650d5866e019c869c8410c17236c3dd4285809e182c14281ee861b00f410681ad03990c16182870706194346027820f050207b2867c12b01c2040c0ce90cd8fae432e48287f481e3031c0cc40ef81e203bc38950c9859e0d7a278c4e909e21c4a2a5c0fb0a9612b2863c03b027a021285ac60d07fa42d2862c1ad039607243968308a18706b40e550c1841e083413250bf845e1a1a85ec6c32177105434350b98072098422480aaa16b013c85a50b7809e08440424e9182ca3a4285ac1f100560f7a859c05107fa0212402c905100942c6106804f035a07c2432c90310c942be3a190aaa15b163c2e350ab8d920e043cc50a98d3e1ca43c150a78ada424a852c34106860212851c4070109427e47588fb1091425e1bd8ffca10b01e429641618d9611b20aec15d02c200b2422c90b1089420e3bd82c70e7a0d6c846878ea0eb425c2db5065921622aa830c7a91219405611c823b0ca319442a94ffb87ae00b270dcff91c3610bc7fd4ffd845e0d8a6dcc6a704cd36de2e7871f0d2642126d6c37b0f0635ce33c835e9aab15948404c85859e0c2a0c4cdb903121c54391872b1b6e307c6aa87310a2e35cc3d988f50eba0cac64241898312363635387829517027c0db8268831306246c68a898ace42020c4cdb90ef615d40c490611aaa227424b87a9121a2a241b7909f0f212a26830889f0f5623ac44e87a9121a35543bd8a8b19b62a243c1869f1b5a32142e7871d058e1cf437f4a898ef61c54391872b0e5236dc60f8dad0e620b0c84143578bae17ca0c4c18906ae336a423c36106c61c1c3c4c6790f110d5e0a88db90aea424c6db837b20ea0d820c4cdb9166a4194852890d0f52211c2ba877b151208947fe836f0312424c1b48db7183e1cc4395837f0f122eb435290771a4106261b7901506aa0d5c0c58189058e0b340a38f371cd23b9c0608125022602bc831c7e511e61f427fecdb9166a429448687a9113a428c6dc90650aea1dec7fe8369183e1cac3c486a51a42103483150a58aea1dec8498db70e621e441b78a8b2146336a545c77b15164282851c3731909419685190651b19428e2aa81531aaa157484d8d20a14305441b0509f8e7a321284ec0bb032535ce6dc889b20c235cc6c6908182a642748408788a13b19dc2cc854ea1371a9420c907d8f121c142a84d739212226c6dc877b0aea35cc69086a50f121c8c6db90651aaa1cc424b878d0cca15026b9c5751212226c3bd8559081a15042a286f5093a35cc3c8836f20fa336c2ce8349202941863bd85671b1a15d48305095867e0c22830d061212942662008770a12f419c45550958aaa159c2b78d8d1a4210342a050938e461e12848c4a30b22107c2a6508f8946164420f8552a11b2434845c907108d42262c885670a99421e1618354a10b06ec2f350838b9e1bfa840c70520ff107c2a8507d8ef61e3454586650d6e15145d68143046a0d9a83dc51720f30cac3ae50778ef61e4448687a9113a103434a90730df2150283acdb90e621dec1678a8b190a307c484832b0e361ecc47a8d550a2e1d72839c77b0d6e088c3c790718ce22434837c90711a141b61c1879ca0d70b540f8506987420fdc39283c2a0cf242c48450658aae3552831c54120c3125c6aa4a8b990a1cf416a8a8b0f221e341b783770d562eb411a80bb052a0a4410781f0a0bf15443888364a0bb1574262505b8aa2194625484ab0059193e32780830ca1) (ReplayFast.packedGroup 6 0x1294253802ca3473ce480785b5202546860bb8171012a02aa8cfc6b30c09123e34981bb049d0ade15b848e9ce339c41388fa88ef31d1c28087050ee91dde3bb87010ef146761fd84010755466e35e841508d114a629484fea33301b400e81cca32f1af424186e8891f1af42475195a0ce22d28c9c5d10d6a1cfc0ee8604a3230ad413550d5825a43528c7c70509da1dd2881d10304ed46362e788b51052178c177861d064e1dca8c5c82d102b239440a51899ef23ab41758ff0a30f1af4245846aa10f089c843518583763de28c1c6bd09161ba28c0c6430d721b928bfc49d0af2150a8bec5790f1945ee3bf822706e20d528bcc03b007a45ba8bbc03b007a32128bac2ef117722ec472882ca2e722e447d8812a2e320a4177516f867e0c1284fd09f0dfd455e0339157014945b61da8f8aa2d71aec3cc51698d7a122c37151678d721852870d0e10869459635f82ad0dc917ce2eb87250c8e17ca8b1c8e5117545862c685ca8f9b010c48187cd015d457e35986028f7323cc3dc80668ff721ec0cd88550ff544168828066a27b019c89e81bca2bb04e4042515b91221f8648187e091d3241c47486fe8f771eec0335159833645368a687e48faf24143eb451f87da147a8abd14b0f6d068e3fb81a2a197037c08a47c3a1961f0a41ac8fb1069455638f88eb91f623ac37f489591e622528a9c7f322a3240c3e6514f833622548a6c8f30fed452e48287c2a29315d46b04a4d875a1312247c48f0dd1292e5268a4b010944f640287b6a25b422c41947bb8f76041446d87daa20b44143dc5115912a44164798876900f23cc40350f581ae0212844c14101090aee15d82b9010941b6363841f0f3e1c242a6506582a23ff2427c84f10ae2292830c7490d821e6244dc77f06e61eaa3d8d0651135056e3d88bd102b630a433c867306fa2ff68968798911b23ec44647b18d4a2f843d88c0920c22ff483685811826159c5f885050aba142c82a506da0da1ec42b38c08a0db19dc3d89115181141863d88c090cee128c84447b18d4e2b1c11286a517c21a64612877f0d1210348368571227a2ff42cd85871852304c357855921ea41843d848cf8ce21b4c88288cea27b1a243bf8699184a1a7c60d85cf0d4e2b1c11286a517c210348a48c290b4241b63528be1081a1a9c56382250d3e306c2e78699184a1dfc344867320da187c610913d17fa452461487490f2d44f634c8c250d3e306c836861f1842187433a86730e9a44f2836c6a517c210343538ac7044a1a7c60d85cf0d3230943bf86890cee19cc8368bfd221230a43578671119e242c46e86d30daa11bc14c88b1169541b63528be1081a1a9c56382250d3e306c2e78699184a1dfc344914920da30a28a4c6af0af21cec888514781ba02128a2c857109d450e151828ca0db19cc8364837906e231e47288c6a283163c83650ef8efe0dcc87750f5a1ea1e3289fc5cf116a21bc2f3824d087944f61ee86128f1f1dec3c786f706a944ee24e85730a8144e612586d8815b168405651378f061c1c1af470d8e721acc3c646818d021c342a8510f883e1a1a0adc15102b6372c5a5510b8d321e0a82dc48308cd234620a844c913b100c04247b1913a234488747af88de1874371415b815a056c2cc8c088f53416c1b2905f05aa0b5c885415b815a056c24e859d17f9056e0ad87b10d6e1dec5df873d0f2a24343d4889d0f5e150c2a0840d17c20dec0a1856f108d35ce3c287870e0e35ca3f6c9030fd91ebe3d78c130b1a02b289ac7f90c17182c03347af8aaa262c4c387af1812058c82d905f0f5e302420c8be10aba2fc282dc685047208ec82d483f91e620fa421c8a9108544ce24e84e4a263183432a512f8d361b8a896c70b06bd44ae357878ca2531afc37448d591aa19c2893c6bb0f2d44962af91158f0a1c142a651098e961e5a869c71105aa0b5c88485529b9708d41bc8362916302ec234481f8d5202a4133481b9216226a3c9c77b0f251ebe2ab8bf08f5b1aec3ce47ab8e7a1e42341c7af1161194603390d3067114be357873d0f1902b61bd80ad0d0a0e1e0a88362815b44840a880ac84fb142c27240ad846a2d2c13e8c090efa056c1c38c290d6e2efc39e83770f2a243c48887ab0f5a20d440f837b046a2d2c1c38c29177e0ddc39e86b704420d8415f81910326043c056832304f614ae193829707190e1e33f83870f39141629580810a5d09f64c5898702c6154c388901506c9056e4c589870ae24484342823904761414614815b182615d43288c0882b7448411a8b4b0a0a30a435b877b045e2b1c11d82390d0a1a0c33f82210ae2262c4c3837b0ca230242bc8bfd02a2064c0c880ad023a2efc0168377222a0f5c13e84631036122c24087a9184a2f84468815b0d1e10346e586708ca3058c3284505a24219fc1be85710f3913fe282870909fd448e35b877b0e7a0ddc3c7512182a2447e1bd8362a23b1af4343511b8842107401651198ef61ce4359878e8c0f1744303511583a6077488a8c20a22f1764361911587ba1d3430d5113842608342fa5111a0e21e32887c5410df219c23d9c7b3119e19c2886c67104ee2344483881a91470ab41c841e98f5e228a0afc9071139056e0f4815f061a06b44c3820d03924304117898b0842107401682d702b60d92885c4252213108c016441b8836105c01650db8f1a)) (q (ReplayFast.packedGroup 6 0x179a92dc1c7061549667e68544a4af1b1c3ce52558902105490cc6c3243148263929208a4a719a42a052518e861e6a927c7450c352eb635b8baca49b1d14922523586f248d2925c7472489492639e87371b79491e28784e4a45f0b1c91752458e4e0cfc3ba5243838e17d2920c909232548fe0ee9193106f20dc190523d8ba21cfc475523b859e0d8291cc61d0c2948de11187b2a46b08d4864523381521aa411582a304cd44d689a8198a4631b1c3cc427d892a09f2917c2c1179d42563939094a45b127424b8d30a45708440f94bfd8ce619e45fe52298e021c1c87c8798a44f01e42485225838e1a8c2fd522380f214d2909c419242548863538780a43f08bc1af5105910222e447584c705c21d7223dc3f30416441423d521d8286372a90dc22f219148263a29208a4330f742315217874a0efa3cbc7490d821e5a90ac37921bd484e35480a9089d484639088eaa41f419c2a086650f1948361e484e2a41718743b852098c7e4812903c1e90a85481630986190ce61b14889920503d91ea60ac87a8a40b06b42fa52038d22142c38e84950aba48061da91ff898a10d48fec8731105470e38b849d0a1e44fa2b4c569238547ee433885d077147e610981ec9d7b12fc75e51f782be15028fac56d0b8547ce1db91f190aa019a8f7c69f23db1ca43c051eb8e2e17828f4c8b311e9479e7a88f4b09ba3b528f2c327060d478e0f488d2a38f1a7c8e3513f876a44fa8f0c72322ae10243ba51dfa3b21dc28eec48d0b95476e391919ea3b3087c32951d78e2e18843ad51d5845e0d928e9c291052608cc0f848278376242a14fc7b7104e0a7a8e8c62121ef1a4487b513f8ab644fc46051cf890215a42e451cd921a057c46051cb8a0a415a8e4c3b5208541761da850b092a1c7482e51c78e520d5a8e2c56d0f09470e3528780a38319dc3c051bf8e861e5a8dec2ab054e02128ddc559081a236a8c8c559232146e61c086c90f3946de2f091b5898a46ce44288bca363159c3c051af8e9642aa8d6c41f0abe15328d5c5170aae16da8d4c56f04f1467e352856f0f0146462068540a31f1b1c8c6c58b0f2d45fe3a5859b2195457e10a81d0a2af1c8c3b942b3843a194a157c2b3055e021289fc4c51102227a89dc7190a2e1d6287dc4a30a9943de1da85e0a1e3089c1ad50ed8e86432a232c67d08c9438e1d083dea1971b1c3cb50c5a0de230a843c1e90a81420e287875891831034460490b8e3e4632483c03122ad2416349913e92071df487148fb807a431247cc373210523ce2e8919e91e31c248c748ef8efe421a476c0452195239e2e8915e91cb1a748c848e38ef645fa46dc77d2275236635890f691af1aa487848cb86e243b23d5c77b0f5523063be90fa8a9713a42a545e18b9e1782081c0330205180e2e88602837f00d40df41c1806a07020dec03503790ee601b83b8876f00dc1db43bb806e0eea050c0310141028e01880a2814b00c40524117808a045a08ac0450229046602281188227011408940b1808602c2057c043015d02ce02180b283c3011c0f041e3808e078a0efc04703bd041e019810683cb011c0f24105806604121e6c04907990f2e02483ca87a301241e843cf80920f3a3c8c77b0f2118162e886048357241c0d5487f920e21fa45bc907116d216648588588f7b242c3de48b392162302444c90b111120c648588308f4b236c3d2486191b62182406c8db1019202646d88088f8f236c3e3482591b620923e9c8db0fa521e646d887890d7236c43547a391e61e8a434c8f31195217e479885e901723cc40547e591e61f923ecc8f30fb1215e47988689077215c41d482f90ae20ba40bc857102d1ff645987fc911f22cc44748859166221243ac8b310e9235647288d4919b2394471439f91f60e7a45cc8fb11f120ae47d882a910323ec440486391f622e242ac85510c5226642a889890f7215443d486d90aa21b2454c8a91199214e4548852904f22a4413480f9152203a42ec90510b91e8648187a0914f240c45346ff91e21bfa469c8ef0dfd216e47686fe90b3239c37f467191b219c2400c8d70ce11ffe4698670873f21641cf47fd90b60e7a0d5c7ff03551efe40081aa8f7b1ff40d540678f7e019a3dbc7bd00cd1ed63db80668f4f1ed403340138f4e004a3d2c7a500251e8e3d18012a34f0ed4348871d0876027c13481b70bcd0d563bf835486b71dfc1ad43598efe0d623cac77b0f2915163be85448a931df42a445418efa15022a1c77d0a85151e3be85468bc7173c2f145e58b9e17922f3c5cf0bcd0ade34e82b6a33b176c8ce51678bb2459a8cdc4832335465e34d9196a0db165c8364285841e0a1286cc04f21b1444e2eb9112a1af00ec86b4edd845e3b72875c6cb21d5430e10690c2a16b084c85a50b981b642e20f6c04f03d907be02781ee83e3013c0f841f5809e07d21efc05107bd07ce02781f2839700f40e5509b8ac6426a1d5c5db0755186e2ec861a823f013408f40ab807202aa086c03b021917d62eb85f48bf3175c2fc46198bb2186230bc5d90c2d18562ec86148c27176430941c9807a07220e8c03d03a1073601e81cc839f00f40e743c1807e0f021dfc03f077d0f1601f83c4878700fc1e143c7807e0f1a2fbc5d70bed17ee2eb85faa33300f48cc45f38d2e17ca834c03f20d1469612582471c111e863d08012894f) (ReplayFast.packedGroup 6 0x144c733930305b6433c72c41378c223a0c0248e7d008e397c85a8e8905fe047c09b81391c7a399c3bb8757145a28fc25f84bd0a1639dc7428a6d07420efc2c684410b950bfe02a80491cfa00a401380eb07be38f430785f10e5a0f0c73b84bf145a28743ab85df1cce0bfc72d45f180aa011c72f93031cce1d5c5168989097e0bac73b8e5b0be20f0a307c0491cfa011c72f860f0e021c9c8348725270639dc72d84bf0bbe2872308c0491cfa011c72f90b51d12015409d83fb023e14c4075872720d21db43928e3d1cee399c1868e5b05d6177c4bf4055808e397c0248e7d1b82015409d84f307f6047c01493070c220f7a02ace59008e397c0248e7d1b82015427b84fb0e2606d431b81f103ea083c108839386fe0e4a31bc04907ba39f202cc1a10fea1f5c08140559d06011c72f80491cfa28ec2fe860d0c224e247448dc1260e4e1c0238e5f009239f402a805700b601649c68e670eae28b408f8081026e38f40d084bf0fee39dc43483a10c6e17741e1538d82724c0c08f82d301ee1c4a51dce83008e397c0248e7d21c639dc9c690b1216a396c2fc8e890bbe287451d850f14fd4e3685a938d02721dda9c6c11f216a009c3bb821103e14e2e0758137023d4e2630686110ee14e1e0248e7d0b6a16ac73f84571d0d435e09b90d6a70b06b40e45383839a0c3410c8614a7031c2c3838357074248129bfc2d504720d7a8fcc61b23f2184a9bec5fb04320d5a98fc6a1077a17ea80ac6a904d13dd638b931e9c4703741c847ad9c463dd41248fc6884b0134025819686cf058c21281630f5a0d9a212c71108491eb6342901486fb0df43d6537b876a4d029bcc2b50dc94dde39e906aa6eb10542419218a6e710642a65371842e07429b7c6b90c861b8a9b6c7d30fe14dae34c92688ddb23d43ae46eb8dda19cc37553698e46442a9b3c2c10e822162869d3530da510962a9842521a54d961ee874d09f945f639d917c83471ee40d153638c521d6285ec5d921793af68228ebd20ad4d8648788b90eb14d7e8a2891520d54d7698e85e2a6b74c743ac5359a0d6199c1aa5357905622e447582f109661d729aac75b26a722e447043538cd60d4c4745351886a11bc371534f8a4a172a9a6c75709894d2e3d98810a693235442d5347a52641aa90bd217077e0e8427e5345a2c622829a1d33f08754d062f08435267f21d445e5099878e100c84c533d85c2216299dc21903a14ce620183c6a66f0b0442c5335821e0c8a999c3ad08694cc6357868d265f11c4369532d844a0d52995c2970da94ca635787310c52441c8355327875a11428f2c911121e458c45c85e30eb606dc8f253258e160c1a98bd317122122de45b88dea55b4ab448753238c52178c990d31d0eb54c7e31485e0a63b22dc47b5275a2c649d298dc2d302120c22157c10b055d4c6630f85e0a62f233436a531582860d6a921c6a32485441e88386d2a62706246d053118922035c236530f81ea03dc98652cfa59e0efa986c7690eca1c4a985c27503bd4c2609c876d0ece047c983c0f701ea1c4a927c653249e19623fdc0cf0ff611e2982c2d504720d923eec1030666210c3ee52ed87c60e6408292ed076d4c0e09c8211068942ee1e183bf0d4242ea980c7e102251b7e0638031008a037c3dd444f8cf21a1422746dd880e124436f86dd0d0d4bfe8a7851aa5fb0bf408652fb8e5a17ea235c86d0fd51196232846a8f3f1b043cf52f98b6a415a97bc8550f954bd606e8490a5e7111c24852f1887e1242007c113001e077a909c56524254bbe97785170a262bfa977cb0b0a162c4a976c8550fbd4bae04787cca5d305ac13452e78cee1a1413252e586760e32971c6a725c31cac3c0443f887e112434352df840600d402281270c154b7610f84090ede196296dc12f01be137408b52d9882a113a96bc4ef0a59024e0698092a5ab17bc1e152d3847e072a07cc0f90e254b0e06f92c2a5a3170429652cf890214b2966c20d03d94b2e3b78344a593201c3e280a0a58f11041df52c581c20412961c8ed25831f8c3eb8104a57f002405152bd8742438c31f83c28f9f02243e752bb811202c23e7c0af25761f3a3f7c0e7029604543f287eea577452c05147c1811602840a587ed0f811e3e3bf92b911aa212c488878ea5731bcc37d92b7a0d642341aa52b5883e16642a95295894e4a5427e8ffb823a3fea959c21503994a1e88d9286a563049495180e70fa21f9408a489d807e2272008c60b00ce1f9c436811700220f2a957c5ef078d024e04980aaa55b22e43ad52ab8e3a1c7c38b8bf0a55315dc2bc8d7aa54f1d74952c85911e94a8e04780aea54309c4059529f8fca044a94ec033006e00d474b529b8f6e22a431d5299a52e30a43908d5ca52f1c6438d8bf2a52b129c28050e387ee438a949c8b9121d4a460d281bca51f096c0e551499ae245246b4528d8e0e0d92945c49510b14a2608187d70fc54a1e3618686a50b1adc3ca52838e560b3c3c1867906c94a06102860aa4ff1a4492e527d881a10ea93dc7310f2149e6289850b1ab149de284920aa4df1c849378beea4eb06dc2f152738d861d341ee8612a4e306ec38f85e2a4df1c7460c526d8e8e1dc2914c2c111d52ff61be922917fa1e0a935c73311d549a63958782a4cf08ac133526584561a1a931c0c7014949860dd82eea4bf125c2a1525d876a))) (q (q (ReplayFast.packedGroup 6 0x41e0968106904b0ffc412540984365022a24c0c52545511e06280aea7630fbc9d853a982524ea29c7c1f9271d37060928dc085631a741585445825604129a7c589269d47762c691dca57b100c95e51d78e66475a0d5c5d503551efe2ea87be8f7b17543de47fd8ba61ff21cfc5d3073d47b635091eca85304eca144443880e110a965c21f25954ed620193b4a52307e49484f758d163dd297ec13d25f94aee05f92baa51f085494751ad8b0246b2479c73911e523b609188ec91cf1ce447348cb8efe232a2a5c3a50a95014e021805285ff0fdc17f54438802176a3cfc7490f3d48963969224a18700f486154118d9602ec14a535f86e64d7c877531f844a0dcc1aa50718ba241c488c42d385a650428f6c56f23d9235e3a1912684631cb40e388d7263e08c4116802d05a6042418554418ace47baa1fc4190aca153aa1ed3df0c2550ee394910aa86b50ec6a186890e5250d2a1dc6890d2233ac2b78786909f213c1ac54398a8a50de7e68794a86b1e048858d470d1a15bc675543382a2372aa18c4090a69422610d9088a85f0f0401280aaa85b08540e4542b880e1b8410e8658a85313d408f542791d220cc19053f9877e4fe41e1542587e203443d35423880a14c2a10c757066d507e3a686188023012426e8011000a000c3f38116a83b011409487b8a5ef07fc2ef81bf834a06fa032c59d09fd017e032805f014a4bdc1dc46e78d7a1b9c33b8468a8371b2c23352af88064aba003c03710be1ee400383b6a83319fc342846c820f0bac08347cf88661f3aa0bc4c321995056339867f04c9209601f80db088a021400f83c08bd320943fc4443888617a41e3540181b65002a09c44527bd428e10e90a2a8230b44016540f8056072a3e6c7cd03354b360d692cc8d371af420a869b0d0d44b61638325225a0d5209bc137076d503616882d32235502e2b792e091e313fc3a388f109f9502610b8262852745443f080af0012044a145c2930cfe0a2aa03c5d10d5a1ecaa02c7850f0e1c8c395815aa193487c35387070f011e26864872b0f114c663459318a807089c47c50fb8b2a43ea9e1c3eb2785500622280aaa7ff11141df40f981f603e29fdc43101124fea9fec5070e8e14d29fdc0bf01454fe635085f484b3096434353f787324f5a975c19b25d61fca3e1c7c301454fd61fd8084a7e71b1434353bb824a4eea9f8ca6d26254fbe3b3876d01dd21ee43d8478a7db109c051426b884e0efa131c2630cf209aa9f5c7e710d60f2a9f4c5b5034104de09b851aa597050496553e787320f2a9f2c40307854f8e1fe83dea7c305043b784090a6129fe53f8198a78f4f1c08153df87420fdc1df53dd880214b29edc08b01454f1609593c4a7b31d2c2cd879aa7af0f941e553d5824a456408a53d3843e02129e8c0bf0f9d4f3e33b846ca79b02fc21787cea797022405f80aea7931a5c37253c78fae1fd40cc53c581be43329e1c39909c20f2a9e0c21921651f363e687f2a77f452c42e8433076e003405141b183620b6200ac015003202129dec43301454eee0229134a7730e8c1e04301843e195217cc10d05f20c0438953b7a1c61b0c30a409982564b1204bc09701321a1a9dac5ef07814b5620192d4a76709d40585385841a4e123ddc0330f754ec61cc860107994ebe22a845f0d0d219e1f1839907960edc42e8866a75b0e941e253ab89864bb29d4c4dd022917b62f6830ca74f1edc407c8430665078e02383e90c021edc40781e2a74b00ac01383c3010204329d1c035025201141fa9280a743049407391590225421603e9084a73f07e40d281c0a73b087c10b85f4a587048c961400590d6182c00283caa19b066c8668104a147037485152c787fe4b1a9cdc08f01614ac606092b0a7331a9c9cbc7030f0535363128d4ca72b10bc06580a4a7270ba40968102a723048c06f8112a71f0bb4948538d807a00e41345387818e4e0e04580a0a6a704fc29a513d834a44f2994c7b50fae041a980d3530da94bce0a083fb0a69490e3f38114a36f1a2c9945131822a456c28d4dc1818e022c05087c38f86066a53fd3010fe529b631086251b3528fe42288289477049408a4a2d88121952502c66f0a8d262634883b5236d25fe2b9849d0a85176e2eb85db078522a645487b68ed70ffc1e042b18562087c372472787fe036c22284908c6f036c97946118e3e177c177415582aa00b2307c6af0e6241aa2f8c72d248517ae2bc8575196913e665985771979014e02280531c890f56339867905210c0e0da82d880b704ec279811e80af04ec279805587f614c2029c055009239f402984f31d06016c1818e3d00ae39dc83483a105fe1cb42f585f11d11015e1818e3d009239f402984f31d0613e474384cf00aa011c72f84bf0e5625d41ea80570bba0c3472d85df05d63a24733876b26050f562d58e588607016c0248e7d00a613cc7418055008e397c86b830306021c9c3968e5b1cce0bfc73b83d51d12084c89843d58eae177c53f42ff87420f0a02dc0491cfa014c2798e8309f23a1c2678055008e397c1ea83fd07f20fdc8588e891cfe39dc72d85a90bbe015c25f8e3d21ae1cb42e58a6280af001c02b805b0a360eec09bc861112d014e02a80471cbe012473e8053216a3a243088e83026e020404183f7023e39dc01380f301d607c47248e3d0c1e12fc5168a050eae) (ReplayFast.packedGroup 6 0x4464a61890ca27f19ac89f5531a8f62432a97d013201212fc756509b87fa13fa3cdc1592135164e3a585930f35432e2cb90caaa032f249148c30a9c3143c588543faa0223a2255c153287d12a625484ab29c21a1aa96c3ff078d54ae1ed91f8aa532cbc3108b34a95f52bc228547d8e322f246648c3125660b042e7873728f9549e47a93378e6e4cdaa92c6c10c25548e39a9399a54a420a932c6a727324992a90c401078d547e2378464a9b3536408a551da4e635f2a8dc7290d3e17ea1c4c38920c1546614b86daaa2f157428b8719299a18a4a8891630dea23f43ac5495892e5252a8ac3dd0c35544e01f803d0bf54bee2b88540838b071497d55118e320ed48da94cc8f631ec4460550f8daa543630e9272a66718749994a4d8e32220445c87630eba187437a8a4d06ad542e131816b0609433e24b90cea48f12549235509827a0432178c0fd05e14d3687b83b5269949ae2e8926aaa0f143ca82d0832a0753d4262458182a248ea2b0c1530ac21602a80c66b0df60d522e2c46f0b8953fe0db925ca9fb136447554fb8bbe0ee2a7cc3f3034553de1f987b8a9eb18741d68356a9e71d1430954dd876a5372a78c75909623dd2406c04f00a2186a0efc1df101a1f9aa51c6ad29454d5e39b82c126ad53be0ee88d88c0b1ab431287330c0953b601b80310879454e8a9819aa9d704943fd47c38116031c3e154e981c2040a02cc0e102560162a73c033006e132aa72c6250e661d6aa71cb6324e62daa2c0c41f0b02153aa70c237046600b2a6fc41f11615376265927d29b703f404f816c8d9f0ed438e85cf081a156c346916310e6235487b86cf0869501ea0388dc903f03f4263444f8152113c40f54d98f4a1f9aa6bd33f24f953562e7947ca9a7131444288d2a9a31254a67d2a5291149f62ad927c877b00ac1de9478a1071c6484154898e325222a61c7192985443e365910ea99b0ed47ba532788164c9aa64c6292991502e352940aa1071cd484154cb810201fc32c54c98d1e178c45f8863102e238412786670da9531e1da93431ee91bde34781bb0c524c8c2f186f722e946ce38c83b51eea46cc26554bb9eea22de45b86d2909f213ca5b5495a97652da980c68b0c524c049594231a44a5254118822d27be47e2a62d0dd119a09dc36a81d32471530e2e8873328f5530624b86b1044e1dfc34694b721e61bcc37d94baa97f1b043a48614a97b088446a54bb8efe227c45288eb228a19ac1ad53578e324d5aa5cc401077d52de2ad949ca92b08c4a4a50f38ab6103487954b58d62526aa57c6770d0a09a2a4ac5d70d464894a4a94aea96700f401c8262a5f74beca5685f4a9630e94a5652478e6a491aa57d2250be252b620183bea4b71cb492d549b876a526aa55cdd3284d525e2ad9496a4531cdc91454a98e9a459aa53c0d9015543ce879949ca94b0594134547f83ba51faa51c6250da9154e3848552a943233436c54978e3a0ed4a4b949d892e5272a4fc2c123c5469e8b18873234d4c8e3459322a93b10342a3549b8d1618a4a4d8f74a923156ca48549b916e1b52a4cc8591169525e9a285e6a92b0e8c343444d8ce619f4226549387460f121e1c4010785524638e868b0c52125c1da840d0bc24d142a3548f8d621b52a46c7450c2907160e2802ca6674ccc1ab548b87460efa43dc87b00cd522639a850f0eb9521e09f810c87b701441ed802ca90b020c2985381858251ea860d0f30a8d182645988dc874f1c4438593810bde521430483a7218152168fc867d07554df69ef835707fa4df2a41c6570be94df69be865706ad5206a3c8083080607242fa547f8e661ab4312860523d21d6aa3ec8f728f71df424b88e8a8f317ec9be81c891631b2c45851f7a2fa12742bc91f7121949d631487170d1651943078297122249d413246e9856a1a7437454779f06093471653258e024c92a3ad163119a178c12386d4816f02dc2325473815205ca62cc7310e7a3162211c4a908461532a38c6a908a1475616791d481d30b1c113890d01d2422c1ad546f8c5251b6956860ea20707748819450a8d71a648b594698e021e0aa33c21f0cb15196357868b0c1e18a498b54638d321a9c584483783ba20dca30c62123254ace38f86292899405635490152566099aa2fc6b10d6e356aa2ec7870f0a19cc3808798a6971a443458cf08b07157c2c191258f0e19dc89246fd8ef61adc113837511aa212c450835b0dfa151a128c29904464d2c1285355a6aa1b52a27c369289d516e349871f0c52513498e9270a8b318a4a2a545797ce10345ea545586ee5134a29d2930c1d514630f9192a65b0dfc1c8439d85860da499640e99222243c46a883511d6024419080e90a7e0e740ec87a50fe2052aa27c2c3044a0d544258849102a20ac38f81bb091e14ac1774d4d8c523532a26c32b0e6e1d6a978c0db25e14a1e2ec9286a52b167494a50718ef641c2a10c707243d00461f38010a82f04aca0b413787da04da0f1c1ff03c50be609e82f8800b012400250cd82564332967c3f9259d1f7609687dca61317649844903881a240a9afc73d26bd4f5609a94208f9f02fc3e753bf81ce4f5295cc0c7277d1b7e2d393c48bd704940cd44f98bd613e2336c1250dbd0d4e3368352a27f198495c50cf8e3a44fa47dc033219d083610688faa63f0b1c98f53778d5e4ddaa25c6990f0d)) (q (ReplayFast.packedGroup 6 0x1dec38c809b197a125c0aa8cb509f2143c47386451999026e6188cd1041a0ddc5b3877b1386271c38c8595196a12542878645199a239c2b8841f29be02ec0b083f907b2026c97a828b2af207ac0ae409b883e1b143528563217a026c25448e7892a567c487888d117256d2322c6c50e6e1a6415686e524d2560430e8bc919920cac2e795270ebd16566188cd1041a0ddc0aa8b66841b33443bd8c310e6e27144e087190b2a333430786af1222243c48688c7119a22e410684cf0c8a332c2e8862529ca18144738759065e0cb418894db28f623ac6648cbd093247bc2b18c970d1a1b54369942510ca4f5a322c77b0c1e243c1068c310e6e1c643a686c324e60f740aa861d0c362d9c2fad1f9259a5154a3681b51792132619383078e560c1a0aac59d01760552106c8b918621cdc38c874f0a0a32d424a850f291256948418de7064e0c4415f861d0c5254047d18cc90e561a7c2f885f5099203f4106459599a21dec61887370e321a649348bc906560b042ca8cbd092e378c3228ccb0ba255b4a138b6703a60ab49a14de399a2165465e8c310d3249a45e482c10ef61cdc3a78505196a13e4ad2889f121e23043ca8c970d6e465c1568b668c8b1a649348595197a125c5e4877b0e9a167493993750c8a18f464b83c719921e3c1da8de28b2b1a642ca8ccb2ada2d9cad6c2ad0d7e459405d95acaadb30c434c926917920b041958737106e42a4664459598621a649348bc905820cac3bd87370e321d3c35c85950a0a32d424a850f1bce23a4a1388f703a61d7c30e86150e02442a2cac6b90e9e1d34ab98595192e4f7cab6943d19920ed42b39022a87b1a64394943c8f1f30c4160832b0e6e1c6499b9427116a074c3c79166833f1e940cf55b58e6e143cad9d489062e13920cfc7f9033b067402e819eab630f742ca512f890644ba0aac6cb24e60f740b0941908ca10541488407055a4bd204dc09b046605522cac74d0b2a128c28384fd0c2656be08d9430ab5b0a2c10991d2ab574cdc37655a98272047aac0c6972b01569638c95a4940b28141ad55a79136494c487866111d537669ac8dd926ad12d625a935b8c524d6c7ba55a5892a143c6f388eaa3a31c648e855a3a11a0d6aad0c1dd0c09567e398912aab3b2f245fe8c149f9b238c7e6917cab371a4c40055998d5e494aacbc2ad232d494e3be878d121e494c486559587ba13faa91c719092a548aac9d173091d541e24a9506a9eb22e44408719099a53d43ac550590b221f447a95048a9f050c2b8854eab230fe4248558f86ea183aac6c1bb24e222ec17a4a3f858608940dd8359147e0bd2894c2ad2251132628784950e32220445c958d09914ade1ba86b7044e4adaac6d4f521050b7e314868b0e621c6416f558b8532519216fc911121e536c8b188b90bc60b7c3ad558985be178aabecd7f287635eaa8ec6290e621c64307946f28ca46dc488890f29b6081c068916311720b0c7ba94cd0eb20fb409a8333108221e423c4351881a125c398877b0e320d3c93583512af953fe0a18172a0ff1adc5d09233054608ac68982650d2253fa14fc369053d0d36335835b028641fa198c6fb069a0cc2a78c911121e233444086d529ea132aa64c8eb113e150237bc36903761bdc29594c8a9b718a42e787310ef61c64488890f22c622e4a7888ea91df1a4492e90f7036e1874a0a86e491471adc34887310e3241ac488890f121a458c45c908b24ba43dc47782e70c3a5472318d0a91af61a649348c010c62513cabf8b168c630dd44518b92869f1dec2e886b326910cc61a790f2853f0b0c11287310ef6173c34981bb10b61bfc8b18815105e4514938848f04a60bbc1aa86310c5e03241988375053d4e6639a87192731531e2ce8190a3671a342068497292246cca63814329b5561e34c944b2afe42a4934838f0ade2cac6cf8c15064e345c34981bb06d20b0c8ba925cab0b211445a53998b9e18a49cc5583921a422c1ce55818c7a1b92abfc2b5072155f644f94b6aaf7054cabcc599213955de8a68118aaeb082c89a55738aca4242ab8c56526e555be31088f2aadb15548485237881a48da8ced19d0a694bce28092f30a0d55ae3148d98aad31894a72852b0da91e7e2cb879ea9071a2c46a548183925204a415567841e0af2ab2c30d051d558e2448462aac3159c971555f8e5217d2aaec6990f01556e53a8a7100590716a8981c4aab30ffc23155578f0a1c1438381590ace0d943428550861700f401d830aaaab159c8485553a6ae2122aa8c327076a1c64431888124ba43dc0db8757060a03f4266551da912357c8eb951caa9f0f743a686c323f155368e68790a87b1ae4a1e510d8ba21ad40ee910ca1b7436c460478f8c3a18f487b8cc886971dec11386b70dfa1e3c1a59348aa97183c8ca94ccaa9318f493955478af2470aa1ec63d287a0d5a9a1c0bb05150a9634883b50d321afc15292650456102c9738267036e027c9a1925caa8b15c484e55418d220ed420686bb0d32449c2b888c11142458c439954121ed550e99c83c707fe1b8aaa0c61d26a154fe0f488c09d733ae482a84bf2085494e475815f24a554d63bd9534a87f1dfc845943eaa7b454405946818d6e41aa254c68109521542a9dc6291eea12ec3ac553981760652a9bd53319954d664249358aa6b44fc37f88eb228a4d664879358aa67) (q (ReplayFast.packedGroup 6 0xc543af433181360b1c39b8193041a1dfc38c833106a2360c6bd906128ba173c6be856f1a06533445a88b310b2518448091af17250d4604d82c703261dfc2b3945d1b3e42446b7849527310d36a4c94cc866336a46bf81958ace51720c9c20d032a31e4357834d18d2026c3bf835306ea2d5c0c98c7523de15542b78c430d1a103419891f706a2317c0aa8c768327065404d835306ea2d5c1068c79069a31a438c854f2b3e15c405d819302865244621940b24662ee437b8ad286a708340ca8c790d5e0d3463484971336267c398809b0efe1c64a8e860f18ea244448691ef02be15542b78c430d1a52742068353028a051c83891f711aa31dc65a8c5e832b29a48f785550e521a7ca89809b06e6239c307890d2116057c48788b9106a220448888cd0d5e0b1c1a687310e3215bc47d8a39032a281468182310d1a55a46be4a05a116057c1b982c7092e51ec9298a05028a051ca7385d30baa37142b88143033a06443f9810f0f42011c192423184622c5a0cac09b0e620d34163837311ce183c487890d02be422c51c8a690d3e1ca441a820d0e9e065251cc77f0e9e14144808a392b4a28146af41958d9602ec2ce815526fa506414a819503a6043c1924231972629243a686c324e608c430e9455180123ee53491ef0ade155434f872901360dcc473860f121a422c48788b91222233435782c7069a1cc438c82250d1e154498f88f92ad228e453388fb1ad635f247dc1430d1e08fc48686af092e51ec9298dc50ae223ec0c994f10126092c6df4d6b8d1e2e4c14c950e94cf050c35781551ad528e6440877f0e321d3c28289012b4a539c4758d5f1472174c2ea8a66833f05140a3819e9ad735f424b954524a532d62e985d5002621b42e985fd07ba0f446f24a6981360b1c47383730c1e536c48686af069a1cc438c8a6314c235eca3d866b0ba6175447c8a67828a051c3d287f9033a3712473c20d0e32026c398834d1afe125c1b982c70efe239c2eb87290d3e47bc2aa95332b4e36842bc8d6b0d8605543a6927307ba19048fc861b00564b340d990bb0bf5239e106871901361cc41a68d7f1b36239c59386a7092e0b1c3bf85cf10b222d4a3d890d06e641fc83548e7892e0b1c38c877f0e62173c42c88b511d621c44248a6914ce1a4c14f931f1822502c68983b524fe093493e4551ab06183a1a6c34d0aa2510463a4551841a0d3463c809b0a9e183c1ba957b16ad153e314868b0e621c64a6d82df057e2ee439591e4869b51041a644af86560dcc16387310efe4d6489f9356869b153c195809b06e6083438c8d55069a239c488890f22c622e46f182df29ca36621a6c567041a026c16383730a9e15441b48cb50d4e1e043828d5506561cc43bf87191bb2183c16f946d121e243430e88351172422c19094890eba0d340e98d6911d6507c25884af27be408a6ecc32b058e1cc43bf87191b36173caaa94d11ad515461958373058e1cc43bf8dd88a9f510404d8373058e08342a785509bc7366c68991d11b41239e30791191b41154660889c11819153e04d8373058e08342a795611969153e395809b06e60b1c398877f0e3208942b387810cee154424984a311ce1bfc4749145121a0d6c2a7889a8aa30dcc163854d0aa215c40a195a30f2132d65938b231383536c307420da8d6083404d87192b0d0836abf869924d21b3404d87190c8a08344cf899b17722b4c6348497053e42a463a420da152026c1b982c70c8a1cc4abf820d0d3249a438c8cb51bc612a44e04de3981e30046068bdb1582125c349840d044a0d3a65ac09b06e61914398957f041a32d4acb89c0996b0b1c34c9269181e300460694c3232e230c156946116912c96112935e938b0d144e1c217282a0ac24e0c32b058e27046cc8b23173a0e740ee8849106a0c824e0c32b058e1dfc2e789c1073a0da4aa949c1964a20dc557483b844a0da49af420d81361c6483095870d3249a4366809b0efe1c64398820d133e266c5dc82c30c8a31a424b944b0ade42a46218c750b9e0a7c42c8ad3116a164e15a88ee841b42a42c986451202026c1b982c70e621ae434c92690efe1c64473820d11d621244e0839d1076120cabf8b231622551c579483b92021a6437486e30c3a20ea4e0cbf7181a1d2caa382ad232e2f6a480c497092a357a41dc09b06e6239c19582c70e6220ec10648e78e9e14142e78de70a1e35a241dc77f0e3251ec47588f710921d7c1ce94e08e971d3c282873117ee30045a495a50af21adc48787948c8b159ca25463d86d24ada2c9c09b06e60b1c39886b90bb21a64934877f0e321d3c3a681550b2649cc1ee859d0c3a18f430d91f926ea074c0d98687081618c41958321107624043af850909fa01942499303295518c63988719169230045ed8c0d092e156c34885cf0695164e35c874f2b610836318809b8e3230c439b809b0f164184665820d199a18942c98cb50a1e16848dc879d16ce19cc8c99269118e567447e832b0ebd164e8308ccb0ba21e2c2c9874b197a42ac3cc8b670ce6464c93488c327025672106d46b0137334404d8ccb0d6630c4106837716ce1c642548ccd0c4a1654470890f2b3e15c436580bb0c8a1a1420a8291192e0a5c34686d48c8b1b2c93288b115c611bc34786d28b2b189439b91011172181418a875a89531a64ad6409b98623344106837716ce) (ReplayFast.packedGroup 6 0x51b436a8901864e0a5c1ca48b38b9e0ed4a6945c58d6e500a2a7c58724a906460a6811d03210e062ea82c910b1029e053814f02e50a7e3ac86d30a121712118d4cd263a4aca04dc013013608c41c18c7c8463004c8d48c43215231d41c08c69092e1df44cd899f01361c64398854f18f21a649348bb906f630c4161829f04622b4a1c0c013116631f48548c751aaa310c04d838116ae25743228ad318f20a64a5a48b3802642a463a854f0c8a31e22a7c01301360dbc2a7860e8e5b1c64a83434d8e32173c1a641c58e5a0712451c74d06291e3e163835a8027026c1bd80128c7b159caab46318e3254ea134c01b04d1154e20f8553219508c615a823086a31a7437242318d3a173ca4c88ee82371ae4ac0401381360e0c544811b06a208c41a8811b058e2a24009863d235242a439b809b06de1c641bf86310c1e536c6b48d0f2552553231ec2c701360dbc6bf860f29b642a46bd435182360b1c3bf8a890026240439b87190d32512c85492690ade0d446b78d9f182a143c2e785f586564a9a1a8d44b0aaa1a6493490a90d9a0b1c3bf89010e6e026c38c837f0c7a569c2bc8b8d19f2452411386b7081a1a442e793488237004c544873701360dbc6688cbd09f255343c78c97199a502c8cf872928f9004e544811b0bea004c118cd8306a242a46cf40139512046c2fa82c701360dfc11891a92152004a1e8c1c72a15004e04d836f058e54cc24b877f099e1cdc38c86310c1e536c4878d0f14c629846cc88eb292a174c2ea8145028e004c3d2886d0ff20f741e8819d1b8d18c65d088b31b3508c604d836f0e32291c6bf8b930d5e183ca6d89111af6231c46695a11afa35ac11845f582361cdc04d836f0e323344666860f1222231c1bf8b672b42332c3a686c324e60f7430e85f50c35046e544873701360dbc38c878f0efe0b1c34c910b289642a493487010ade046c6c18d9f182a345c24b85cf06564cdc1da8691284e22d42f081d323a218748b38da482372a243c7944b0ade155488587050e021a6493490a9058e1dfc366873701361c643a7837f0c620ad41ca863d092e569c2b892f30236271231ec09b06de55f45c98d0311463002318c2c70efe1cdc04d836f0e3218f424b95352b4e281411386b7032623e4487890d0a7a23ac84586310b9e0e745914a05955e0da45a4463d962e2e4c31e8c008f1f2a2404d836f19a232f43bd86992216512c24b90a924d21c042b78cc91792325c2e782c10f1e54da4d0c719076a4d6a4aec56711f71a9c3c348e78ace1e6e3c2870121951d2e1b484ae8e1f18a4a5d46f7844e2aba1edc62928e90e8e41582ee82af0f6c30d409b82ae1bdc634809b17fa31f44d0899d0e9e0e8c0ab809b17fa31f439886f718d2239c63c86af0f1a436c2a78c4323da31d237bc157013626844ce83a78ace1ea21d1c5710af2317c0a890a126fe0d8c385871105ae064488d823b252a00b408d919c84d301ac086415781362ff43a586f7182a0b041d1809b2afe508435387810aaa36a47fe8143243e0b5c117937f0e32055c0ac919f02d2556c6c18d17236636e4134877d092e52dc6cf82a3113e0e9c9358da487471d2c59586f7182a0b04195809b0e6e1c643cd87070e161c3c16b910b1b521a3c8cf83a3174a1ac414c88fb06c619e4a3f930126aa36946cf861d062923ee0a8809a8747026c8cf8d17221636a49bf8719046a372c0a1815702b2556c6c1877d092e52dca48889f1b3e49ac34f94791b4a0e8c9f9479ba142026a3afc15f092e151c334947a8e971e6c24b86f701364dfc39b871911ce23ec2aa856f0ebe05447fe836306c2088433f823b057e1c2c16b874b06ee25745ba8ba1155e103434a86af23ee0d3c5c6952b173d1d2e04d937f0e321cdc0a88363044219fc11d8361057e1c2c16b874b06561c1c33c8ffd092e1dec3a79533140a51e49ef91f91b423444a4086af0d1a10349ce8dd32691281604d937f0e321cdc0a88363044219fc11d8361057e1c2c16b874b0656125c50286b70326494c4878571106a4cd40c84a0596ea2e848d98b9c8e97125c29b877b0e6e1c644bd8c1117b62d24346840d06ee0d3c3a5952b181d23ee6b9809a8f371bdc04d87370e3223ec3cd8a050ace30046bf832b070e2e4c0c9945928aa51fc4878d7b0c3a35f445c87290d3e0c54a44874d1abd0e1e11a8386940b432442391ef02b235ec6008d7f28b62c5a3cdc79b0ade30046bf90c923de2c5ca2d8d7a91f7026c473d10b0e0e4282459c1930b9e54c23afd43301351bde2c0809a86a70f5c1d5420d809a012c0c641958a6a140a0c9c3770d01026e04d819318fa0654634849727b2317c287820d18f21d7ca2e90a918861554a888c74832b026c0c9819518f9026e854809a8663143c38c9504862b0d5c9ef92048137026c16387370326083438c874f06620d4c28286f71b3e366c6b490610a1e193c6cc8a6d298640bc46188f7062a181237bc3530662125c04d82c70e6e064c106877f0e32173ca3d8859118623dc45a835120c21bdc3afc56f28b91bde3a7864f0a0a1cdc38c8de30c52533467c8d110a1e181418a902e86a3125c16387190efe1cdc2e78859116a51ec47b835086a7064c1a993d91b3d0d4e198849701360b1c38c877f0e6e173c42c88b528f623dc0c9820d27b20d466d494cd1a2e502c9598c14862b))))) (q (q (q (ReplayFast.packedGroup 6 0xa94348836d28c603a45848499140a2e1224cc77f0d6e089c46a40e9832615d444d890f117220d41b98737058e1dfc88592690e021264195944d155e0c848eb861d056a011c0e98a610dca459c3558a2101d22e0a24cc8b9106a2aec4b889752afe0ad41bf8395168a0c9c0ec436d8d22064c2ba889b121a057c8c886f923760dcc39b954d081a24442d1878b0efe089483983a311aa1acc1b6869924d22f945f6815516890db62d181891a6205545c242a5943228746a7869924d22fac195944d03b218745308b8083570dcc0d582a506da12641d194630f0e15bc2b68cea86db026c462856d0f0a512c3c3872b0d4e2f7c3a58af8854b0a9404d88c50ada512c68d41ab83260dcc39b82c70efe10340d585cf0e2e0db424c82db06560e8ca3187870aaa15b46218b03056a14ec35f9129045628449324499893215b4621936b17d11266a258bef081f1cac3c243a38e2e0b1c19581bb073a0da41d1884886db1c5c04d855b2a9a125c2b6857111660d2e28485c683570a9404d81ab0ada1a243c342a59a8637946a741ab832610341b987370e32026c2ad84970ada37ac1a5903328960dfc5d341939512379c0c983730c1e243c45c88810e6e06ac394869f23de467c2aa81db19d21c6428b872d0eb233dc30e862524e6341a0edd1ef0aaa1a7c39483730c1e2434845890f117220d44158911119a21cc3578737058e1dfc34684710da61b6430e955f06ae06dc1d68435087a19bc33480c906b643bc12593830f8a1f243ec885306da0cac38d82f324521d7419184b302464b120d5c3730c1e243c45c82c70356076c4e08a09141a35ba0edc7371a72076c38c907a83571a340d541db9806502c68241ab8c1e244c3418911119a1abc23891b70da634e430e86250a2e15746c28dc70b6d064e6f385a315120dcc3c58737058e0a94394869f23de442c8cf855514a2295469e8d0903261c6428b890f121a220445c8a4d29ea1d64193832f065603f430e8c072abe0d5c2f88309036e0eb49ef8b1d0e16131490282250d2a126424d931302061acc83887d5081e1e840ed81aa8327168c1b9878b113644640c9857703122e5c0aa8d62854b379c54483730e6e0b1c3bf8fa30b9e1c5c3d784af0a2e0a94482832b0eba23dc47a88e920ce20c424a906b22320c8435581d3099a371458e44cda21646a43808cf72a2a341a257c71715120dcc39b82c71a7a518c580910b24d21c045f3832b095e243c41a88b9064251348eb81d30c3a459c69d44af832628145be42a58d221c5c6f38a890e6e145c2ae84af054a3ff458e890f1b890a9634c9269054912be1da86910e2e1cdc19584af0eba23f447b916310fe497417684cc854b109c2c98abf116a0a948338193168d1ebe54487af120a1d2c8d48ce8920b20ec603940b1a1120ee34c91a924d22f623d7cde715121ebc2aa855d289634f23d7c23f1f462a243d786b7107634f45be869914c249a499d8be703760da47bc483b9f461ebc35986b70d56199421386930e2e379c54483730e6e0b1c3bf85170e960ed445984950926241434c883a920b1e2c39b8a5714a6301c7fe81891ac61cac438890f0bb21d3421a889b0e2611bc2b8940d243120eeaa19269204a0dfc5a347af8d26089438b8de715120dcc39b906b10764d7c488890f20ce458c7fe869924d22f9c1da90f70d7a1ebc4824ffd91721c5c69e8c070a2e55443ae4fa39bce2a2439b8d871a721a6438c851724d2300c195874b0eba2c6447a957f20ce064c1bf8b949bcf379c54483730e6e3ff48548fa29ffb1c5ca32890128dd3e8e6bd856d0f0e1e14353872b163215446014de79512379c544809b0ada512c3c387850d4e1cac58e874b180d379e69b8d3d1bcb15b4a254de38b3a4d926ecc68d081a11c499986d28a33146489a4dd38e3651326e3c57724e635820ecc73706420c8c3ae81d9025253626e2c193140a2e5a6dfc7370b7216dc23b84751b4a0c84191876103fe4eea6d2c32f065a44d26d0c6f90a7e35f63bf82250d1e23526b7c3730c1e24448b1890f0e6e0b1c3bf85cf0e2e5194a3791b71eea23ac068832f065a11d41cd91f29ad70b1c3bf85570aea125cad3442986e6183c486908b12221abc3bf80131a8650d4214871707b70f6c98f44298c1e24448b186af1a8633aca1a8b030b9e46dc7ba86a7085252f493a4d5f8e2e4d8a6aac71707b52abe19583730e6e0b1c487890d106a22e484583210eba51341ce81d30c3a2aba68bcb0525662aea681c48b19f316342e44cb5a39a1e5263cc35b0cce19bca1c4c778e2e1a442f145c38b0e170a50ac6a724d1284613284552ac914ee50a8a11286a0dcc163877f16fe1adc11386fd01d24d2429d879498bf11541474c438026351a2c9d0a9157e2f646018c070d4e164a5d0c22b04c92e7e2af912496eb1b2c5ba4b9d8a2616da5c9c3f50f7115263328548971b15d48c84b7581760a3a5a4c14d00592c1e34c9182955f1d3c58292ef23ae52a4583415586fe0552536c6f90a8d29a69398b1a94cf0f742834a638d7a44ba530c69922c929261128a4884bb09740a085c694931abc9af4a4780f601e41a2425d8b8e508c2e4425584aa09743434a39849638b2502c2a3265927161ca90d1071d14860769486857716249a785cb0a420aea4cfc3270729266e156932c92bb183c48888cd0d5e) (ReplayFast.packedGroup 6 0x23ec8d4869f202e175424b855106d20d323abc69f2a251d5631091d1263a44ea3a9c07d24451d2e05d816080f3555403c457d8d5a18942be46f18c3a298236dc6ad0da518d61b88b4c8c671a7c93442a58a2e1c641da91a90e6e20ec19583a30eba2bc447f82a50dd112d638c84b5069518668f4913a80f345fc03c45f18d3e1ca428b8719110222e41a445d3875a0c9630e91c6833f1cdc38c84970aae145c163877f28f6216441988ad11ee21f40cf83248b27145c24b871928f60e022bed0d322750cbe453857c85570b1c8bd407981d20aac009851700f2164c197944b0ade42a48098d0d1b160ed4a9090088b2701e434c82ab0026145c38c80e90e6e0cbca25856f215249a46868d8b18160cac1b4875d164223f415a916311dd0cbea25856f28760cba1c0c85911ee21f41a4d50322750cbe2ab84970d32145c38c80e90e6e0b1c3bf9269055e0cac3ae88f728f6530c2e78de91bae36bc9659272855f30744598be280f30aac009851701d21cdc19780791b2a0d242b78d0d0d1a26842388d8b0e521a7c1c0913b11fa233436986ad0d6236440aa8b9a80f3004c28b871901d21cdc3a782c70efe125c2ab82af0ade17c4394869f0c32187489d88f702be51ec33485411bba50c420480790922370c2d68dda855f004c8f78557092e145c38c80e90e6e0b1c3bf86330b760cac3ae82af11ed0cbe15580130a2e03a439b832f1b2a0d242aa856f1a1a1a344d084711b161ca434f8381227623f443988cd0da61b6c33286b1052e10e45cd809f04962c841158db88703187431288a31b210d2638c91ef1b1618a43458d5f13424d6c47e8d0d075a458c352940b0bc6302c0db81bb164202a4a57432f8026145c267871901d21cdc163877f092e155c2c9856f0be21ca434f86190c3a44ec47b88f510fe51ec3af88310702539c26385d30692051c0a2819f0f421e943ea87e711da0c8c197832b020518662ab849706ae0eb4262888310fa21cc46688590ba2198445181891bb2348a2f8c7190be244ec47e88f7119a51ec2e7865b0c31164e24b80130a2e1c640748737058e1dfc8f788fb0c6616ec19583690b261d72319c71925c2502c34485f1227623f447b88cd28f6173c30cc6611b664cbc68f45f18aae125c28b861d0bd236cc31292731b5d17a638c86291166349a1a6cb3d16660d3457e45bb984e30741a5c5cf254a357a155c56d2896161c2dd85e906e20dbc2b680e90696297452f8b9b265a17242e3838f05561014844434b892e1c6439b82c7069623dc6ef947a8b7715b407488fb0b76175659083690ba917a62b687190e6e0b1c2f888fb0bd2125ca1f88f70b0e0d2e38c80e90e6e0b1c3bf855106560d2a2f8c56d11f617a42ddc5890b7517a68f780e91b162c841d185d58f0a1cac60545bb8ada47bc38c80e90e6e0b1c3bf84970aa20cac1b4834b0b27535459945518a7e15b48f78c27183a0d348d48be28a7f15b4207434b8ada0d2c3ae418f82a6063a29dc74d14cd14662b68786899b34dc2898d2a895f08b40f643c187420f02250c6bd08cd127e0a1842889331be48c8442986fe167484e4325a9ce0c921edc4710d1a1b621e8c6af0da50db620a8450864b1cdc3ac875d0eae16e42db80cf07e63692152c68308de16da0edc5e9033106ae0949130833f011c02283248327054c0b841378b9e1a4424c40e986e603a430789130d06243c45c883503261cdc16381370aea0a940cf87290d3e47bc0ed919f0aaa278c4ef8dbf0a12144c673836d15da06ac38d875517aa0c8c912810f27be01920d5c9e52a261cdc0d58bd506565134a72861d114633ba1b6c2c70e6e0dcc307890d211631e40af8911119a1abc3bf868f1b42569c2a0875308161b4c36a859d08de0a644588b72833f064c09b82a50aea0dcc074860f121a422c48788b90e6e0b1c0cf836d07a246dc6af84750b5e31e438b8373236e5194068860f1222458c7ba868b0b9e243c39b82c70efe51bc475832f065a001c411853f09320a721e8cced160a15bc91980a9170253fc465436d86e615441ed8beb281633b20cfc5750c1e244c3418911119a21cc357868d08e215648db86d30db253b42db85bb143a18d431980cd0a3104de854837301d2183c48788b91222458c0c98737058e1dfc1b6819f07a2173c38b946f1eea357c475832f0736127409b43db8e2e0dcc307890d21162444357868f07b50f466a188c519d9067e1b980e90c1e243484581930e6e0b1c38c809b138251ec46289eb13ce19ac2e985d51b92067c1ad436d86e603a4307890f117224340c98737058e109c34684290ada1e143c387150e561a9c4ae862906da345c2a88bea86db156c157cdeb28f507660a1817081d342a407441ab8be2071c912861d08061d6c1938305055e0f42074c19306e61e2c39b82c70efe06ac2ba889b121e20d445c80e9054a0db42e7871711d6128424f849d03b233c4352919f0ade502c3808bef06560e8ca26832123ae2c2430e81d3031202a430c861505fe19f422841d983260a942ba889b121a422c48788b9106a0dcc39b82c70d32512c8d492690aaa278c4ef8bd518f20caca26814703b218745308b7286db46a467642a58e6e1c646b540e9832606ac2ba889b121a422c0af890f117220d448883730e6e0b1c20685592a9a46ec8c88c790de21be4250849f028e)) (q (ReplayFast.packedGroup 6 0x47fa1ebc5670f0d0a2e0ae8cb709520a2c35e86e70ae216842cc8cdf19821cec24e91bb081a15648fb889f03d2206c35b888d122622ac5b5879101760dbc1eb84e30b6e0f242378a4d0d0a0ab414843d782ba0f5c65b46e785161a64254815d196e1b9c39190ed0f02337c2aa85770e762734660849d237610348fb889f10361adc44688ab16d602ec1eb84e30b6e0f24a8f49cd8dce0a2c34c872323611b9e25485a302ba32dc66e85130dce337c2bb89cd198232ac282855d0ace414a4e6c15d196e1b9c66f857719ba1cd428984a9237610342ac889f03d247dc44689130d6e44cc3c88b6b021e0dbca9c46e782ba32dc66e85130516168c89387012aba159c660857323950a2e254815d196e336c37388af115a22ac0af90672376167c6608cdf0b3243b46558c3519ba1254285855d0e820a2a373c4a919b611c421385a302ba32dc3738cc1083e1664655850b0aba16dc2bb8cdf0d8e43b461a8cdd0e822684669869f0e524df4231931107fe101c8e346e7895211c40ae8cb70ae646ec2ac81e90b6e244c2cf8cdf0b4243b42898cdc8b3f15dc39d912a895346a464d43d78a1632aa15dc3830b4249420f3c82319bd05860b081e716d5058605d88b102c2121c1ef4237903623020aec15d2aaa33020aeccab02ba16744e689cf239e326c15d8cdb0d1a15b411b42bb89160aec583415d986a45fc66f873d092e057466585570aea0f5c2cf854103d2244c3ca912b06ee336c2548b6a8b3f45fc66f8c350e7a15d42ab849702ba103464d940b179a0b04390925287af15d42ab873d092e1df41b78cb50f2a326c486815f0a8219a4352832524d22f32192c2c10e4223a2154c57521b50a2e38c8881117213146af8759075a0c9466942378b1245fc66f8cdb02ba47bc2e385c919a61424291846f19ba1cc46af862921a5079e8918c3482bb057466d86af0d62337c8d78b6a82bb1aac0ae8b6b0d6e337c0cbc59f221105760ae80bb0d560dfc15691d282bb065c0a191af19be02ec2ce919b19361aac33289cd139e0aa4145848b199608dc5ba829103ce0dbc0ae8cc10aea15642a2815f121a1eac61a415d8176167420f815d07ae058211bc0bb0b3a27344e78237046650641eb8b4885170aa405d84690dce1a141098b74832f1aac4e689cf0b3a02ec156837f05220a2c0cb81b3046e3feca0c4a4d8176119a50ec3dd26f92866841929322f9284625191ac941b07e489e400f8fca202c0074a098e461e024f5c905076a535a4f3d0c5232527963be91bb093a478a3d2c7a50fe2052225bc0e5096e43324f1c40d11a9277e87e93850c29270e1f794fa877b1a841de49c184164f524bac71d24fd25c61bd90a0920b1c7487b48ef8d2649c21b2c56702b20d9438391c120bd214e859808500961192318c71723c916ee38d91048b1f0a8c5d044b5881a156421c434d88724cfc63b42af8d2649c40dd9174846348f43ff419f844a2b2203cc14302d9004e3bf82c70e6e01e41578231096a0cac28784952352067c2aa87190e9e0d3400985050aae15746f48bd910b6216432291ef22c623d45ef863117b912d628784950e321d3c429434d833e155403c874f23de512c28c86a70b1e08c4287849523520abc38c80e90e6e0b1c3bf834d0b760da41958ddf299d08c68d4819f0aaa01e439b82c70efe08c400985170aba512c8f78cfd096a33ea118c19f0462155428c87850ce61c048c6423181d201e40cf82af235223bc2aa8d01289647bc6bb82311ae123be5ff8bd70ab615745fa85830135222e15a89c290a7522447b88e91bae37a40a094850689163e1c1858f106309741c742af833e1554207419f8e9e01e441885050026145c82a819f055e1cdc24a84970ace15bc67b90a91ac2214c1da86bb0d32550c8204853892a125c6b08d63134233da198c3d923f10a9610a8394833f0cc415788530d7601e438c87370e9e0b1c3bf86990c8a512c6f2910b24d215bca3590a900261414380954306de37a4893904111d215c447b819f0eba0a941958c0290a70abc19886bb0a2e450404d433180f21d3c19888310a0a0abc03c87190e6e0b1c3bf8de9215223a442c888b11ee21f43ae8759098e0cac30e80fd10a623bc4ae89050e921e5ca9285712419257631286211831241660b834b183d23be5fd834b17f1214e19392690e5619cc184870b10770e0c3cc4831855e208e28c867322811f262b691ee86630abc28485170662026a2eac38320c10cc62b690ac855f03a403c82af0baa191419845f5a3fa10ea157c74f00f220c428283310f92208c287871901d21cdc163877f0d3249a48548de90bea0aba418cde50661208e38c80e90e6e0b1c3bf8d010d32146485480131ae2145c45947c9866217a62b7944a8b27158c2a8c6a525c10cc60748079066212546bb85d50aa2004c28b874f0a0a1cdc2c98d01134251046b845938aca41521c0c5170e3223a41c043318e9e01e42a8850500260cc428b8de886631dfc163873701d201e42a880130b26145c3a785052a461f242f490550e3223ac44f856710461ca434f83309047347c8dd8d8a8f93154400985170e9e01e4282856f20a9164e6bb87190a2e0d2c6b894410be21ca434f8d67233e21c447085931a0219846ec47af8092011427345518ac215422eac497092a359a2a8c0e90e6e0b1c3bf85190ada) (ReplayFast.packedGroup 6 0x376c6d540b9884202e4236438986aa36ac2bc810f03d246a46ee43558662333c3bf83550d121a9c34f86990d4a2ca46ce8da71a2a08942e7840d22fe35b424e838918f61ffc163874111d61c746a443878b9e520a1aac355165228541c34355887a0cc4667822524d2304c16183690cd6197435f88490d920d5235fc331199e1dfc8bf8d6d093a23ac3a08c7a8cd710348d48d148cbb043c0f485cf0ba21be46ce8da323de1e5c2aa92fa887b1c543c143898d621ab45d183891b450e1e1c186c9070d10de21e865d086d17b61988dc5199d09961b99376821f17b46d5810f1b4e244c1328c132816345435f90e90dde1bcc3358d488d7f17b46d583311072333a132c265021e17b46d38dab0d5e1afc489884d0662333c40e8b29073a0da41b7837506b22e8c0a18ddb2a8a1e3240ec10f0bda36ac6d389130662333c6a48721103a1bcc874883986e631ea40ecd4904ca043c2f68da71b561abc35f8913109a0cc4667877f0cd6345491991ed233e2e8c6ce870506ea1a2c6f3835b100215c429e8c348cd709940878da70bda36ac35786bf0662333c3bf868d100210346c085672122371c6b6873b11a509962f68dab0d7e22f41988ccf0efe08843358227044a2e8c59482a30d4e48cc1328d491a2a06dc4ba8d9d2882071c6c08c13092e1c846ed88d28bdb043c6d388bd0662333c3bf91a9215234546a48d9d0d1a24142e7861f1b461d2485585ed1746089c35888008d7f0cc46e48cce8bdb10345ba410f821e42a46ce410f821e0ab435f88bd103a19dc342912922ca4dac41c8b291b1a09942f68c5e903b043c45e881d165220e6530936b0c3a23bc609481d821e1e7635f9264891348cc59442b78b9e1dfc112959a821f23244268331199e2e8c63d83711bb22ca434e82b5021e36ac35d86e50c3a464c6d187491399043e1988ccf174631ec1b8884d1bb22ca44658143021e36043ce92b4821f1adc4898331199e31ec1b8873d0f2a15c442682c71bb22ca415a869d107229bc53585791ada1af415b83950dd21b9419382b1091218741918085247e043c0a095951b451e763828d8c8d930dbc36385a10f390e1e6098331199e0e1ca2e946b215241846d38d9d0c9e368c30f944f20023e9c594830d0d4e36347c0870105da1e64758867f25d10e1e0e9838716521b245d190611b46077463d46c984561b221c3cc130662333c1b4900286630cc45fe8daa86630544941815106621c1c1bd83608663054463d8c130582372c5d183311b46077439e8387103a20d4190837b064e304c0a88dcb174631ec6d181dd260a07d41c38de31f3e0b9c7ab942d071920760a88dcb174631ec1988da303ba0e1c6f18b29103a23648858da69bd308640e5433186f605449828dcb14de29ac1b083630e160b5c33f823b0661379e3d58c7a8a93419c40d849d0af215248be438797fa36ac1c38ba306ee31ea1c3c36f070d1b2636491429bc70dec8324ddd9a92230468a4ddb8e7a31ea6ecc39d26d6304a6ebd1ef1b3a1c74a258da70d5e1dec2e7906b121e23ac6e4c2c718f5371e24a8d6d092e360420590fa9b8b0dc463d46dd998236ac2858d788d371b0c2ec874d24e60f7490c861b0e9611b420382132a9e035c0d986dd0d0e1a6c35086589b8710348374dbf8e0229526d2c0910f49186639b86210c3251826c8c01316c928360238a0c9b1f089c98a4d6fa2fe328a354c0a90d5252ba6b5c6b923f1359e482916311fa145c2ae913b0dea26220d7c1af0479358e1bd838e9a631a749bc4d179fb2177c7b14d07991a004c6714cf79976004c6334cef8d860f7429d817908d933763988cdc99bf439c4584331866200b266ed4531abd0a7e47e829e995732ac653480f84a6032412747e9901e1fa266dc6290e59334e40d920e999703a46274cc18a2e026a65bc58709f932ae0748c5299371abc35b8b8498f31cc4acf92931abd31de939815c94a316745284c4384923f0a61ad5711b012d6e5ad837316dd090e3378242983f35949398d8e85230a5c1484c178aba235624a88d497f7125c1da855b09952fe606f812325112f962c6846491ab142c26244e3881a156c24b8691076a1dec2e781e71182433c450889f22c621cc46a8881120a10ec21a86b3099608141f980cb025e138a5e6c3b529ae25d25d3c77b058e427c8774ba188e610f406486d897371a2c2ab83b5081a230423890e097071cf46b54b818d5e1e4a5bad18f219636025b5c56b202d2d260708aaf82564f1a533c49729b929561c1923094a349cc6f195af0a75273e3838970939b0e0c8b548e3911209f2454c579286e238a396c731255a567a373cc830026336231cc22511f116160dd81e68487090c21d44e3915218e2254c2df2b3d108eacf828b88e241d20f3c8c1268a25d20b0c40727a50576655828b199605744628c9a82bb057465b842702c233742118cc1081a156c0f384a919a60ed48768cdf0af247dc82286ab0d5e438c1e394932ac6336a254c28b0f92332a0f3c28b0b1a332a0b0c15d196e12541458ccb0a1e1c640b084231982156c26283b519a61a7c394872d11ee057c0f3442385161584665416182ba0a2c665887d20ce12a466085850abe160c2118cdf083e0582254c87d1036057465b828b1996079e460857903cd08de0dd8975095222d42b88236895317242e3846f0a12))) (q (q (ReplayFast.packedGroup 6 0x1dc2b7856d13fa124453883b508e23e12755c757150600f401f8699141215bc8b689fc9bbb159c8494365846a0d924edd1791363276c6ee89b09bcf02eca0c94109bbb16848dc4ddb93a2004c4d44dd9849a24826ebc9a3002627263ab89c893471d5c4d149db80ea01cc91a834506f20e3a4d8c9b114622a7c00989da9b9306ec2ad83b51f0d282e50585751425371e38e89889b8b1a440dd94969b7b263c4bd857512ed2a4e54d861f152536c647783692b2536ae0dd8f8a9b4f0ed46db47578e521d5a6d1c22b0d4e4e3233ec04f00961a1433e82948c1b0354ab343f784260ff4306865287830fdc1e04d9d85d63aaa6c9c69126f5017602e806127d604520efc1df0225026604c8d818fae1fd40ce48cba2961f5c46580a29aeb0f943054d6d87d2182a6b3c71f2b19146e1f88479222a146a6acc083039506ae07381aa9a930b6c86b470f8d161c3a3f7c53909c21fba692c0c7277d345633a87030f0129fe09280e714fd2ca63f08b2899c310149a94ccf8b4e17aa645c51b1982147263dc8f70eb1317e3489340986b02240504c258b7e14b2609c4cf11d92ebe067819a97470934948429d826203340ed829c966b1abc3598b348c43188430f813696eb06ec5754b3ba2a22ca63f981989533004c6ab48d79b66235c6134a978cea4e5a31ac63517a529be6ab81dd18b529ae6268cf51a52004c6504a6391de56141ce49d98e3a359a4e5c21303dd0a8610380cd054126fe59f8621167126ee6ab86211ab926de10181a292130b0c42c48f388e22caa46bc1bb1679234e161871f044a06ec247918b05dd232e004944491931ffc08748ad9ab635743148d52903b04ac0cc47ff8136352a3e6c40521e91d2604d810e8e1b3d4c82a85b520991bb62d985b120951b0639885750aae1c646608cd30dd91936660875c8c97192c32680848c8f1c0438285ec8b37191c4e3859b00a2012c360872308ca17043c086c78ce64f3a360c9d913761b0432389c70b360144025850908ca461c36385c113a626dc8f789a113951b1e24084648c8f168c2cd805100961c344ee86470d8e168c0348051009601bc3a4470d8b4601ac037870d0a591d2624884648e1b166c38687cd137e158c3a447cd8b361c343e685750ade166c82c47cd8aaa1d244df855713751d2625193728e1b26dc386855d13751c364db859b009a14243a489bf0aea1f3445688ab02be419c8c8870d092614ec0ae47cd80a2012ca8f85b68e93168c2cd806b00a2013403784a327f91b1e363841508d9191e035806f11ae14d22cdc59b0b1a17ce037806b0a59166e32389d30be6272c2b885090b36277463c89d90e461d248cf89b68c8f17cc4e58647136e1d262c6857100d601bc284852d1376164486789be8c8f1af4028804b082a416a2f9c01f00de1d243e689d30c8e17cc53183be8f9b47bc3a4869f0e5216342b8806b003e01bc29689bb0b22166c4df89dd0d5e15bc4db83bf21b60d5c39c863f02b91d262c6806b00de14d2360c7310e6627740ae86c10e9220323aac6bd0cee114c37146c987f6101423146bf807a4f0232ec7330ea917b602680510a0d165e04487cc8aa701449fa4237948e0e3209bc1371b26555411b449f8e3a15744594237846e04dc2cc8d92846f127c6de82371aea15dc2d1850524f2415a24fc1371b26054c09b8d930aa604dc2cb8d92826f08dc3648dbd0aea04dc6ac856f1a4a23040f489130bda1afc3648dbd046e15d409b8d590ade349446081e91226127a09bc6c90efa47bc6d885cf026e2cec9718d59184a125c40e82370d9247bc6d8813716764b8c9558d591b7a15d42f6865d19c22e0c64541378d9208dc6de85750ffe338409b8dbd093f226c64541378ffe338411b86c91b7a15d454c8a97122224340af8839184a502c6928559081a46ec09b85451aea127c5d74839921a422c487882b122220548b18693044a0b0c1b4871f037623bc877824f05de203c17a85e707de082486a47ff846e1b246de85750efa19748f78db10b9e1ffc6128d59092e17b440ec90d1916492419247ff8ffe2ebc3648dbd0cba08dc2ba940b1a4a322c2ac924920ed1ffe91a823523de36c411f8c2503760de48f786c91b7a197411b937f06be073c3838f7d233e156469246c9a352356411b86c91a4a45fc6ba9279219e42a46d846c9846e15cc8bf8d748d7f1974670458b8b16495a11bc10f0ada15846c988c50a3250148f788fb1a4a1a246ac87211b622cec206855b092e0ed411b469b8d66089434a90708437086c15e466b8d4e08bc94687808cbb50cc5d78377191517b63d58c8a8913446448488f2887b2114155438986d250121aac7390f290cc62b3840e821f043c5448d80821f043c442887503d235241988da726d6304c3908389235242a468a8d9d296e1a441aa43898662369c2aa944a86ab050c533433186aa36ac3578d49071235b408781e90662333c2448d15081a2304a5b868d0ae210f40a184291746089c1ba907120d6368c488874d07ba1b0c30d94c50d364b3414b829925ce2ca2244c48906aa36ac6a48497071235b41988ccf233e502c2b7870518260da45949233174617b46eb873914a2368a244c331199e1974113822509122e8a32ec331199e0d546d586af26be31ea2ecc49724210c0e2ec874d07ba1b0c29d87130c364c1c181443d86aa) (ReplayFast.packedGroup 6 0x1a2c3148f6126aa38547e482e71bb11a0617289a8870b0b944d482972966247c14c892486cb01d417280770eae1d3c32c873100f2247c01d803d02ea0d9414b829929660e1449389210e2e18a41ba894f28da0b9c1748e9a82eb1cc43ab82e5123e00ec01c8a7913a2260c2e7871706ea0b0c340890d211643c4512814328f605d42b38a5286cb01e44d1807505ca01dc3ab874f0cb21cc448f86b700761c5c345862928ca1b549aa837511c225b443189970bc501e6172891f0d6e00ec01e8a1506ca0c1419380790e62257c4d489a3124a1c5c345862905324d524afc2e5123e0ddc07489d1124e562c4e4407980760d9450a9179123e1adc01c8941135e275c111807911f125261268fca9267252401c803d23490b96172893326d24dac4abc07300ea25564ab834512a9255e01d803d05ce0ba474e4955807600f47b682ed1d4924ce172936b123e24cc01c803d12aa25b44b5837706f651da4aad36b26d2261c074896a929f0b0c95b4949807a3de2172d36b126601cc01d803d007e01dc3ab93692216377c7bc8ead20121c5417281bb12e60ed425f896f2026231429a42e58ef625f453e8a1b05d60b9439884bf09724a9a49ac717007a38647ad85df0eb524ce01c803d11ca4da44a08731070a173c9b589210d321deca25855507ae226c48789311266125c2dd8de51981247e48f872b005e00ec01e8c851292253c074917912c9247e017891f12c6442ca25872312ae00bc4b2875712be01cc01f8077235215b44aa853519820ed4820491f805e255c0178947005e1d5c4af868b0d5e1b3438f803b007200f403a807712ee247c1318297132a259432c89350e6218a49aa899785ce36724cac7231b1925de017875712be00f401f81bb1f160ed48d48954926b00bc3ab895f0d161b3438f85cf0ef600ec01e803f00ea01dc4b286590e6218a499185e31d363e2445a84b92679226e017891f2246249241cc22f27191146205845086cb1cac8bb41f185823aaa0aac73d02a900bea1981f113920d948bc896d1b46249c0dd802f007a00fc8d4916d136907c60f88da3124a07c41b291790e4647148d490930ace00bc4d889a312d626744ca8999037615d40f341f186ca368c0f8883926d224f241cc89b107200bc1b2803d007e1c8c3c1910b0d4a260c4f7891986d206ec1da8f6e91370d943ab8723221629e20f8cda3005e0d940f883850e461e0c352892d076a429c49686cd00e200fc03b8935092211c481f41f1907226c41b287230f061e1435282650eae08944d88373005e1dec488890d21160e744be896f0d9e07c241cd17906c90e163ab8936855b11bc1e841f18ace25da0aac225174d00be0178757143500be01790a706c900be4d88997055a24641b2874f136200bc0aa8a05126220e48bc897282ab24448b1801700ea26e411a8385282207c41b2874500e601dc6d1923502aa24c44b9852d11de128e30e87230ee10ab639e84a3113644ac4dc82ad1449128e5098571141615dc501841f0946423c0b18cef1372288c1b99118855b0ab4875436593c20d946d1892d007600e42b7817693c30d944f0875714fa27a43ab8a1b0d4a375c11a8379226d27864d8878b13ea38744f08c430ae2336c4b784ab118a36f266dc71713621cc43498757007600e401e807500ee4dac1828ddb0cb20c9c357862926464d5412382491c49310e4d889f51c3a278438b803b007a310c462896f060a336c6ed4c43936201cc01e80770a6a330463c8ddb18863e3a6edd36b246a376a4f0c717007600f44f089730e564dac2c983050ad228945058cdb864e336a70ec9f51c3a3e7c4cb4e1d9c5e06ec16d89f500e601d41a28e1c9c5f15b47c34e1d80e600ec01e80770a6a330474c8f7105d23da2621c1bb12e626c4039803900ee14d46608c7913060ab471c82491fc927d64fa940b130e06eca05898718860da44eb919f0e0e4852621ca2b00e600ec01e803f00ee3dbc74a84bf09863dc47b9856d0a690d964d88071007600e401e803f00ee109c7d18365076a368c7198941135e3a5c395923526d6275c09b830506e6310c8e28749092211c4717824d1f09310e01c803d007e3dbc7fc8e1d0716310a74bc3b500e600ec01e803f00ea0d1474b89869c67368c7d183b500e600ec01e803f00ea38cc4928013124e48d41a2892106563a847c08f669c673e8c1da89b100e600ec01e803f00ea3d7c719834512d63a5e0dd8f671d2e0ba47b74e33876a1d5c01c803f00ea01dc9b586591c6626a27afcfa3076a1d5c4d88039007e01d403b80131ebe48d49b589d10cb238ce35786291c653d7e7d18013076a1d5c4d88073007200fc03a8077068a3e9c4b6837921be1c1c885865913063d7c3578e33a93638cc12590069f4f00f401f832b1f4d0d967d18757136201cc038807500ee29f46eb837921be1c1c88591c506ca29e43a48cc1149615742ba84229f4f06ec7b34e19807200f401f8f671c3209247de4fa3936228ac4cb80e9137248d44b98f9f936203a44dc87571436368c498921528b61c1c8858a249f0f00ec01c81769f030bb47f64f5f92fa18a44c14e3b807200fc71d9047085e4142308c6111b6d3d5e37a912a9d6315d4acf4eab8b9e45524edc24b1ebd26c64d890af1362276c5188da312861d5c541898f03763aac8498a9b0eae2a0c038803d007e)) (q (ReplayFast.packedGroup 6 0x1cac31848b38e3a22ca49bc55b23651cce38b934c84a31a3c128457d8e6615f21a7c739069d24d63be90f292671c6ca2a48378d5a440a39fc73f106d176e2ed90ba899b330426642af8e3e0aba498c71726b524b638f8a3e924f1c6c99b49258e3648a2367c77d0d9d248638b9322923f1cc4a36490b8e365162008c1290021236e1d092ce917f511c2d691529137037c08143c5819e35d21b1c42f0c0d073e09180df09c2129c921402586c6400c85491a9039e3e0ca3b82471fa2529c0128021078a409444d8bcb17860ed45e2489b85ce0bb47f995091d65073e0e881cf00f608540118fd1015628e21b1d00321524dfc6b981cf28ee05a41b083630e0e19e43c1483bab3e46547ba48398aae28d20cac72300d60144026806f0e021c140ca48178ce619dc23347d38986037c09192ec8f3304cc098875c8dff23049a289048dcb453c64546c5802e42920b0c01702c114f627093be8a0f125c39e86af06e651ec37f9349121a45143ca853d06b5129e3e9886b015e00341e543bb87320f8c1dd43a5827e043439592fd080214c49f0876727f20e9417c41eb827e100429a852d0eda1d9c3b793ef05f24bf425293f8823b005c365874d07ba186c3a580b903d6446c253811d0a0d181e06393da89bf0fac1f99038887b1cd42898d5e876709cc1388fa48573398c72e826f1cdd04b623891bb0ae6206c4558b9c816b354c0dd871f0d260b6c11f8a33058608941b480b511de36c4ac682af116a22fc0968207108a205c1ac880f04a6038496287bb0fb60f843e393db084e0ecc1e382ab9ede4cec80340b58c3a0da46a981bb05b608fc05a88ad13761a6435c86e5057207447bc40b58c3a0da411282c30efe354c0dd86930e46316c05a843d0e5e1d1c3a28d351aae187c6ad8a6117120aac1b88a6f0d6a212c424912d118e3aac26f8606887b0b0c3bf871f0b9e2a5c48587710e26211424982ab10b22e2439f87411aae34d436284eb0c2502d662d83690586354c0dd86930e1602d4485843d171102d600b861d06d208941a38d5303761a4c16d870b057e1c1c5308d5b115a187c6ab890b0ee61dc436286150c2621141a183fb03d60e741ac90b705b20dbc0a180b501ea06322f6c0170e161c442f6835300591d5e01a928087bf33043a4850b19710e16094811486171c8c30e861f0ee21d140ae40779ca23c541388f1a80eb005c06e90a321121dca039c017009a4572038c0c5016500fe279805b00520f7a01ec317272100ee81a82751f7100e63a18798805f0e740dd88451215005e01d803d002e45bc038801726d200bc03a87230f061a9c15e883b128e248441c8038802f005c01f872b061649a43858384807f20ec717875700e600fc03b897d12f6261c29a89730a2e41041da91a912dd20ee039803d00ea0b6c41d889b11b63de417583451fe1236e41d82db12ad226e41d82db00e600ec03a89551d5920ee15d8016870b19cc41d4039807200f434042e58e3e498203cc73513c9005e00b8079235227f203cc0171136263c1c28a9f0eae2a0c01e803f084e236c54d8079128606ec1728f8a91b7109c717875700e201d403b86cd0c5219642488e3a9137005c1c28a9f1c5e1d5c541807100ea01dc9b5940b0cb2124454d89fd0c5238ea1c2c0171462005c1c28ddd14b90e1600b838523b627f21c2c497002e38bc53885570eae2a0c38e87230d220ed420683852322226c30e89890b524d0244dc0171c5e29c42ab840d0eae2a0c391838511b6290c3a383b50d22125c38e92730ee214244c484c51526220c34c86bd10e64d421c2c3b5092e155c38e80171142227c8b18881120a305c262861d1486142493643658d321aec37242e5802e27f41da8a3082eb156caa04079856a52ca00bc75705ca247c35b817506ca1a9c4ca94b3271a04dc53e8297045e1a2c4eb8375002e2a3c30f93172231005e1b2899502ea01e44c386a7271a08bc4eb8a2b0586247c1ba875714fa1c7c2e782e5026e1a2c33f822129660a5c35b877b002e43a4488890f298a23ac3a684951479005e1b2899502ea1a9c9c6867f005e005c397873b23f20f7451e436582ea01e4172891f06ca24944a083850e4600fc3c1892720110e164988175124a2504391891f05ca01e41b2893d0d160e1441c86b7007600e401f82ed0f0637f475b86a50bbe24b444d842f220d24c60ba892512821c8c48f82e500f20d9401e803f1f161e0c493c6a5125a0ed44984925923e0b9403c838510720d940dd89329073260c14c8920870b0b9403c8071005e01d415e8039007a0e1449086819ec6252470b438580e20b940178075057a00ec01e8f631d3e0bb47e5436580e200bc03a82bd0eae00f453c893712fa0a647b189271f9505d603c875705ca247c017807300e200e401e80750e9e0d941a28175057a0e1453c893712fa0a641958fbb1eb60934706438585ca247c38b83850d020a64a2c89208d0301d4039874f068a00e401e8983127a06ec1958f650496380a1c2c07105ca00bc03a82bd123e448c48788b900e61d3c1a283770e6251944c1893d065624d20bac36501d2247c1bb80790d4e52cc9c68297045e05d4a3289c886cb0d941c286a710710e161c2807505ca01dc3ab874f0cb21cc403c891f0d6e00bc03882bd0d0224944d14927807600e412682ed1bed249601c803d0e2e) (q (ReplayFast.packedGroup 6 0x26ea501ca0314172ff462d4a03908e09e45fe856d190606ec64787210aaa33044d9856f189926ce1da91b512e9211e13c8bfd167e211c2b68b2a908f2ff456c8bfd16661cdc16085a302b22c843be8b0d092e330424f856f15f909e65fe8279166605645fe8b210efa173c59f944b167a18a4586849712f62b62335c77d218109e6a25815917fa19ac6c58db31b6a09e468f8659028635cc6a98379296e156c5d58c83113e0a64160832b0e6e17646ea838b1b991e1e347877d04461ac414c86d911be057c536906e8cd72ff40dd8659028619ac42387871aba1a944a38d28908f19ac32c81430376512c5fe88470f0e356c35289471a4d211e31488ef116a1df434981bb0b9e512c5fe8d730f0e0de43528847092e249c4a38c4c908f1df467a8b8928be48da335d44b02b22ff46ca8d970c5223bc8b188fd256631ca32cc37b108d05665fe8a0305b605641d3856721265104322866b00de01b4035894523322a1454e8aa3136619641a281bb0c520cac7b545ed8e160b5416b895f0bd9280e5fe8159074e4a0c4c949fda622118a4fac6af08e21a242978911119a469436c49efa9422442211c55d084527b604092268db71a3423886da93d70b0c75549e9a556306c3908d5093c71acc3578bac8c6b18d41b98377168512be11584ae93c3302c5a38377176d275e06f939292df04a41f384dd1915068618b81a1229a25ba4eac1290a3a456c1c249d18e6215d43c647998ace488223dc0cf0eba1d643cc847a8cc3199433094c89393039c0a545d78bae1c9438949b98f2215d490349ab8f2215d4a9f41df8e4636b2058c6ff24ee433a005c1fb001e1f4405880090016077a4c2c13f27b9259e1ba92848f571cf43c881e90aea1dec2ab84970a8219943348795064a24323c8c57512261e442ba89130f561e4a4b0c7250ee51eae4b085a30aea244c1aa8b810f161eac989927b026e1d14355880d0e761cf44b349618aea244c5c087ab0d6e1cf45ac47ab8d32138c3c340758e46190c8c0936f101a455c3b88405028201d2271c7ab09c615d44898b8126d225844c249a79c5609347bf4985995a315c39e87952866326a4b0c7ab0aea244c5c09369132a1c8c271878321521a944b08cf11612353c2068369056e2fbc64d833f130125862ba891317021eac9b484e3109a2654584931f18ad1eae2718575122631643c844e38aea244c271927b26d21eac2718575122649ec3c887930aaa125c37786650a82227c44094e70e5e2e042b7899b12c1138e2ba891309c61e424c0c37f071d138e489873d0dde15d493d8b81026e1c8c4d589a721521e0c63f86a518921e4c33384e292c3199c35b896092cf04746314961a6d250f44b38b7909c62ea23d5c57506aa1eac64343558d660d524afc3c1275a548427e493f8d7a1b8e34c86e28693145c1a4493ba0c64f2a48ec0970155246e23184072621221e2038490838f475411782cf24b61a8c0e394a4905f0a64a4744178efa278a1d5c41707551b1618d8a7e877b1a8434390bf04760ef401645f5806200dc2ad840d0d1a17d44da443b8e3a4c621c9c43b0725179606c82bc8abf16348ee855f0b95160e07794868abf121c362443ba14e10ec46289f28877429c3e48a7b123a00cc2c18a590abe103c47d8985127e0e9c32289d50c420e2421d45838f9229ec0188035129228a221dc2c312bd0e4e21d8a4f006200dc2b39093289651045468a8714ee3dd445e887507262a442c191a914ca27b4510855d08e210da1c9c43b149e159ca258a87006e510453b9093151a3dd443188e1116a419c345862912360e9c0ae80350e621abc30789210daa0dd419382970726258221dc43b1442155c2ad8a65118a27b221dca211392260449d8a770e3e173c21d89ed0ade1a944dc815d05861df401a80370066125ca73888310fa221c8b18859105e1794179875114122a3249dc43b23da27b221dc9c9130200c401b840d127610ec438888113a2275c3908a2093af539c51049d1892e288249dc6910d2a29dc49d87291b1926e64e489d1045e00c401b8033137227b4054856f23da37e471893a5202927460188037127627244c08a21092e1c84a73888322c621cc6db8a770e52467c4f6840d0d2a10ea4e4d40b13da26e60188035215229dc4a48a20936b125ca7349b185ea462c12949afa71e0bb440487cd8fb6226a00bc0170f99192e00b864a8aa7005c2a94853802e214a4d4c0172a55055e00b815686cf005c1b343a7802e0e9a169c01705a5268e00b90888f53005c3d4499d802e428a4ccc017250d265e00b91bc931f005c8d0441b802e106a4c4c017216d261e00b90b2805b005c0164085802e02124c1ce2704923de24becb5b06ee0dd461c497b9ba6249c47a49778b9e1c7c16088e892e7005c202914692df049c08946c18b461b024b6c6931aa905d638e817484a31ac412843c580920f122ecc77d0bb1232e06388ca92d7031c667465f806a2832121c65f0485259604d8caa92c71abc50c48a98e7622a24afc6931acd07aea2181ea823b167408e412d8ab204b24abc2251b61234e1b488d292ab1c745fd494f8d2227aa4a4c691179924b61b4892c928f1a44a4b489b8246226a4a1c3e327cd00fe1fd803e8c1b0a0c306494181824e6a1a9c4a506a524f6395931a86131cac18447038e061c1438082f88c63) (ReplayFast.packedGroup 6 0x2d441bc8f82908f1cf4190482782b232848578b5e8313211c0c48159104e249415d8ca0927314248b1830b11dd24964ca82db0d8624943a2872305860da41ce884513be0aec68f48278312211c49c82c3104d24e60ac9369194232740ae90af16be0a641118939185620dc64c48278312211c9b4872306d20e7442289991a4634843a1868f104e24e468c499983124da44cc82bb1a4d266642381890576266430f8a6292731c8c49c4189908e4da44ca89a905860da41ce88450312344c34789bb223234424ddc2db0e461d143618827124a343a0c4c39d108a0da4161878b05b64da44ca87231bba26ec684857506aa06243a286c3124a346c4efc693104d24963a2892493770da43578b2513bd26a66ee89a926d226ec39e89df989231042ba8b80937726a49b490e91a1231243d58cf093531c8c13c8c96933342a468f49398d3e1e0a492c63f13bd211e4ca884715e523ce57e90af1551211e4ca936915f2211c15d8afc908f167c5c08aef0aea555457846118586298c1ce861d109621243bb916310560c9c308481987c64eea3c4c08300fe14b23c3c5df07de4a6a33fcc2b05822f0a30ccbc7058230ba2c0cbc5058230b22afcc3b05822f4a291cad906e22aca11ac37506e62a920eec1f503ba0dec57241dd83ea0dbc0ee8b3315aa03a45988723233e08d457a8b23160a26ac5448b1884731e440f48b8c846b077459980e9214e2cc20facb05046a07745998ad50e7a4da459786af214e46a46ee81f5164508d60ee8b3315aa2cc40748ae5046a2c8c11c8b19160a125c36085810a4508e65988ad503ba2ccc0748ae5127208e2291c32b158508d65988ad503ba2ccc074823515c9134e3a3837d8a46157c3ba435f867e0e3a0facb1905522bd20eec5a115aa07748768b3083bb07741be8ae500262c120eec74f23722ac43cb8b2d03ba2cbc32786252b423ee4463922b03ea430c47e81b51ba60c1c56142398b320d9a11bc61f11dd08be39a9101117249ac30184d30eb105660ac822f1415056611b822f02b22ff41af8c730472323a1afc2cf212a4a0c0b3840e8473125c1178237246a2ff49b58c8d0e56467c8e28c4d11e6026c66085590d1a04b4a88857d18ce320c644869f047108de117823717fa2f0211dc1cb06760a92117c22f0a7e2314854823717fa2f8c60e8bf3046a0de45a6835f04760ef66f28c2686bf050c2b6865884771ac434885cf02b22ff411b8c0b292224d46148223132a2b2211ac56d1ae508be11b815917fa0dec9bf881906be0ef43d88c0b182a1df4206855907b2309c3468471025a2ffc11a870b045e448211ad215243e0d845a68ac902861e1a117c2210cfe08bc11a823b15922d344d482990d62308ca0386d887b3273c88543bd884e0dec0ac8bfd077a48d4167936b0f1248ec90d81df0aaa050c59f8d97124a04dc4238bb0877b08dc5fe86f518510d7e11b8bfd06be1ec461491db17c50d7e3d887370e9e0dec40c937f046e05645fe8c0b132630545f1877d17e64a6424b8cc1077a30744cc921506be2d3411d89bb0c3200b46138c2322161c041ec8d6a933305645fe823718161df438382bf22160d2c61343bd82b22ff411b8c0b17e6155c24b837b10324dfc4c9841b0d4a1df454b872913320ef461190f90ba20afc1c049bb8c52357c345834b11fa0afc466921f105e2b224ccc99308362a5c39486c307791ec61bd85808eb736d45cd8d5c8c9b1c6432644c98e2e218c45c85e30eb606dc26445db8f6246aa11cc6c32a9e445c939802b047206b432085db0bf52496087813708e234a2479cc8d189a11c463e48ad967a23cc57e4847881a1e1a3afc32b0e6e1d7211bd0a9046e1bd639182798f0619e489042118e8a458c86e88ef247209e410882130ee509e60e981ed11b20dbc9bf423797fa1bd46a982370d4e14645fe86f52352347c6da8237150a1a9c1178d9f04f225c46d982d505ae11c4346857d133236ba37ac2370dea46a45fe8d2917fa05646cb840d0d4e08bc6ae855b234e2284a5b8143212d1bd62e782370d4e05645fe8519119209e48d486f50ebe343467a8d270efa125c314897a8ebf1cdc160871f0b9e1a9c117875f1b2a356c3be840d0ab2125c8d3885a8ebf1a4439b832b0c524acc490847111fa06dc46695191db91bd66398c5b191a313424b8cc10aae544213cc22f28960ad484b81691b7108de0ac8bfd04f2211c11b8d8b1b2e06ec5fe81591b161c7c2aa856d0ade360c6a08d0d0a2e25d44d991630dea23f4639871f20f108de42382790aaa2ff450182c1046e36d438d832b0e6e15b42b78d9f1aa6347c28b869512e21c1c16a910b1b6611c4096875d0afa35c447b8daf0ebe4874aa742378e3e173c501877d04f208dc24b856d115a330419587372b5522b613c85550e3e211c0dd8693046e2ff42b688c90d0a15bc6944685892e10341da897503ce26cc45e85a90bdb21d421a423794062ff46ae8737108e1c7c2e782c10efa08dc492892710b6227c45a89bb11de34d430e88ad127e120c2458cf52376352a11bc84717fa280c6ae832b03761c7c16082790aaa0b6c24e8d35137620b445088fd05e603f42b782372566356c34c837b226d08de67a840d047617b42a2814306f605b4a538237015517b611d86850ae217b44b84a0397fa280c24b8c5a9377458c477861d24e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x269c7ff42b385661eb2182c6af0e7a32d2159c2b3048e093470942b393b6381a14acb171af632f4147c3690c2108ee97c904e842b19e4339828f07160a520abc7230f0619dc33990a926d226543ba87770e8a0e54159835f07fa101c526410ba8ae15145f3409d867e1c8c3c186790cee19cc854878526d215b449e8215060e4c9418282d1248a47848ab8167021605ac2968395138a0874159924f02ae261c06a809c842b0cfc39187850ada42a49b489950c7e0c240858395042a455c3bb87470a5a26041af4215a1522654391833f0c7e08ec0158395042a430c49e8ddd0f0619d433993690ca64c3420484ad09d6493a329c33f0e462654854863f06120e54085823b003a267401582150f0619dc3399369249649349f18653149a0d7a39cc71d0bc518fe38582d11bd2455a2efc74113c90b9617288bb1b6d16160dd8ad08a4709342ef81dc87ab221c4b9877086bf01f404182bc86470dcc5a942498492387a178c46908da388cac842a581760f520efc36f215226540ef835f04f1077e6ee87230f0a15b43c1867306de00e433c90a9233e4da489082f103be0a9c61d41df85e226549b48723233e42a43c186890ce60dbc01c87850ada0d7c1918327054a19e48908391052e148c6ee858503be2edc5dc8bb317362eea0efc99526d242a4391878506de0d7c191832707220a5c1788585233e1e0c3448673007215b415286792242148c6ee81df03ba31ac6418c4506d2103446086af1142377c6be41df932a234c0ef8ad317362b422c2cc7f177a234c56b42f1932a4da4391919f21521e0c344867306de00e43c2856d06be0c8c19382a50cf244841c882970a4607d41b982f11b662cf44698c2685e30dbc391878506be0a944ca9369233e42a43c186890ce600e42b68323064e19e48908391052e148c0fa82c706e637742aa82370b0a0bc46cf88d31655161639187830ce60dbc01c90a9233e077c4698d1e85e31c84238858503ba362c1128369092e23044278903113e050c04f882b05e205b22c2cb9b11a62c8211bcc15183a302c5cd8be283eb1c8c3c18679224237743c2856d0d121554854919f26d2265430a81f517922f2c5e18b9b178d07d639187830cf244846ee87850ada19cc01c85552152467c4ca82c1046e16140fa8ae317362b822c2c63f197a1614664463f8c7e1ce211bc23719411ce61608721197e336424b873d2b3118fe0dd8b9b12ea331c45a90670a5d185666a8cc324de33345738bcf193a06ec34245238a4618d41b98615195918d65f98b0d016a32c230ac6af06e61cf46538c91225611c44f74523985a315456788d317690a961b782a50e461e142b687830cee467c9b485710a46388c24883f90e9517862b886770ce61b221bcc74706f1148e39187830cee0a942b888b0897316b42d5904a86f3426c3b8432386de0e3a153c52318610a9639187830cf20dbc1af91210e461e0c339836f00721e142b68323132a4da48cf90a91bba0a9415384b90c2a17841bc461586d208d225cc635177a27845dd8bb5176612e45e045e18bc233645ba8bd28bc312c429183770c6a06ec5b44523985630bc61b8c2d186612e62ba8b9a89632a9c1bb8aca846b08d429143798e4626549b4919f21520a941b7838f06820af406c807d078e03547118e091f1a396c9e68f8a854f0dbc1c78341057a01f471180d901aa0f1c15343238646334463e837117490c8e1918b6706ee30c2191c37506e62d5a153d00f1c4e39ac9e69008854b0dbc1c8428d96822a941b48b4e84f307441a082a4846f0b6c0c481df06de2654391823706d20dd41b9878321522d443398679188a08448c24237846e1bd461542378e7a4da439187852152155437a8c9d192e325464c86af0aea1c7c9298497192108469c281d1054e0a320efc9950e46077c13c8ada83bf2654566837306e223ca0c4c9950312243484581df073a08448548af4842326540c4890d2116077c1ce8acd15e61c8c3c2871f0b9e422c1ce82c3132a159c5788aed28f61eac3a08afd22fe2bba0efc1891222077c15f82c1064630ac8b193690e4648543c190a918922d443398c45042208dc6234323932a2b320efc1891222231c4879369132a077c5798af915b605643bd90a9159a077439e871f1d560c8c3858745242a2bdca288aa8864705644ca8acd0e7a1c8c3c186890ce642a49b48af903ba1abc48788351222233446391631ac60c9c191884703a612c430a8af70c3e514481a8379155112c60ee892b15f224bc30e92dd0bc21b54369839b03f6034423a84b9096204a48f944b986f640c20efc63f05b626540ef815d05e70dec01241df831218fc0ef891121ba458c16d8995046e0bcc8548c4529de00941bc8b7685e7062448891630c7e077c11b90a91931077e4869369193a34840ac87390ef642a46248d1b12ee0bcc38581de85e724448b190a91a3623bc30e8db703761c7c487882b22ae0c9c17984b919e118fe0c4890f106a24448b193690e461d1431f8827193a346c0ac88ef0f06312430e867322ae185419381d3108d18fe3a287230d3e18fc18a48278d1e1d140c4891105b626543918827193205643578783004a19cc1bc8b770532088ca6248278e8a06244878835122243748b182db132a1c8c0dd88ef0c3a1e0c8ab8673064e0d0430a81d103a6236441388471856) (ReplayFast.packedGroup 6 0x19cc2b891bf18161abc8908bc70c722eda01cc7230f0a0094854919f2a4214240a1809d03be1e0c339899501f200e42b891bf0ada09e40c480fb0362055458b41b183be1c8c8cf87850ada06243c186890cf2155485489950af206c43a381b51606350c8908215194d06d639094b7092e227c4528881228a13141da81dd073a448466441b19a5a35a46e28b1082af056431a41559a6e0b646bd4039932a42a4012850901f21c8c3c2856d03be467c0c481570f0619cc33c809d04f205a40a193692242055419382b3030600e41c880fb052e06c465e944f1af506c618288d3219e329a0abc1dd162e433c58141558e461e0c4ca87850ce6467c2b6867726d20e3c4c0839502fe060c1af92f508d103e604e90a9132a03e40fa8155068207420aac0f9013a42a44ca81f522be0e5207cc5a3004a1c8c3c19369132a178407c87470ece42142968981072a01fc15e40f98e461e0c33a80f902ae15dc2ba85a3004a17840da81df233e062485487852a42050c04e86890cf219dc339855526d22654890829502aa1c4c0d8828f054e329457082d9876a36aa153c02f16020ed4812837f155a1714568428f83ba32fc6358d8706d229220aac5a30a12124c0aa8d6109d627f20aac28f02a90a56161861882ab1c7c2e78ca518a22c041b48154851f1c7c3bd849f13661cf42c24215858600be1b4802e83eb06d480d87230f0a06d401281672152467ca90899502d24da47c982e705da3a8c6fd8eb525ba148c75d41b58dea00940da876703060e3a0dac7230b46467c01287830cee19d4339936901f206d42788713210a12b40c18181003e0ea41c7839108ce0d041a183d4836b1c8c3c285a3233e15c40ab81df031242a40129521132a05a40a1809d0f061a242aa9369030606040d882d9071e0e4400e81b506820d0c10a89731c360a3c0ee85cf03ea0a545808aab081a1bf214ac9ab076a2c74238901e83eb1c8c8cf809d21524da44ca8add03ea0a9a147c1df28ed055e2d181430e461e0c33987ad01f705640ef8723233e062404e90a9132a18d432980fb06d208941ce884b22c60b0c4278da71b1503ee66c8dc5198d009685380fb0ae2055c4ca87230f0a05a40ef90a9004a0d5414a8b011a720a3c37a8ca4852b077c8538723233e26543c2816902ae03ec2b8802506aa06240a187830d1219cc8549369052a1bd43d6852f03060ff458e8d87289e330a1fec47107f914be0ef90a90c7e194a1fec57117021abc48888cd0db20a5c0c18390852b077c391919f031242a49b48995162e31a46bd8d7f052a0ed40ac8db70d5e1cf445a90670f290d56854809d132a0d040e887230f06467c9b48abf18022f645db8c0717ce08dc23886890a5e27d435789111306528211bd0a9013a4da460387230f0619cc8cf87ad046d009685380fb0ae2050c04e90a926d2265401281dd07ee0d545608abb17362b121aac7230f0a15541fb840d0a8a07a444f8995215207742e781df06aa1e445698b0305821cf42ec43558e461e0c33987ad0ca5009685387230f0a467c07d8571028602740ef87830cf215548549369132a1e3c2068545114a07a48a283fd0c3a1dc43a18745030644841aa839d00490d564238355046e309a1aac9130f220d5460748478c6a1e445f443fd8e461e142aa878f081a1514450916303d202740ef90a926d20ff43c8830511de1bfc5f4430598ea350c1828d9a87fb1c8c3c285550f1e10342a288a5228a22848b1809d03be1e0c33990a902b20ff4477839d106b33643d6c38300710ff63d683fd17a62f145e5874301611eb65dd86ff17691e3e04e81df0e461e142aa919f03122f6c5d98bd5092e497c4dc88a502b245145e183fd844a1e3a1fbc09d03be1c8c8cf899503122ae2178c3791b52349c6d988d70d0903ee39191c5132a42a417881dd0b9e1c8c3c18673237e1e1404e815702ce050c33b919f26d203ec1fe86530f5a2c5c2bb8b0f0e8e0fdc27e47ad8ef615d45798b0315822b4c39094b7092e1cf4a4f4653932a42a40ee809d0e461e0c34487850aaa467c9b481590c6a22b457e8b21076a52dc20690e087fb265485481dd0e461e0c33991bf013a467c9b483fd02b218d45958b3d15fa2e6c59043fd83be1c8c3c186770ce61e142aa919f26d226541fe891b08c61dc498887470e8a0ffc59a87ad1152209c4dc8b1087fb02740ef87230f0a1554854919f26d226541e083f70f5a209c1fe89b90ca606245818b270e5e1abc65a4827893a125c57f4653932a42a40ee809d03be1c8c3c28555233e0ff432981888f5b3af45804653937202c458143fd958226e455f43f78e8e0f741e991de81f71c2407d877112360ff41fb83a923b2445c256448d82fe0e42243c48d090e0212308c6770ce6012c028846c85e3077c0ab90a9013a26541a081d10e461e140b482b30f0619cc8df814326d215b4178839102f60cfc30887ad0ca630042bc8bf68f5b15d42bb837b06fe32cc5c585c518b9194e1bd84f9052a0a3c2bc8d688c2302740ef90a90e46467c9b4899502b218d41bf83790c1a062431f861119a236a4a608ba48c7f362c1478cc68c2315cc65d8d7729822e42306cc15181615cc5ff43798e3a1c8460e433f8e8e13fc1bc877107ba4762178c7230f0619cc1a086790cee467c9b4899507160bc406a860d28220af2159c2b30716)) (q (ReplayFast.packedGroup 6 0x10ac05a869b1a7502c639187830d121e142aa90a9233e06c46528cbd076a25d423888bd10c621d444288e1086a10dc46a866519661d1c84c9139201100be0128723132a00bc8e28b16805f00bc4ca90a903ba4da40128b1d0072077c39187830d1219cc3c2855508e202c43d68b2081632e0407d89110a1223341e8861d0c3e1dc43a28b1a805f00944ca9369163a42a40ee803903be1c8c3c186890ce615c48df8b21214e2c5c2388577161e2b4439e90e9122223341e8861d0c3e29a2012c0250e461e0c33c911f0e461e0c33990a901f200bc41a80b103be042c1ce884d03d2212c439802f01f200e42068025013a1c8c3c186890cea19cc3c2855521524da44ca856d0f5a367c31a8db3237611c44608d71087215c43a3809f02da435c2c1833f0ef100be07c80b1021602740ef87230f061a2485489950b9e0554161839d005e212439787430bb218d20aac10b0e3e173c07c8039013a42a44ca81550322055c61685810bbe35ba0c8c723036a1e120aac0b1021606ec38f80f900721c8c3c186890ce61e142aa81e70d0a15c48df91c519a103e60588039081a1df4085809d03be1c8c3c186890f0a1554854919f26d226540aa819f0b9e1c7c0dd81b10d5e06440da8497076a25d44d98949116a14243d980f9061609147bb9339055506d62b68ca683631554656856d0c29067e05881550072077c39190a9195226ac8e28cc8832315d42388b8101f624e4488415583be042c1ce884d03d2212c11282c300721c8c3c186890cee19cc854919f26d205548e291630f1610343be81910e42125c460834f0af2369c2b891491b3249cc1ee891a8323350c6a386af070d05561ce9145122a21340f482c3135615d45c68b81245a353c3a3802e8163077c085803902aa06440cf82c3132a4da485481dd0b9e103439187830d121e142aa80b10ada1cf40d888c10a822c245818827225611c43a3891101f62334284920b07a106c644f81e90bb2138c58140b195ae2b3c35780b10e5e32d20cfc7230aea067c8e2899515a5067e2bc857502160b0c4ca90a903ba1c7c2e780250e461e0c3449369214e2c9c588877d160610a437b85068323055401c89950e4624a4565873d032215d42bc8ae309a62b7a0c8c99526d22b9c35781df196a2b720aac9952152077401c87230f0619cc0aa8aeb0e8646fc2b880b115b9055639187830ce64da44ca81550f5a2cf20aac0390216265485481dd0e3e0b0c15d81550b9e10343be80250e461e0c34487850aaa2c340c88ab3044e0e1c400888310ea299a0c8c99502160b0c85481dd0e3e173c01c809d0e461e0c33c867306fe2b641088191162a177c8e28b2a832300e44ca90a903ba2c341da810b013a077c391919f0e8e4264058838f1ff23dec2b8834305da06440868eae82ab26544a290a903ba173c3be86670d621ab45598b3915b22c3424b86cf10b61d0408e8b14821700e404e87230f0619cc4ca810b157e05543d68ac882ab4da404e8995158a077c357815515761cbc3a38cb50af22af20aac09d132a248c85481dd03be1c8c55d80b1135615e4560837d1579042e01287230f0619e488f8039215202740858c0317ce0ed438e85cf26d2301c391919f178e1dfc0aa8bb70e7a0b1c0cf90990e8e1d145fa8c05092a526421d419f833e027408580392152300c5f383b503be40920cfc155013a042c8548c0326d2077c39187830d1219cc1bf8bb70e7a301c3578bc7044a2d1c14c8837180a1d1487494c51221055604e810b17ce1c8c3c186730f0a302c8df85710ada08da085c0250e461e0c33c911f007202740ef87230f061a2433987850aaa42a48cf9369132a042c5f78c190ada30444d582f10e8646fc2b880b0821700e404e90a90e46042c0aa819f238a30320cfc09d0e46067c8e28be8833f173c112877d013a1c8c3c186890ce61e1438e86cf114223042b891bf0ada2ee460a8189858e141a0aac09d0e4647145e4410b807202740ef87230f0619cc854810b17962f144d58b9b17a615c48df410b807210343be809d03be42a4112810b0d5e26ac2ba8beb17020e1c488410b813a1c8c3c186732152042c3d68c1c82171c8c3c285a3007211c4206877d013a077c3c186890cee19cc2aa90a9132a042c0aa90af02ae264c1bf898117360e441a185710c1a265c1e9874a82ab2d345a291bf0ae22e6a085c5cf044a0a6435882b70ce21ecc43a867b11ba10d413b86d7076a074c30e861f17e652fc5f640f983a24cec1a08776807302740ef8723233e00e45ec91c5031100e63918039238a02740ef8723233e26540c483f701f20bcc5e140f98e46467c04e81df03122f6c8548bdd17aa2ecc38e8b82807302740ef87230f0619cc8cf90a703121eb45f140258e46471401c8143013a1c8c3c186890f0a1554854919f26d2265401280f915822f6c6088c0d02160aec60a410b8b9e1abc5f494b7076a251c49a88a110e6090a07cc0250072050c04e81df0e461e142aa919f01f215d43c889b903d2125c08540f980720274391919f26d20aec6138be302b2009401c809d0e461e0c33990a9132a050c3d68c1d0c6a2f4ca5b88a1033e1b3a012c039004a142404e81df0e461e0c33987850aaa467c9b48c0117b2301c23880f901f61eb460540fba0ea2e0207cc03926d202746038995157e1c8c0a187830cf2) (ReplayFast.packedGroup 6 0x443058f2b108227020d7c4dd0ba5025e3438097035d25263708394927b388495d8e6885430a841ab802100f924e67688f4709ba3d3a49ac77f13d524be28590ce92571abc7e6470d88e215740d8407d80fa0204376c10d131d1b7636e8d350a26142c6ae45af8b5e1c322d2c5a50dd9249679282471e211e1e10287868ddb3d4c82a85ab20b116be3768f510b5e3d322d2c5a51249177e06085de925304941ea49259eaa16c482b45a58b4a169c7a849239a0e356a48dc69d2239245607480131ab523ce64a80e9188123a64748d3f0ab233ca474c5570aba342a147c5750aae125c14747ad8f5a0fbc1f18e7a8543036c18541db8262076c15048dd9c8a09c476d48d78d7a11b2064c8d71e4a032470048d7819a031c70848d58c022692469c04b00a21192464ccd3115522fe16382c3176d22ee7658f3d1e763cfc3e98e92916f39c413782731cbd22c6087809b19d522b606b8670915345340fa48a58b5a066a42dd3cb1cc9214e47684a70fcd21263f987f50fc2452c95f81148bb3049407385d8908f039c51d482f8182066a2cbc0cf117d0e96a2183a48abf04ac2cb42b78aae0ada0aac1550abd01d634c80748d1f1a3c41741178246045a1e9c12b07a5091610c8244883b0ffc9ff41bf83f206fa1a9c41d06a520de3488a668607167418148358d1a2e821a5c7170695165e0638596904f4b3488b4815821e259446443b38806384473183b31e491f2e2ce84648f671f843f9881c811f023c4e447ad9cea0fa4739478f81be4eaa3bcc5b3175d1d9620487650a611dde06080cd1cc51dc645b85e28b0b161478482031e351d8e4be876319ca0dc4647476392fa2ec23b0c0e918d51d2e01990d48e871a2c34781dc8bf71c8c3c141c3838617ea397c0c70145106e20d81dc893316841c1925687870f0c96a89608807100c24c47258256049474646fd85fa4dc237bc1410a59185606080c71be9183626f81a30c2a183237acf2f1daa0c6c78c46ef836607b236bc6d71fd5100e06684028db304940988ee48da33bdc77086d11de11b5e7cd86011fbd03be3b980ef05f11b062d981a28d37081c89a46819fce3a7c2618fd88cfb345c7f54671880a12421d9c08907a90ae61d982b90ce23f3a127c225049d002e093800a8cf7025405546758b6653e2338c2751f2d002e18d800a80870114021461589be18540d14545810619c2191c3230a8a1ee2338c07f0a610df609d837c8ccf05041a243b387660ae2332c41528e1194609886508ca71c6c4748c7a8c7f1d84377876284c31a2c38b935d1abd096613082588c7304ac89a461587de0fa481b460da0920f8c81e40438092010a0f9c1f703e60c8a2f0c31714fd177e04783d489bf033c0cd87f70ff21ee41e284de8a8b01142a245d9965228ea2e9c1252aee06622c2c201040e3c2a2c0c5811fae0f8c7ee458187de0fa47e945458092011c76c452f885a343a107c04f041e0212281c4db097313747f4846188c23f7a11dc4b904750b9e30082e685e30bc4281452b819602fc73f452380664ca2256c4ad021d141e33e941a8963033c25844fd9c6a30d473f44f1a72a02840448e76816b012c05a4015802a02aa271cfe909b63b8219ac31b0669126624c8e4f017e37fa269c04b01a60212258c0c11cfd12b6312956a87830ffc1e04499818e03046f844678b663f821e0c0db07810fde09583f6887709cc059441b8c52187c59b404380863902201c0c3019237ba1fed53d0fe5045e06f811687ef04bc0918ece87ab2cec05743d3824a04cc74543c1802a50021d4c0491ad90e1e06b828a86fb03cc08f435781b612421aac6a30e4a0d5a1a7c7e1182614b21a4c3fb09e604ec299434386e60dd45aa43418f4e45449e542fb8e560bec389433f84b6529a191c323067e08240fd8f9c867f0c8c7ca81ff1f7d0c8e0fe820b040e3e62185c43f01550c1609d855285e7082ca7b42f182fa13f2173c4dd275211ac1e742838506083c0f642d9892e1b0215dc7491a8d0ade24b89b8856715d492c89d0855f1744312897a855718a453142a785860da44ab852b055d002e138800a839f0f940e742958d0246944c1428f8cc2494a145c3ff0921086e06c821a850b1a344668873086a174c36940758e8a01d213cc025021d09de920912284ab1df4238840d0db2237c0af849920dd005e02580168357039c1f881ab19822752122c5ef281e4ed211bc045052602bc00087a6846b04cc97f416181ae012c0a08160842b21b43e54211835a0a1402784030bde430c12a841b277107d606f8a3a83bf1c641a441b58376123c8b989748363142c2cf857720e9067e285859f0aee0a2a0c8c6cb149903e611a80f882af157475c415585860b1c5e0410b8106124207dc0fb0aea15dc58740fb964215cc58a40f989622baa06ac0b710a502d606a808481630dd4191409d915616e201cc2c10e7a494a012cddd004900be1e09559078d00969b48025215202746c38039214e35ec238802f0216077c39187830d1219cc37a8cbf073a212c86e88cd0162362c8578743172a31ac358829911b253bc36b81d324723612058c10b2152009404e86f526d22654147409da14e00bc012810b007202740ef87230f061a2433c90a926d2265438f81bb016a448405840b583760da4112839d042a212c3a1874522c620546db897504a6))) (q (q (ReplayFast.packedGroup 6 0xf4e0dd869304a50276669809c87672f9c5e38013176d0eae69d801318d901d635c807486cf07a43df43618e361d7a1afc77b0d6e088c888435da3de2f721abcd5b12c22c32191c5bb121d058e1bd8162860f1a2c3b842e78096014446b42378c4a08da06ac48701a9098e39d826283e31d040f842638e7a098a168c62903b90aae62e8d2b00263592153c2ab0c520dbc15342bb9b2e004c63942b99a7e03a462842618c520982152c50f13410a865f38a1516010a366738013187d00bea49802e84c71cc4632424b8d5a1894302860303a60f246f342498ec23622123c2c30ca508f66658d32847733fc0748c3e8367050c0d94237ab42182434742338c121b4a0f9c6c3291907be1bd83610e0e442a0f6c62911dd058e0b1842506cd078e8098ee909b6406a0e1c71d1b2506ce4b3908d11c906362af8e26829f1c143848772829b1d542504135821e12b49f840bf8c2a02fc72c40c3826a08ec061413584763d42085cc1b18122fc437f8be081f3120c35e93c90ed5032606e86e1110d030e7aa85a91e9902be0978102811f144c2858cf280ef023c9b692a2801734540058025021e026c03b9081015d01de06186590016009408780c302b21cc43bd87a90136512c8f781431a6e0aec69694351a861274acf85cf0e2e01dc3148549121e0d743968631116a23acac48be88187002c04b40af9a5a352c2bc8d36814f135c1f3851c812f009440a407d917e186203bc7170c521abcacf872d12220c9c466932b0719010e35181c28017169400585ae80230ba4557400b80161174021801108060632021d44b06fe46a447d835e802305340084003852608dc3d387d100064a7a011c00122690046a2591a9081e23ec03e400b8b5e420400881712716512c0b9872708ba115c011800b07aa24e2011d44b004a46a4207810a801711740c6837f06f605cc22d845308ae15c4a25802523de053c04b80c900161544183835711d20b4404181ed01f1002ea2581730e4e03240f98585031a0dfc1bd836f008605c401291ef0046109c8cf80a708fe10fc380823d004e06cc086800b0c3601fc36e89570cae1e4c48890dd118e236403b81e301863b1479088671e3d01de03b81ef063609c476240238e4e07cc06d83570156221c04183e10046021c0f6800b0c2e02bc0618ec51e423c9c7898ef901ce0b9a061c0c31c96395c729824707ed02be2c2804303c607bc05787d10646507409a8ec683e700dc01a8f0c83df38fc726831b1ca1025e04b867921724bc40118d58819306341bf837b008605cc06d944b004a08cc2a88307264a0d5c44382d101060f8430981ef03e60322119c5b112fa010c0b9872702e208cc8cf80a708fe10fc380823d004e06cc086861b131e01fc090865703e600d40cc80c9132a1fcc3d6897722a24a82119c0db123a19e4150414f808605cc06d80a924421a9c12c88e906ae221c380868701060f8430984af03e6032407cc00b0a26133428b855919cd002e4be8f231caa3cb4767800b1e2d03262d8897d131e00d489a8131024a3b8a008c45d08b6115ca25802523de050c0a8818302fa053c0a6838d049208cc0b282630dfa542497082a500223cfc79b892501f10046064828d02660ecc00886dd25de092c2e2829907be32b2008c0c9051a04cc0cc83b30fe6454400882b90876390a15cc13303321fcc2e9829309ba39e2008cf7d204e0044775428d9c6e3bcc7408089125108ce1c6944b004a05dc4ae8727132e15448cf843f01521c141d5802d036608cc15c828d12ae1ddc8164249a102060c1c6814d029e05f40a8845d08b6115c1e9813d04921544086424982ca060c1c6815102861174a25802523de042c97192e105fa54b447482a504921b7428b89570a26328c2e28c4e8493106c07c89831ee209247e240118402004220dce291cda1f3c81043f7883618821e9c38d289600948f781770e4e265c2138551233e11fc21f80a90e021c14a3393710c260eac01681b304660f4c45d80f90ec616043c78e911d923ccc1fb8f308f1f091c7938f230c42145c6a645819d1e3c347878ec107ef0fdc3c743d3a53a010c2d883d312fa06643f987f50ff2454442e89810b02182c0fd81ff1fc516063d685810165265e06d867b25c6042a201d38b02e10f5620183d492733bec7a78ed112723d1c7a180e7128611ac1c2486789ba12ec4334987819e29fa3bbcef3063a3eca1eac77703321fcc8a887e1130e0f5495180091e0e3c149d48ebe932b3f547ed88191dbd263e76b8f691eb21b1477e49879c8e3a047218e7901ce4ea24aecea91cd2404479b900b1dce03041f3885389ba214a49ec1250331100e09981251de5092e20183b303321fcc8a8893d0166092c6f948e586ea43c20e6c2b50d3a23941339409045a0732491c923026d188609b93132a5218844ae836919a9260e4c18e0f049a3d724c1c24b048e38124c0cfab1f6a3ebc7ac8399138525f64be80cd018239824becf23018639524bbcfab07de3ed24b9c0c107a9258614c8b8884c705dc97e82628b03160413887ac92af255c28b850b171d255e5c3851316f5236697788d9262604dc93c85172ade34ba03ec9ed00fa04341ab81768f27278c3c9410b93da291c085834486bf0d7c97a41e38b62078c7a480111da5078e4ab8ec31d9a3b1c76081a5026a078a4abc3f50252) (ReplayFast.packedGroup 6 0x2274269804d1cca3b844d78e9f02ca3ca478080c1254504e606d844507fe0e0412c8f631f960d4411f813d1d3e26bc7708139129104f61a8813d12910e063318697285d0d762d3882e8697087410f8394862714ac27e852b09e108ce35886250466568216ec6c3222e18c488986ee8597230444f888103ce0bb44aa42c98916170a14dc4eb09d20a3623186770f0509f621887c280c301840cd427ba16206b486c94f284ef039c18e81128447397c18d8e4483e315b42e34191821e026c04b416396c21bfc5af410581be130c08241358ab610343678221234d044604b809b04f1025e04b8ca701a22ff46a540d1812e329c0a880d1212e2c0a068c13501a22dfc62983770d6e1cf43ca8911215204446a141358ae2058c69b85791a5a025c6538c5302a203445bf878b260a553c6a2827702a207bc01290a90269058e04b8163194d04460688b7f0446458c012810f012e329c50b83a71a6e50d42e7841719d615bc2a8944b17d207b46a340d1812e50cc6534097868e126404b40918d9a086a047c23b000e024467a856d1162159c6748573093a1df46798735011e15545fe8c91215233b41a58d5f058e1a0c47f4091800e024424c8d28812315b44588567000e08ec048857309323432048c23b0ada22c404785670aaa001c0688013012234345fe8c948123004c39a84950efa064408887290d3e17c444f85430a820244334841107020b2416581f10c9a077c18988e310f907c600987190e6a125447b88f510fe22244da87af0f4906463be80130e6a12541a58d5f12620b2416588f711ea00dc1d8815f1112150c2a087af1b49044664c8bfd1a3d034611d87350ada22c404785670aaa310414688ff087a311439a828d11fe1254394869f0be2077c44f88af10fa150c2dc85b7111211dc53f827c800f009411d8191187a33cc39d800719e24dac885944b0c8a2f5438a855519d20b0424e8754800f001c28980d1116215b420788fb17aa516c57640d181a222c2003c0e90e76001c06888b10aee44ac48788b906c232443d88bd481a315b48f78cec800f1abc39d89310d1618a41308c791abe15dc47e88f5119a22241e886d507d60344100847910ee217c00383b702220e6c1cc84e68323009411d873b0322312c28781f1188251043228c451892357c949827a83e308ec01281911896143c38c873b0ef607c4624936b1bca2ecc458850505b20a3c16e901283e308ec2bc80250322312c287873b04f631e44898c45051a1ca48e2809a83230d74012819103e20a6c074821b19390d7611d8025032207c414d80e90e3215e424a873b26d6442ca2587070aaa16144b8867e853704dc9b58de517c222c43d5837713362de20f8c02503e204dc3228d0a83e303a40f8910b0c8a1c1c4b88c9483e332744f883a71a11064611d80250e7606440f8850f04f6243c45c8d5f21522a24682427b8c1e567c2cf836f0ae2026c2b6883083e3125439d877b13f2342c1d39441193e34741b982c70b9e1c74475890f21d10646357823b092a009439d877b0af20d740c8808f116215b48f794051a3a07c487f4191804a08ec1ae89f313ee15e435786cd092a1cec3bd912b1222243c86e888d21ca13941e481110eba347439491ef238a155445881b10ec247dc237847508ee19bc205913503222de436e85df06ee0a6c13d475d892a1c742e781f111d62f8416387b1193d0d762bc84950e761c64287959f18f2243c44688b9248e0d843ae83130b0a1554207835c851b142c2ab86828477009467f823b17fa0a34649423b9a02009467f8c3f0476324c0a8837b0f6241940f78bd721522bbc67e945b19f51d8624b809d8aea027211dc02504751d7e949913a8eab15e42c2472d8b9e18a4467468383d21a0c447897f0b7216dc4c391328e2718a4998471189024f7a385c0c5094d04a609480df11da12f496046fd82fe0e3a375c3950ede1b42374c3ab02b908c62e8823085af30f40748c90843705444b8837b212e372c1c783910e161c4416b821b05f205b2372cb551b222e6215cc2b919491b8630e862518ed1b7609b892b19fd1ae630181368d472ecc0098be08d0f2e245b8801316b909261248cbe8d0b174411389e685f72a5c17d4679952e246a077ca9701dd096654b825886172a5c1854211952e0842331ca971239160e54b85828cc32a5c8874659952e4eba17cca9705f1195e54b93ee8ca72a5c9874651952e4c32318ca970d0d188654b87128c330aac6594613868630bc8918b648c13181409b447b91ea11ea302cd9518de03a4661460398ae2454656446599122a640ae414d829a119207cc0f90dd5108e28b8422834304940d045818aae160205fc09f017d0cd609383348ba7170467045c58e3a20da12ac68d04a916be09986e48b0b161492945a5806a1e1a2c2c6630cc1160638e8684853b081c14e433583fa0cd22a4c71d1365140606e8405134513462049352899b080c32844af80de01a4248400b8a0a002a1a2d02b0b6a40c2180c6e90dd61ae418040818102020c1a244ad8e624d1c3ae42bb8576331a250c1ff0751121e0588b6088ff13cca63445b8e021c1428044538766302221fcab715762b1c0098ab488370fc423c911508350fde1fb8fee887716d40d54425821e026c5bf441b87e21472201c5ab0b523cd21fbcea705d63dc21eac4d129f9)) (q (ReplayFast.packedGroup 6 0x18c780839103063fa40bd8ee1024a3f9c1ae87f322a20b8a094c0631e023ca409481691c2e02247f2813312e5018e79480631dc2048609285de80c7048479480eb00c604cc0988fe51f8250a419295a882433a7c79480f98256177a03fc3e70b5d01ee26d85a9035501de8ac81f480c7177c7944047933e011a02dc049006e0f8c0d1404783ee01fc03d80831f82262410b821f1f363fac794806301f201dc02d8fdf0242109c023844b1fb219f409c40478dae3f840678f63006a3e6c023805d1fce119c0d18125026604ac7708fe51d3e03ac0f587030cfa11342fc86171b3104867f080cf043e03e410b8f63006a01ec041807f13123e6c02381f700ba04847f3846703460494099812b1dc23f9474f80eb03d61c0c7ec867d0bf214ba090c1f702d23c04090812b02d63a7a090c0cf006a011c3da87a7100a4544a248e65012605ac11f8e9f271e3f2a02dcfc1043e018c07c82171ec600d403d808300fe26247cd80471e5201dc7f080cf03ee016c02e81a30b5a16d47f48fe509de1bda02dc125026604ac7708fe51d3e03ac02d40779f82085c10f8063023219f47ec80f91e523fac03d808300fe26247cd805d00ee124421381211fbe04e61cc91fb276104867e0821f00c6046410b808300f601747948077092211242fb86371fce19f407c8f63006a01fc4c48f9b008e07dc22b84591fd239942d380c1034612ac0958d7b1d3e14e408dc1651e0101de10b821f0cfa3f6407c8f63006a01ec041807f13123e6c0238feb03ee017436691970d7a0ac433d807701263c0473292a30fa2215c43487b9276218ec09281331fbe1d3c77083491fc9046602e87270d7a046a07ccfeb00ba0fcc1f783e91fc23f647ef8727074203e2031cfc11e52085c7b1803500f6020c03f89891f36011c10f8feb1c2e046403181211fd2062c73281e107e60fa409c8fe083c3031c0fb834082433f047948e17018e085c7b1803500f6020c03f89891f36011c10f8feb03ee09dc7f2812107de0fa47ec8fdf0742017410f821700fe020c29a876d27f104860fb8fc1043e01ec041807f13123e6c02382171ec600d47948e17018e046489a80639e52018c092813302563b847f28e9f02f603ac780938b00b6133c7ef86d7075208541e741199e52385c06382171ec600d403d808300fe26247cd81a5008e087c7f581f700ba3f440f08e6502323b840c381791fd23c0413b8fe502420edc0958e9f03d619f41d487c5100e35249cf412187e60fa409043b7818e3e6c023913484ef04cc1fa85ab034504660fb807b010601fc4c4821f042e3d8c7cd81a5006a3ca470b8fd103c239940638feb024a0c741db8fe527461f9c08c827709b63c040c08fe8876f049470b80c7043e3fac03d808300fe26247cd821703ee01741db8e9f069e06621dbcf63006a011c02e81eb1fb20fbc3da8805052a4bda1d4ce17052a4e1a0f0c0c71f36011c7f5808904ea4ecc3e8880b2616078418e85fd0dae3b8401f8fe502662e4a1cdc9431fbd0c863a3877520d223c2090c3b71fc10176190805d1fca04cc794405d864201747708f29026204ac7e08e9f01d60d2c1908f2900ba3b840958e9f01d6048408f434b89ea0c9627682f8864301747708321078e3c02190cf290b460414732805d1dc208d60c28390820b03049754077818e030470b80931cc901762b68f2900ba01dc2df81051fca0f247ec407780ee1732082c03700ba3ca409280451fce168c2df8fe509760fb40828e6501824f140cd823503463a7c3fa87f709ba07dc1cd88951fbe385c28f805107f2036c0b290c71e023f0419693a0820b117402ecf29024a01147f385a31fd2171c2e4805d0642399406b83251fb200dc0828e9f027e059400b8e1703ee031c4b5843303461fd41f783e322963fac7ef92630d7e0a52082c1251b020412192c3211cca0d2c2d18325033a22a474f434b89c20eda192c3211cca04947f3813f02ca005c70b81f70062031c4b587f90e223f7c1d4834b1fd50c860928fe706ba1fcc8a881d305c74f2c70b41d39fce04941ae87f30fc203040b28e9f0dbe23b434084e128263f7a03bcf29024a3f9c2d18dd11b9e3f842e480cf0ef21fcc3fa87f90fc2452c3eb80771e02060473293fb1c2e059474f8fcb0066037c25b93c5113623b49c893930d020b8c26787411f824f842008325028220cc29883910ece0dbc0e9832080ef050c03b441183160e4203bccf900bb3ca47808fe70b7e3fa42d1853900ba14f403b8fdf08b2399202ec0e7024a030473284591fbe13843f7800d00b90f261e48e17088a47bca96439b87da12ec95c41299fce3f941cd81651d3e04a473280c1082104a60c081791fd23b8426d812888233f947f3839b02ca3a7c25e85b1278a3b841e3c17b07210e6e7f38fe50b6204cc70b80c703361fcc8a8839b078e385c1cd8fe5079304cc7f385b1018e066c3f9915108ba216a1e3c5c710b61fdc44a81791dc225bc1dbc4591fbd0e6e7f281331fce16c4063819b0fea452c7f085cd07e24fec2d78e65030205e42714381903a0d3e1a787f2845b09ec7b141d39fd6074c0ff93b707523f7a0dfc1410b7a1dbca18413d87ca118209cc4571fbd046e22283ff291611141ff83c701b611141ff83810cf208b412c8f631f961e741a8823f0bba046c32489cb1f3606fc40191510272) (q (ReplayFast.packedGroup 6 0x18473b839900a607fc0fd805f1d120044213842f1cfe00ac06485c11d05014e0288e7d1cee0f8c11f804d1c8a049403b8e6700d601bc02989070cda10bc25f8e7f1d06018c2e083550a6901860288e7d009e397c02985ef1d1207fc1f48907084e018203dc019002a396c036801d0392013c72f80a904b600440fd80cd00fe0134722812500a239f4029803300c239dc1f1913480c3007c03783be802b00640268e45024a014473e804f1cbe01ac036803503f2005473b807b04d238f44d78061047e1f6c1e083c51cfd01ee0278e5f003201347228df5049a26bc03f4015809e397c0fc8035009a391409280511cfa014c1f180151bea185412689070f6a26bc219914b1c7a3a149c381671c91005600a8e3d003209a200ac04f1cbe07e401a804d1c8a04940288e7d00d601a4036806f135e018411f87db002a0f1421380bf1cfd00660288e7d009e397c0268e4500d601a4036806f00f638f40528615019a12c400880191cb626bc11f83c1020e005205fc447017d00660288e7d009a3914035801900da096c19f83c1020f109c2238e77017f1f4c74240a585b60134722807b1c7a226c3ed88610f8e1f5c019812500ee399c0288e7d009e397c0358069003e01b4037805309423a240528e5b05ee02fc3da92d51cee0e6408385dd24b60eec1dc8063084e39fc00a842f1be9041e0278e5f03f6004403b8e6700a239f400e806d03964a3c11f8df5062600aca15876f1d0502fe0288e7d003e0f8c08b40a585b60134722807b1c7a226c3ed8809006604940288e7d009e397c035806d00a607e40d28ba303820f143058df50bba39fc1f188251ced01ee16d804d1c8a049403b8e6700a239f40278e5f003e01bc17e8e5b00f602fc6fa824d1746197c40383e30f8a39dc13580a4817f01ec0278e5f00ee399c17e8e5b03f200d40268e45024a014473e801f00a605ac74280bf1cfe107440c8e76817f0f94360407b8c2a03340b2801100ee399c1c5820c80ef013c0268e450446041c08c807b00ee38f203dc119020e013c02682231cbe07f4722812700f6059472c8e490fd2211a03dcdf50062041c0288e7d003e02fc08d83e907c63a2473b92d527ca396c2ee807a82370464027804d0446397c0fe8e45024e014c9d34119823238f41748e6a82330b6c1344107809a39140288e7d00d601bc26784dd09c23a0c7438c25009a39140288e7d09ba3a0c267804f0446397c0fe812700d601bc08388410a621d3c19b4117a5aa39da083c0511cfa39fc027804d0446245c7228e5f03fa049c1e28e5880ff09a471e407b809e397c0fc804d1c8a049c111807b1c7a09a416d939f100a20f4199407b85d601de5fc81168057101c0fb802b03f607e473380111cb603740398e4509ba01dc25f84bd1cee3a1422092ae80ef101c06e807325863912015c3e71cb204ac05f803100a607f430587b50fb6452c4028077097e39dc0158e5b05d64e7c05785dd00124fb499c402b843217bc95792d5084e00ac969890680ef014c05f8e59025600c43da885d2296182c3ed81070f76148c4658e5b00120b6c2138219014208fc12281d11cee17741dd4063897e130c7418e8502821dbc2e0943080c30bb444d405d8b460e6401b8049040a019c4368855138611c42d293d70e9e133c28240478fd61f8444c87f300c2322a008c0111cca01ec7f08459008e3f940318ee10022399408c8f0103023fa426d8f290b5601dc70b80c700ba01fc7ef41198022399403d8fe11e5201dc70b80c7008e3f940318ee1024a039c22c8fdf16524ea203dc0471fca018c77080111cca3ca402e81191e0210ec03d84b88233011c7f283f11e5216d403b8e17018e018c77080111cca01740c08fe909b616ba03bc129008e3f9479480631dc2049408d87e10fe601dc0088e6502361f9c435811908b20e6c7ec411b80c63b8479488ed108e046c74f412980c63b840238fe50022140c73240779fc2033c9f440479e5200447328077008e3f842d68138808f018c77080111cca011c094407780c63b840088e65008e01dc7f08129802e04fc0a08e9f1f8204a401e8fd108b223b40c58fdf09c23fa2094c0631dc23a7c06f8fc10fc61f5c9c98fca80ef3ca40318ee1024a033c0948e9f00ee018c77081291d3e037c79480cf002239940d5817f1fa206847e08141027a3fa4092805d09c23f7c0cd83fb069d06ae09e8fe900c63b840948e9f00663ca40678125008a017478085eb0a7a4efc3fb8fdf099e0fec37b8fc105e61b147f590b51f3504f60318ee102523a7c79480cf024a01140088e65008e01740c0818b027a3c047e880590bd617849d093bf05b61fe47e0831d099e199c965908502823e6c7f585530eae08b2094c0111cca04a409cc4111fd104a60088e65025212347804129827e3ca40318ee1024a01740948e171a4a1f0c267842f130a3f62094c0631dc200447328f29008e034c269855308023f7c7ec84e1278611ac423408989ae16ba031c011046a3992008cf2900c63c041c8817b1dc204940c18fe90252030402e813902ce05a474f8e1701be02242cb8fe1080a00440a0838080233f2c79480c100223f0209ccfcb1e52018c780839102f63b8409281831fd204a4060805d1fce0d743f987f50fc21f5c09c81d302ca3f8474f81cf13ae07d47ef8fc1099e0fec37b41399e52) (ReplayFast.packedGroup 6 0x3a4a198c90818b156405dc40d08e20a12055cacf01d22c2a042c08501563502042c085289634f40128d3f23de34e4314807b194a517420788fb06de2f9c5318b008157009403d82b8810b01ec012808505723502042c0251a7e01ec65290a91a72314404280ab26d651ac5f3836f074502ae0428c51004a34fc8548d390e2e15b404b807b194a34f431485d51a76193c055901d19d20da4a058be6815701ec65282c70efe08dc35686db16fa23848d7822f1a5502165808d8d0e0242ac5be807b194a0a8416190a91a72009469f8c5106560dc439f85d51a7501ee3d890a91a72009469f815917ce50cc5be83d91a7a242c6284071870651aa037c46f25b101b638793270e5901ae2c3802d87ba00b2034c88311fa077a000c00101750146000850080170004005404f80020472025c0010c95007e00081c4803b00044d1401580022672001c0850003000c012801d002a0004237819101aa012c027873b0aee007c5078a2f093a01342aa944b144e47bc63c8a1e803f00540c8801d01aa012c0278577000211bc00f8a5b0aae06c409b944b0ade42a400390cf1501007e00a857700d601a4036806f003e15542ab840f289625e48f78a570952292a00fc719000211bc00a8577092a1cec2db801f036222bc45586b71172334c4ad87590de2295a027c01d002a00042378a07148228dc24b85570e6215d4026c8c90b6d012e2cc8106803b012c028804d0b3a13fc00085c10039012e00091a9032a442c2574041815605ba01dc9ef0c1d007e83a878c803b007400f86110f01008e7d0831b1fe1007e035806f0b7e046a00ac003002900763088a0880371a4403d40158932005452f8a75000211bc028804f003e01bc41c801b0ade280425783bf146a103434c926921522a141bc83b52406364c7d6903b148a180488b8a948037007403688fb081e47bc4a281c913262a140dd8f90802b29d4000806b0036007c03780150b22008c2418a010d32159c93483bf146a17cc086815680470004034806f2352124200ac41f000201a403782e70c22124420c856502a641f2000c1190272000454e810b13a626b40748025026d000e0358069003615b429f91a911f61bb2000c04b009a005401d800100063b5477884b100e245443f98199033a1c9436c81330b460e2c77a86d10dd61342001c03b0002012c00a8051009a000c5f287cb06fe25642f991e6800712c41fe893c800300ec469804b002a013c011800103063c640908efe8003008c025801500a2013c026827100220e2c0008f4b1e9a1bd479783e503fa049c0014001809600540288041096204940cc89730fe6000414981d7063644d47fa83e51fed008e025801500a2013c020804d1de23b6c77788dd018a0f94008838b1daa3b9436c81fd004625ca01dc04b002a013c0268129029a00ec77682751db504a6094813911a615c40258015023201a4028804f00da25a40858be50b321ac445b89dd14ea297c008822704aa0af49e88a01015238b413a8e0a80770534357804b002a0144026810b17ca08340a1803b06ee04f47a0859b068a271a01dc04b009e05341c780510f962f94085801500d601bc0ad859b0a661dbc1ba81f3007640a446a8fa882b7012c00a8051009e056c13a83751f623edc26e89bc82b701440258f41205240c425881ae829b1abc094804b002a01340858953041a050c4a5813d86e623e47768f41045204944b941398b42234a094c0510096141a08dc6470a610466012804b00a2053435e8817009e01b403790a90caa51a430d410b86f6042a08bd59f0e621d7a085c1510419041e025804d031d035606a8a2f0a26281a06accc10a16290205bc1730a4205da031c73126c2183a016c0d5020e14ec09d927328621d34361880d24e6102488b8213020e14ec09d80850c861da403180b7090a426498883530842194c32880bb005a0b541814107a4e6445c10986c3021650c408380170d8e17ea085c4ed0e0a1b0c0a0828d0a5249cc4a4870524e6445c36194cb13da1054350846d0c620a2416e41078e0a0a6a06ad2730812445c109874d0d86203429280d481b7024c0bf816c8157036c05540bfa8162d0a05dc72b05a61882056cfc71f8a16ac78e40a58152199203fc61f0385018e1ee920880c3092c88088e101760184a518221052101862e886ad0c4a092c461910120de23842058cde80bf017c8548c1a80bf2a24604806100be1a4c3488ac717c215bc47d40619512302420691a917c1017e031810f02b62fc402f8bd10a6e018456388fb0ade42a43c18be118361c0452a8c290aea26ac0858b9b06ea187409b8a6116950186031810f17e2155c24b807f014a30a42ba908700c1029602f8bd1044a1dfc8dc879716962efc61086b506e21a14886861d052e0a641b2813680ff018c0878bf10aae125c2b8854103d201842d08c2880c3018c087805f17a21e441ba8b4b133646a409b8be12152018460d407b892e103490040778456198202fc05f00c7056c28c405f9316017c1d38c0880bf043c02f80ad1851017e02f91a917e226ac5f040618aea2e6c5f8405fa8662082029c575114224447ab854080070114062800280570fec2de92d6803303ac1a5811e802b39ac72c80511cfa013c72f804d1c8a007403681250032005472d81c9233208fc2ee807b1bea18541348e3d02ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4031410396ce02fc5b684cf29c6555430e8b650aea045c5b040e3a2fe2dc205fc02516dd02a65a7836f0e32040c05f8b650152038c0ae86250b2a238436d8b5f0ac641b2071c0bf16ca040c1b7879e817f040c5a7836f01c64f645b180bf20c2057205fc74f084a04b45af84970efa0abc05f410396e2046c5b380a916ca040c085815c82372d3c39b80790a2e2d8c24a85770b3e243c44688b92b65042e5b88b4f00ee2d9c08586290f922da2085cb7112c62d8c2c4802d03e1040e24b877d169e0abc29f8b4281c70dbc2c540a98ac22d9a03ccb610f162d3c012876300ee55545b240778e321cf43bd828f061e0b62037c6cf11062552036c02514d501a6131840d23ee436c11e4043942a378c01cc03900f2010c034806d0e521e6401282ba80db01bc01c8079008601a403b86a700e601b447d4081983a545c5f1407780f200e402180770b4600940858d9680ef1a9c039406d8ade159c6c595171a1901a603786a7010a32c42b3802500e651046ae8d5300d201dc5c440698c521a2c3bf86b1044e01a406a84710da6238484888b9087a34d2034c68b0152484c237806c808701e401c806f0d4e1df40218bf3196200946ae806901aa15bc05491ed2466354c5c48c5b0d161ac4113930100da0a5c237844e80d300946ae806f0d4e01cc3be868d081a11c409685591a6a01a46a98a0517121ac406288fd18b608cc6e9950d1aad01a6346862901762e24151858f24ce06dc04f834c8087038c2b6856f0aaa01a424b877d00f200e403786a7004a01cc94c8ce500be34a4161868d081a11c45028bb10d62089c0408db50e52031445091bb1af2323c1188dbb008649ca071c069092e01e401c806f0d4e282491091ef2532339438087051b6a146403985cf0d16155c0718d29015248cc5d886b1044e002c0b980b702860bc433582ff08a1038e2ab8497026a0ed444188a1099652dc07e81d880d301e401c86a701c614642ad806f0d1a109c3a784970d4e0644238812d2a2e15f450286870d62040c39b801319b21ca4062806882071a9c6418c6719121ca402188a281c71d3c03c803901c615bc53540e38e9e01e401c8a6b23de01bc3538079007202a491986870d62029496c83ad08de1c3c37340bb8d62089c396404394a2553ca5880428103173c1da85ed100101e66df8d8c8073009404080790d4e017c05d8cc500e632bc24b872100de1abc2ba8557007230e205dc07900be020403786af0d4e0b0c05d819101c615d4081840d0d1a1564238805310e62334062843907b627a404f829704ce088420b86f90de61612081c1910aea0b0c0818721170606443c5811b189648cc3b1411b856e050c625856f28e5040e06a856f015248cc5c3817318b206ca071c19118e20b0c04287210206362403786af0d4e099439e83731222243c48689352116126c0718d0b0ade02a491981731b1e2e62071c8cd10e608fc23883b50aba038c41a843704421f041ad4103810a01bc357877b047e47b44748d0b08e231c4132873d06e62444487890d10e62334142908b266219bc334861d06b623ac8e3849b075a20d43e0843681771a9c28c407980f202063c586a70a32042a03cc6a700f2021404080730e2e01bc314868b0d5e27442ba89111076458c46683ad0bc64cc40db80d50ade1aa2040c079010a01bc35786a700e6274403c8085122202ec0408ca8817701bc35786a723da47bc06a8555017601ca040c0e918a901e6040807900de1d3c353851900e63304081959f0952108c48788b906c209248f68c4082071a9c28c8cc10e3201bc3a786af020628143728c2f02330ddc19584ac820703a435380730aee1464660871900de1d3c50282ab0686337403182490c3a189439491ed114631b2040c3b300f301bc35380790102125c38c87310d5e1dec28c80731982274414785570aea1d84026890f059a11dc4408aaf098d0206398806f0d5e1a9c28c807319820aa42ba8c79178647b45e54079892e1c64398806f0d5e1dec353851900e633044e8828f0aae243c37d85ba80df1a9c0378073804a14640c8406f80de4da450a8d8d00f20ad41ca888b148e199c04080730b3a116a03ccde31b1a1c54a2585670aaa42a48d48a1500e24da415a957f072a0dbc04081cd0602027c23786bd1a62187403c80850576186403e8249092a142c3bd800704c6127a03cc0790476103408186911b2612d469a88750f21040e69789ab1ae101e624e80790472001a03cc49d0ae629ac0aa89030cb61a4403c8db480df126403740e3876a458c4398975151610da037c5a3021601bc2aa80251bc6027609b85a30d721824491849719821c6416c85750e62161404e8cd3009a04c4067819910fa1fd426387d705c2038c081406f8b46042c3538a0925c648848f781370e0e1c544b886b91246330439881190c12125c2ab8575009a02a40374119826e248c39886b90c12125c2ab82d90aea1614669922f116a21f4624873318fd042e3cc856721221c8c0054107aaaa001a06ac0d5093233d206ac02519e6041c06a8b72820f042c083802519e618a48548cec821730f408c8c9101d2042a08cc119020e1b341678c3d0e7a448c488890f119a1a3c57681c719da4d2c264810a8233041c5ea8c3d1266042e0128cf2820f33c40128cf322161c0438389cd12e20b5c67a40d5987a) (ReplayFast.packedGroup 6 0x40c04380251852004c5e04087810e0d1c08180410a6e1a9403980250aae0272043c087118a0102043c68b0086040c24b85dd06f2010435280730aae02340658811010e06ec1b4824e8197040c02086a500e6155c2b780430bba211401280d122be032c0dd83691ee5023608180410d4a01cc02185dd06f20a5c046884501a3040c02086a500e6155c2b780430bba009406581bb06d20e747b9836f26e20e32065cb3f0147004c56c408d916a20442b786a5092e155c0438369044a36dc1e983ad013e0db2043c8f510fa22d43458025167e18a466087390c7e0bac263407581ca03842a3404180860234020871f0bba173c3be81590c6a125c04389ff13f62bf4650869303760b0c1b4822500ea032c247880f04a6082407d80d1014604043e282f5125a202c4168829028a458c42288590bce0e741d887a30f7a0c7c137810a81970da416181bb092e1c7c409882b126a0bbc3a880ca81f708941b482c303761a4c24b871f0f721f1407d80ff04a6204c408882b126a2114177839d0ea20c643a5410b8bfe079207fc0d1014503ee1128369058606ec349871f125a26c40a380a280eb18bc311862b1a52348c03a8d2681a30da4045841301a1021e2ee81590c6a125c0468041081a1a441da855b01f603fc0dd8da703ce152445e85710a1221d4043843481ff0564020808d0bba18d407d80ff004a2cfa07fc61d0c522cf434c916881f7187407f8b2b01f649cc08589be81f714dc58a80fb125d042e30e92731672187c9b48b3c81ff1a440dd85810ffe09e2062c1bb0ab6369c4a388bd028621d444285c4811b023402080c5116a23bc0218afc818b02340208cf5092e0312046c08d00821c7c2e7877d081a040c24b85f5076a156c4a786ff120a364c6e388b5117a11c440d8885296e255404580ff0216143c26b84d90ffa216416182c50f4a29cc8538aa08217040c2ad80410e3e10346c9846f011a125c6e385090dfe15c408591f51981042e24b86ff0ab6371c38f840d1b2611c41f88905117a221408d851d065e2242035c58700d64d92046c08d0207177429b807b008618d2046c08d092e01040218afd11de22d4062c0c50197009469440c58b9e1df44938c4c811b125c020871f0b9e1df4206855b129e1bfc4828dc71b2622d445e83f10b52206c44294b712aa046c04580ff018a023444b87f1191613644848148818b01042ad84970e3e1bfc6e3840d1b2611bc284857123e90236065887908f901062ee8be317e610342ad8379092e031408c85710082371c6c98509010f11bc8fa404197c6031408c85710b462fcc24b85dd06f21a442ad83b5081a26344c885cf0efa023444188a112aa131408d94b701fa038428483f5028653a43ea87db0fbe202444c8103086a21c44318975040a042ca66851d014e0f541cf81a90f4206f4043856d23ea08fc020410b877a0312081cbf317c6031404688a1296e220c4aa85dd06f2046ca7487db10f21f5c1da84970ab613141fa85a3131a264408187b50c5a11f2081c46f17c61874239810a811b18745f986910ab60ed4206916310e625d421a927d040a032c08b808d04864b24081411797e60ed43488873081a156c21a846f0b9e045a08dc4970ab60ed44aa812f098904663488bf30ab60ed4206898d1322173c46086ff219e079c450889f0c3a08141fa8873110210d493e895508de032c09787b5100a040c08bc4170d9e1aac3718c268207069c12181bc818b2fcc5f18c15018a1424660850b0206017c5ff85710e8e128c37f40c597c6125c2ee83790ab6006c6e3846f018a1874085c93f184d040e5f18bf3182a17741bc855b076a10342848cc10a16017c5ff8747020616a42518c5e8207177460a8bf30a162ffc660805f0e8e257c5f183b52089038e2ad85c70b921424237801a81a3125c11282c3125a0d64425884d22c607a46db84c30a8d031660a847117c502462d186af081a01e4062805280f702440ac877b004a01ec06889710f6250cc0a882bf215207bc09b926f0e62145c1478c07172e31bc35b8118809b125c398851719a6013447a846f2276187449f40d180f6009405f874880f7056403d80d1017f379410d407b82b201ec0218025017e03541ec813716121cc4a198695081a15d464d8b850f1a0d7c48686f902be2e3205fc9cf233d02a638c871b0e2e2faa03cc5590ab6025a031c0a916ce02fc0318b6523521914a208b5f16c201e45b6406380c62d8c0548b670ae602fc8d490a916be2d848e18b68815302a439580bf00c62d8c39a936b0c6615a45b68b6116d20a945af40a98b1a018c05f874f0ada010c6f285c704ba02dc2a285e5072901e6a8b8b6880c7038c05f874f00c601e408180a919822d82054c0bf0e9e018c03c810316ce02a48488b650d321b3405f873112a225348f7878116d21c545b084970aae1d848678cd308f60132081c699160e45a410e91ef059201ac51640a980f242445b280630aea340c5b3407980f215b45b3407980c6133c03c86b302ba538caa495550c3a2da45b285750ade058a03cc0bf0e6215bc2b38b6116be0aa45b2406396da133c05f806300f20574a71874d0a9e0f7488b806b16be2d8465b94b101524b34aa5951b16d101e60318b6d16c228445b280bf0e3218945a780a9123e1224188953280c702fc5b68b67020618945b087190a2e)) (q (ReplayFast.packedGroup 6 0x3de401ac65725f9009e09f80370062402471388db02d61722011c13f004240741f783f32012236c807402180023ba49f090b5004500360008ee91e72049400c819b0fea452c3f987e1000a4efc51d8f030012059c0b290171c4e4ef44249009084e42a4a90400583e200040f190131e72406c0008ee9024a03e4023900f070a211c0048f0302ce059480b8e2712d6031c3fa88490b5e452c213843307ea04040509009203a4ed406482948003003407881f1000a000404b400d800a00040068f3927160df475680991e0500160068f3901e2001480d4001801a3ce4078901b000200162d685a70b56403c80b901302760342000c00d1e720014809813b000242143c4852d060a10042028409201a4024807901d009200dc1be811f01f63c0c01384df020a08240ff8e6b1f960a0c7d04001800a404c79c8019006a015c1fd813b001a3ce49c5837d023e00fc7568f030052008407a80f70ca603940f980590bae4c24000830d231100d679c8019000a404c09d800d201a012401a900f07ca4e2c1be811f01f63ab4781802903361fec01981050fe61fe421381a31cd6219443c94b903ee11f48048399085e0f34713862709a6102480e4035800a404c2e08005202600349c5837d02e100660678095201d0016078850903e23ce40998509001a03c480d809b03224e2c756952f097a405c008900d07ce135c0538891112e219443c83cf07960e5c9638005201d00468719069257a4e240f9400d80324024006900f01e2406c79c8011202616ac06784cf07da03ac2d7400d8022404c79c8133099e03ac078901b0b56006480483ed191622543fb800d201a11644178e6a8033003480684f709f603c480d8f390022404c2d580eb099e0064213801d201e1114220817302ee03cc04b874905f20c8200ec133019e146c04d841a803300349ef900c801b3ce40089013026603c480d85ab01d6133c1f38c8b1122224c432914b12860f2c8048397001a006480783ff077e3ce421384450e5e389a00cc4cf0022404c1f38f39026603ac078901b0b56322c4488865079e0f2c1cb89432012225c43c8005819e001423e84790c4e109ca56901c802f250c804401189e6403427684f5027603ac2678f3901e2406c01a80fb002e16b480784050a6a00f400883e907c64074804876908861e0a008c04902763ce400c901d0ede00547f8869b00210066202804902763ce400e8ff1003201447568011041218e201ec0c7007a389a00ec20b00923ce4033869b10da3f2c1e780dd041e18047d0401781d6025c04d810f0a4e3ce405e900f01823c0c0828e6b01ae061400b80cd1f9600741c74017817a403c09d8f39018203ac279900d09ea13b401a809701363c0c0828e6b002e07dc06b810f009202cc0d1805b202e0fa4804901d0882012c1c340c1817a403c79c81791cd60304059901702ce05a40c68eac817b133c2798117201900d60198035017a3ab2075cf3901d63ab409580f101fa172c279900d201e168c267811787ca3ce4078901b01c21fec3f9842710ca4fdc9eb9009072e52e2075c0fd201e03c42e584f3201a0f9402484ed09ea3ce406785c90b4603ac17c90d702d63fc417d8e2701f63de401889b681fb03c40f88f39012a168c2e09017016704ec279900d099e02cc07dc13b1e7204c40958ff100323ab204ac0cd018e03047e58e271cd6120404a40b39e7203c480d819b0fe61fe48a888a70af614e4781817b02f2400c73584a701660fa4139901d002a3f2a07cc0cf07e216ba078c18702fa3c0c79c8e6b01e203e475640f18b3a4e2a069cff1040603ec7bc40bd9ef20bec86b4089812a0044049845f08aa09647bc820108b2403422e901b1e72033406980bd201202242d1805b024a08d47744089915a022480940d380223ce4066845d2036117c11f86cd06a21a748c18089202605840ed8ff0811316ac1f38088817b034c22e828b03e2034c14585a3012a004479c80cd07fe117480d8459201a170405e8165027e3c0c00183bf0a7a00a4774810d030a4b9205ec48d02e100f606780cd0182403c7e58e6b007a0256049825704be196201ec0c11cd6033c8078447202e169c22e901a801f03f47f8813105b646240079003007a1f843f9893d01e202f406780cd0182389c8078fcb1cd6096c04a828704fe0c2a007c26d0262045c7d0831b03fa003c3fb893d018205fc735411784da4e14140823f022d04660d69385259a434411f826d022f0a7400840fb9fe207f4103820b1f423f2c07d901c8217042c2df900f07e60f9480e900d09de4f82085c1410a5a14d4277876f201a0fa480e40d9806a100479c8103008a045c085900f130a04fc2d185bd0a62405c3a780d91e0603b41d2810d1fe20b6c26640d9824a011401a827d0346389c0fb8201000603647e5410b822e403c2008f39024a011401a810302161bdc9f085bd203a405c10280ca82173ab40db810a822f06dc2008f39020616fc4c286f71d5a042e7f8918925be1f32081c0cf0182403c22e8e6a82030f9c1f6900d0742402207fc0cf07ca21ea07dd2d500520842072c7450e9a14c2070c0cf1149034620292d080770dd414c803a800b033c00240cb819e19d204ec62903760c1a046c0410bd2021e29b807b011a021c0818ce3092e173c3be802519ca18a44bd8c3a811b021c0ac8bd2810f) (q (ReplayFast.packedGroup 6 0x5c3ec87e5112a507405792db0a3a0b044bd8927065a08148b84017800a3ab40008ee902461fdc0cd8f38802300340028009001e54bc8098ead097a405c9ef8441201e109c79c856b0039003e0008ee9000a4b0c756400d9e7200340008ee9000a4f14756400d8012404c0008ee909ba403426780052a5e143c0068011021d0036004901300023ba426e900d000a3ab4a9784bd16d64f7a004c0011dd2001475680df024637846ef80090b463ce400c800d219a066c3f987f50fc21f5c47693911136133c24a872105820ca49b38ff110524f841778205203900360048f390032168c0008ee9000a3ab406f8123006601140cd81a30fe600343f0900f11da16fc2e0901b202e1384a0b900d0e224022006c0091e7200642d180011dd20014756812307ca0fcc806901d03361fcc3f088ed2722133c0104009801e403c0008ee9000a3ab4004808307c210041fd8409002e23b42678505001a003c79c901d201a402480780011dd200147568123006601140118fa104f63de4102805d0c19008e019804503fe18e200bd00f000a3ab43f087f3001a207479c400d819e3ce2004c00f201e000477480051d5a048c79c80cf002e3c0c00490170ef21fcc3f088ed099e0032004c0171e06003c8078f39019e05a471380230012003c80780011dd2001475680df024600cc02281410dee06fc085802b099e407480681150fce182c38581f7041239ac05a8fca8047003c80780011dd200147568123203616b4070855f0fe639ac3f0817f11da4e4480184cf062e008a00bcf39000a3ab4007900f019e000477480df0246005c26787b30229005e79c800f201e033c0008ee90dee29fc0008ee91e720014756900f019e3fc42f0900306363e845a482db02324622007c0011dd200147568123001e3c0c00b8f3902da111c04485df1cd5008e37b8ff0802f003c0028170801f003c26780011dd2001475680df0246005c391909326d2467c0b488ad1c4e39ac49d8114802f46a4202853502823ce43a98671289605a471380c70011003e282872326d2467c8428670801b1bdc004cff100023ba40028ead01be2abc49e9189001e1fcc3f0939106364b347d04005800a00047748f390012404c0068f03002e168c00c93bf09ba40342b684570b99005e79c80050ae200240068f030046405c0b58e27002e404c8d180011dd2009c26e84572019009e06380010bb23ba200bc08b018e00c401180011dd2039c8098125008a025c0c887c31b8234949d0819b09aa143400b87f3034640243f6842b075e052c0a487a10a82089416381d503720d9a011c0011dd2404c09285b1012e12ec3a49009002e011c4234017a026000477484cf09ba0044806400d8012404c79c800d02ce405c2d8809721261d22006c1671e7200642d18009000a000477481250b9a1174735819b0fe645440b293cb1c4d002600690090802001400485bd202e16fc8078f390032168c09f80011dd2049400b8f03277e066c26787f70a6220fc3a7802700464f843b48ff101a6160c16d833880473ce409f8009000a16fc80785bd202e00348048027080200642d180011dd24efc2678531024a066c3fc8045203a0fcc3ab8f79006a0f0c0a7802900460432013c4010032168c0008ee9277e133c298874f024a01143b280e50ece40741c980d30195005e00690090802001400485bf201e3ce400c85bd027e00047748125008a0594076854b1c4e02dc01882db002e0e942988ff101a61d3c011876501ca4c9480e90b107e63e843db88430669008e200813f0a621cac0008ee901de0bec95e8f79201a0f9406c4017800a16fc80785bd202e059471384311e7200642d184cf0045003600280090b7e403c2de90171e72168c21683eb000253ac7744009827e00047748f39024a0024006816702d63c0c71380c71a4a066c26787f5130a03448a5900906c6403a006c009012e1d2409f800500023ba479c8125008a405c006900f019e005c382870909d214b44c283e107f61024804900d203a1dcc01b8399085a00d47bc820523e2270a00bc009012e1d2400b8ff10cae1d9c17c4017801a403c80b8009027e00047748f39024a011400b852d130a0fec2049009201a407401b842d041603fa00bcf39001a403c06790170012000477484cf277e3c0c0b28e270862008a004cf390012405c2d9900f001b001409f84050b3a14b2004cf39007a04fc00280011dd20494022802b201a002429689850a0a03441f084092012403c80e803700ba3de401a95751fe1002679c80011dd2059c7818005027e00ac80684cf108e1f8c3f3816b229621ac7138607084e42a4a908016800b3ce40008ee9203600142d185ad0b4e16ac8079017202610140b385d3027e14b478184cf2562211c0b58e6b0fc6389c8a58607084e4da445640059e72406c0048005012e026c087800d2125008e0008ee9024a066c9df88491e060594713400d80023ba4092804502ce3c0c0b58e270062031c692819b0a7a4e8426787f70ff24034011803f0f71002679c8019000a04fc0008ee9203604940cd87f30fea1f848a5800d099e138480680272742044c781800902ce059480b85c91c4e4ef446d9008804f001400684cf2036000477484e1201a009c79c81250032066c3fc80450046068c01fc13f00023ba402280550042407410587571fe2) (ReplayFast.packedGroup 6 0x14dc00d802308e21194206877d0d1a32c46a980bb009e2e22028c05106620212028c01f000a009429f8191093205640018041aa2e1b9a00fc005004a14fc0c8800309320564a20801f006a008e0968cf71a69007e0018159000a1264012853f03225104021801b08ca1a7c084936b0082007c0118cb08083009424c81590069008e0218499004a000c0ac800526d614fc0c881090d3e510400d8465003e2c3411291ef02ce1cac21388a309a21904011842900531a1c1ab86b104a9008e3a68005084e15c490b951b0852209a00fc4710e56109c2ed8571003a287436184a50172007a00dc4710d1a174431286ad0afa1b6c6588b0d010a237c3bf82251b8500660ee836917d500366568bef06d22c22002c159000a46a4006804321522f740238c98801b000c319940b188a326400980d4800b0564002800d194200642f48ce28033056400c8cc70d9a502c043401982b2158c3228ce30032424465d4019918a000c39a81590b262f4c2b18cd10a26098449881bb075a0294575400da2fe46a4006936b193a103c0128028801b46a45e1800300862b6c0dd800d18561cdc4908071193900361958c2a800b05640128005001a0064a05808d006900660ac800500da00360388823000646a406a801322fe46a406a8003198200940c88505189200340149054800b159c3cd8645000a010c00188c50a7e2bf469382a717c500162b380430bba05640018025000a006400d8635002655cc633401ba12208ea00cd40b14d500162b38025099e002a001c0252352010c854805500460144087800300be016c00281370d32442c35e87012a860064000836915f62c2c0ee8175059615d40204019810a342c58f89191b1100160218003004a017c0118055000a00fc58f4005804a000c02f8023007e42a40128003004201548d48051021e23a4007804315f62c2c0ee840d08e22e6c00d807f000215c42ba92ef166e1b0c884800480070094028810f2152010c8d4936b24d204dc339801900062bec58581dd08e21c745cd801b0ae215d49779109167d0066012936b026e01440878055215246a40428d0b1b121c741da80191222243c8b18881120a4c6482e861d183d00669b58025026e0154011849918e209946cb40038046089493486890ce600949b5813700ae42a48d4800301aa34740148c4b0b9e1c740cb80191a51000e93486890cee19cc012936b026e01548d48051021e23a401190a9008611c424c80032a5a01642ba8d5d1b6a1c7400d83b50b563d1202cc10f00b216743ad840d0d5e014c6f6841680b3043c238840d00b9000e24c8137021e11c4206800300b2017602e86af00d101766ae8db5240635e202cc59d209d000e24c810f0ae215cc2ba80c30d9211a42318d790ea6000c9a986fd01b611fa02bc0552352009402880232152010ca25840f004204dc08788e9215200041c48afb163e2c2c0ee84711736006c2d58f5280a3008c02180250ada015c02c80511615015e02180230ada009402b405ba2be4dc41ca4059804615b4a0282c3004a379409b85a30efe01548548043235201640ee8d89044a0e24206855b109e377c79b8143033a05cc3f9809f0126454412889411cd101668e287150ada501402a90a9008646a401283b500b22c7c2ad80e30ae2433c1658509200a54b48b04059876a008c2b69405058608941c481b512020b92011c0552152003c02191a9004a33146578ae9193e335c011810f0ada0314a024023804a003c65790a919ae1c748d48c9f00862ba434a83b500aa33142ad840d004606ec000805f06d60904126936b10a249f409b87d910de11c4037881b003601d40574055801e46a4012856707ae1e1433b87050a9a01546578c9f0b2246b43a4855d0a0a0f7c82a40558ace1e143828055235a044202bd1a900a22bea02ac56707ae19dc3c287050a9a46a401280550b22239c0038d2880ab159c1eb86770f0a1c142a680250c8a04dc021847100aa2c2c2c888e70aba2c4c0d88b3e80ab159c028c3890001012e4798d0a8093012463f804b18c2014464186bb032d01460258c612aaa31ac0248c7f004a0144a258c8118ea31542aa804d8aea0132025c04918fe4da40258c8100aa012463f85770c8a512c6358c550aaa013202acc7500a301246f28c7e80930124025c49919050126022800f18662eec0218047807e0772022cc550e56502c62291c518ea15740cf8c61001e00946198c810e6200f4aaa8c6a807f0da40004003867a0cec001403d892e15d42ab8cd311ea21f438c8cc100260b6489d8011098e082c16182cd0fb900de99091ea806b0aec042403381aa003c5e1874f0d4500c61ee802d00c900ae0558adc8037156c00d40298ade023a013c06b14a1008e3488580804302a44f4401d805a4d9200cc77d0311005e3bf824680231df4147400f8c7a01ea006c5570aba3102004c081184d001602f8ce506d22cfa000c0011dd20014756812301be0024809800d1e72006401e810303c6011c51d400d801200348d1800f1cd6002480980011dd2001475680170022214c8064011801a002480984570021005e00680092026001475680011dd2144428a92c2801f0024809800d001e004680d85ab1e71003e006800908ba468a006c0092026000477480051d5a037c09180331bc2377c006800f098212cc008900d07ce)))) (q (q (ReplayFast.packedGroup 5 0x55cc00986030c0a0046008803d245e30da009c9650d5e007c024824901d232a40098bca803f1d0c4b287310c52007c660913b126223f41d688cd055a234200fc6290d5e00ac04285751d62009c2ce89110c9e25b480c4007801e00140018965000a4dac001801f01d2001c62b8003000a1e2c398803d15121812003c003000a007c07480070e62006c211912b122223349988629008a5104048808480371a3423880050d5e000c0748043004a15d42bb801b18ba0214568857d00760eac02786e48037000c00280e90e62510400d80491982268200fca89000e00149b5878b0006007c61b8605195a15d439880772a99007e003940b000a4dac0018017010a108c00e84f8802f001435780030e6215d420690db00f202440298ca9119a1c4a003d40b000a000c00380d51982007c64a8557002d007e0838004800f502c0028007004a000c39880d5007a5554025401d80060014398878b0ef600943048c9508e21a3400e89112b3e43a4309857106de013c365806102b9007634680050006233437083d0803703a42bb9555189d005e38c87310aea004424b82d9057e334c193830910fa207a00ac0b1090e0ddc61640139982155c004c71b0e621dec2ba849713a20c8c37c86fb0b090016021800500aa1b3400f849902b2000c01280130c6a002466c9517010e06442b08cc680130054021849902b2007c00986350006014400a80430932056400f80130c6a01543668005084e000c00b803f0011005e012856103210056021849902b2007c009863500064a5c02a8005004a2bac56481dd00821dfc16185cf2a2e53340c888b5173e15fc58a87352515004e021849902b2000c0098aeb01462c32009c00302b2001424c869f00e60154a2080430036119428c87290d9a007c213801319622fcc042822506d2008c6ef8017002a1b340278028802b14243a6857108060c544f68015009e0d5c056401780461d345f98cb1084e0c5462d83030c3a1cdc24980168027001402a869f00e6000c0ac84990086510400f801d00262f040018159000a126400f80550086510434f8073005a0076238801b08ca109c66380230bb649cc88b8571270a0074a58951a805b1a7c28c800302b2001424c807300aa5104021801b003e009401a8369198211c423280230bb615c488b804f006200b496690d726060fda02ac49902b2009449184990006007c0ac80430c8a42a431a804100a31b9c0468c0b007e331a020c1dd011a2c8200fd36b0932007c0ac80251245007e8548043003e14fc24c800502b2000c0128191008200d42b38192803f14fc24c800502b2000c01280430322007c02880418082) (ReplayFast.packedGroup 4 0x1f243a1846f0a7e00243be88c50002035400c840d0e59002e007853f1bca002c0068000801746a46f2856d0a7e00243e4952d007e2f7c0058c18801f009400187c903ba15b4237853f001200ac008800f084e156c1da952d2085003e6f2800e8023125c39881dd0e8618a41e888e1126a10fa007d1a915f1002e2ad91c88013001405f853f0ac200240128452801315843e4800b008600940018519118a379401086730d12011c3988085007e2bc458e8009076a1abc16f949b0b1a00bc7a2958f053a00da005c56d00862b8465f8003010a379438f869319861cc4357862903da12a443191630ae2238414f4009963a0b4458f4007800a000c007896500060014544800b001e009400886cd000e021402584230e1a006c00e8618800f001400886af0006002c003800f0e62004c660803d0552155c0048bc28027001400880031d6224340af89110aea1abc0058007001e00e401280d50056103400b8559232236841594011800600140038a890016003c01c8731004a0044a25899b215215540098575009a0354015801520ee018c0748b5280271cc43bd80850492012c03e8cc11166276432e84950c3a186493986e880231e2c30186050e321cc4008400b800e003c01c8003000a1cc43c580250d4a467c2f4856f12ca002c38287150e52)) (q (ReplayFast.packedGroup 2 0x40ee8add0e1e0ed42408ada801b1abc2378bc517961c3c24083b5178500063e4853f08de471438a800b0d5e000c39887430ada00243be809d1952125c61982c1118a016c0008c99081a156c6f58f9104824d22005c009001e089400586af001a000c074853f0f9223140008369006624dc024400d8006) (q (ReplayFast.packedGroup 1 0x400587c92a5a000c6f28c9c800715b40058001000614fc00487c91bca016c6568bcf1b923352001cde515cd0006005846f0a7e1f243578003001a) (ReplayFast.packedGroup 0 0xe15b467c80090a6e01ec02180052352)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32551 : (runProg 6 (evenMask 217) (s32551,get4 s32551 0) p32551).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h62 h64 h78 h79 h91 h94 h96 h103 h106 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have good : Claims4 f s32551 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3485,(R Z7739 u94 94),(R u1 Z4 1)⟩,⟨(R u4 Z982 4),Z4512,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1859 68),Z5390,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2623,(R Z6789 u80 80),Z2623,Z2623⟩⟩,⟨⟨(R u68 Z172 68),Z3710,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1160,Z4684,Z1160,Z1160⟩,⟨(R u103 Z2058 103),(R Z5496 u91 91),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2747 117),Z7027,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z456,Z3864,Z456,Z456⟩,⟨Z1330,(R Z5149 u106 106),Z1330,Z1330⟩,⟨Z2238,Z5679,Z2238,Z2238⟩,⟨(R u121 Z2930 121),(R (R Z7342 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z746 79),Z4293,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u96 Z1588 96),(R Z5271 u106 106),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u103 Z2429 103),Z5820,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),Z7537,(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3543,Z7771,(R u65 Z28 65)⟩,⟨Z1023,(R Z4569 u106 106),Z1023,Z1023⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5409,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2668,(R Z6844 u94 94),Z2668,Z2668⟩⟩,⟨⟨(R Z249 u14 14),Z3738,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1208 u32 32),Z4727,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2102 57),Z5531,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2785 117),Z7120,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z546,Z4126,Z546,Z546⟩,⟨Z1363,Z5171,Z1363,Z1363⟩,⟨Z2273,Z5698,Z2273,Z2273⟩,⟨(R u57 Z2956 57),(R Z7427 u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4344 u91 91),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u65 Z1689 65),Z5294,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u103 (R u79 Z2447 79) 103),Z5843,(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,⟨Z3317,(R (R (R Z7596 u64 64) u94 94) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3585,(R (R Z7811 u64 64) u128 128),Z88⟩,⟨Z1081,Z4612,Z1081,Z1081⟩,⟨Z1961,(R Z5446 u91 91),Z1961,Z1961⟩,⟨Z2695,Z6910,Z2695,Z2695⟩⟩,⟨⟨(R u4 Z339 4),Z3784,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1239 57),Z5081,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2152,Z5561,Z2152,Z2152⟩,⟨(R u117 Z2843 117),(R Z7188 u80 80),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4178,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1438 96),(R Z5193 u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2316,(R Z5767 u106 106),Z2316,Z2316⟩,⟨(R u57 Z3015 57),(R (R (R Z7460 u64 64) u80 80) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z888,Z4393,Z888,Z888⟩,⟨Z1761,(R Z5326 u91 91),Z1761,Z1761⟩,⟨Z2491,(R (R Z6098 u64 64) u128 128),Z2491,Z2491⟩,⟨Z3372,(R (R Z7642 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3637,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1121,Z4649,Z1121,Z1121⟩,⟨(R u103 Z2021 103),(R Z5475 u91 91),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2726 53),Z6977,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3828,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1291,Z5107,Z1291,Z1291⟩,⟨Z2207,Z5581,Z2207,Z2207⟩,⟨Z2904,(R (R Z7237 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u79 Z640 79),Z4233,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5225 u106 106),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u78 Z2378 78),Z5790,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R Z3077 u64 64),Z7510,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z940,(R Z4474 u106 106),Z940,Z940⟩,⟨Z1818,Z5360,Z1818,Z1818⟩,⟨Z2581,(R (R (R Z6567 u64 64) u94 94) u128 128),Z2581,Z2581⟩,⟨Z3422,(R (R Z7677 u64 64) u128 128),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3493,(R (R (R Z7747 u64 64) u94 94) u128 128),(R u1 Z12 1)⟩,⟨(R u4 Z989 4),(R Z4557 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1864 68),Z5394,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2645,(R (R Z6805 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z176 1),Z3716,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1167,Z4695,Z1167,Z1167⟩,⟨(R u103 Z2062 103),(R Z5502 u91 91),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2753,(R (R Z7036 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u78 Z472 78),Z3880,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1337 u94 94),(R Z5153 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2242,Z5683,Z2242,Z2242⟩,⟨(R u121 Z2937 121),(R Z7399 u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z750 79),Z4303,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u79 Z1599 79),(R Z5276 u106 106),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u79 Z2434 79),Z5825,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R u126 (R (R Z3209 u94 94) u125 125) 126),Z7544,(R u126 (R (R Z3209 u94 94) u125 125) 126),(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,(R (R Z7781 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u53 Z1043 53),(R Z4577 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1925,Z5416,Z1925,Z1925⟩,⟨Z2677,Z6851,Z2677,Z2677⟩⟩,⟨⟨(R u78 Z274 78),Z3756,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1215,Z5061,Z1215,Z1215⟩,⟨(R u121 Z2126 121),(R Z5545 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2789 117),(R Z7133 u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4136,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1396,Z5175,Z1396,Z1396⟩,⟨Z2278,Z5706,Z2278,Z2278⟩,⟨(R u126 (R u121 Z2977 121) 126),(R (R (R Z7433 u64 64) u80 80) u128 128),(R u126 (R u121 Z2977 121) 126),(R u126 (R u121 Z2977 121) 126)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4354 u91 91),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1700 65),Z5300,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2459,Z5849,Z2459,Z2459⟩,⟨Z3331,(R (R Z7604 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3593,Z7821,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,Z4624,Z1088,Z1088⟩,⟨Z1966,(R Z5450 u91 91),Z1966,Z1966⟩,⟨Z2705,(R (R Z6931 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R u4 Z346 4),Z3791,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1250 57),Z5087,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2160,Z5566,Z2160,Z2160⟩,⟨(R u117 Z2847 117),(R (R Z7192 u80 80) u94 94),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4194 u91 91),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1450,Z5201,Z1450,Z1450⟩,⟨Z2321,(R Z5771 u106 106),Z2321,Z2321⟩,⟨(R u121 Z3036 121),(R Z7472 u80 80),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z911,Z4398,Z911,Z911⟩,⟨Z1765,Z5333,Z1765,Z1765⟩,⟨(R (R Z2504 u80 80) u128 128),(R (R (R Z6345 u64 64) u80 80) u128 128),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3378,(R Z7650 u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3645,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1127 u94 94),Z4659,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z2027 103),(R Z5481 u91 91),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2731 53),(R Z6997 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z405 1),Z3835,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1300,Z5112,Z1300,Z1300⟩,⟨Z2216,(R Z5664 u106 106),Z2216,Z2216⟩,⟨(R Z2909 u128 128),(R (R (R Z7256 u64 64) u94 94) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u78 Z687 78),Z4252,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1505,Z5229,Z1505,Z1505⟩,⟨(R u126 Z2388 126),Z5796,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3092,Z7517,Z3092,Z3092⟩⟩,⟨⟨Z947,Z4490,Z947,Z947⟩,⟨(R u4 Z1828 4),(R Z5375 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2598,(R (R Z6685 u64 64) u128 128),Z2598,Z2598⟩,⟨Z3428,(R (R Z7686 u64 64) u128 128),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3527,(R Z7759 u94 94),(R u1 Z16 1)⟩,⟨(R u68 Z1004 68),(R Z4561 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1888 53),Z5399,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2659,Z6825,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z193 1),Z3725,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1179,Z4705,Z1179,Z1179⟩,⟨Z2082,(R Z5522 u106 106),Z2082,Z2082⟩,⟨(R u53 Z2759 53),(R (R Z7072 u80 80) u94 94),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z503,Z3884,Z503,Z503⟩,⟨Z1343,Z5158,Z1343,Z1343⟩,⟨Z2247,Z5688,Z2247,Z2247⟩,⟨(R u121 Z2944 121),(R Z7407 u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z4311,(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),Z5284,(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨(R u103 Z2438 103),Z5831,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R Z3234 u64 64),(R (R Z7563 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3572,(R (R Z7790 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1059 117),(R Z4586 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1939,(R Z5424 u91 91),Z1939,Z1939⟩,⟨Z2681,Z6859,Z2681,Z2681⟩⟩,⟨⟨(R Z304 u39 39),Z3762,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1221,Z5067,Z1221,Z1221⟩,⟨Z2138,(R Z5550 u106 106),Z2138,Z2138⟩,⟨(R u53 Z2810 53),Z7143,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4150 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1410,Z5180,Z1410,Z1410⟩,⟨(R Z2292 u106 106),(R Z5757 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z3000 57),(R (R Z7445 u80 80) u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4366 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1720,Z5311,Z1720,Z1720⟩,⟨Z2467,Z5857,Z2467,Z2467⟩,⟨Z3339,(R (R Z7617 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3601,(R (R Z7842 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1100,Z4633,Z1100,Z1100⟩,⟨Z1975,(R (R Z5465 u91 91) u106 106),Z1975,Z1975⟩,⟨Z2714,(R Z6935 u80 80),Z2714,Z2714⟩⟩,⟨⟨(R u4 Z353 4),Z3803,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1270 121),(R Z5094 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2190,Z5571,Z2190,Z2190⟩,⟨Z2878,(R Z7198 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4199,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1461,(R Z5210 u91 91),Z1461,Z1461⟩,⟨(R Z2346 u125 125),(R Z5776 u106 106),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3061,(R (R (R Z7482 u64 64) u80 80) u128 128),Z3061,Z3061⟩⟩,⟨⟨Z916,Z4406,Z916,Z916⟩,⟨(R Z1791 u39 39),Z5337,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6491 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3385,(R (R Z7659 u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3674,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1135,Z4670,Z1135,Z1135⟩,⟨Z2044,(R Z5485 u91 91),Z2044,Z2044⟩,⟨(R u53 Z2736 53),(R (R Z7008 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3841,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1311,Z5130,Z1311,Z1311⟩,⟨Z2221,(R Z5668 u106 106),Z2221,Z2221⟩,⟨(R u57 Z2917 57),(R (R Z7282 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),(R Z4273 u106 106),(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨Z1564,Z5234,Z1564,Z1564⟩,⟨Z2401,Z5806,Z2401,Z2401⟩,⟨(R Z3099 u128 128),(R Z7526 u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z967 u91 91),Z4500,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1836 4),(R Z5379 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2606,Z6719,Z2606,Z2606⟩,⟨Z3446,(R (R (R Z7696 u64 64) u94 94) u128 128),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,(R Z7766 u94 94),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),(R Z4565 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1905 117),Z5404,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2663,Z6831,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z208 65),Z3732,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1186,Z4711,Z1186,Z1186⟩,⟨(R u57 Z2091 57),Z5526,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u117 Z2781 117) 126),Z7090,(R u126 (R u117 Z2781 117) 126),(R u126 (R u117 Z2781 117) 126)⟩⟩,⟨⟨(R Z518 u15 15),(R Z3935 u106 106),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1348,Z5166,Z1348,Z1348⟩,⟨Z2261,Z5693,Z2261,Z2261⟩,⟨(R u57 Z2949 57),(R (R (R Z7422 u64 64) u80 80) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4338 u91 91),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u1 Z1663 1),Z5289,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u103 (R u79 Z2442 79) 103),Z5838,(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7576,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3578,Z7801,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),Z4595,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1948,(R Z5428 u91 91),Z1948,Z1948⟩,⟨Z2691,(R (R Z6877 u64 64) u128 128),Z2691,Z2691⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z3778,(R u103 (R u79 Z322 79) 103),(R u103 (R u79 Z322 79) 103)⟩,⟨(R u96 Z1226 96),Z5076,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2145,Z5556,Z2145,Z2145⟩,⟨(R u117 Z2833 117),(R (R Z7169 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4168,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1420 u32 32),Z5186,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2299,(R Z5762 u106 106),Z2299,Z2299⟩,⟨(R u57 Z3010 57),(R (R (R (R Z7452 u64 64) u80 80) u94 94) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z865,(R Z4382 u106 106),Z865,Z865⟩,⟨Z1735,(R Z5320 u91 91),Z1735,Z1735⟩,⟨(R Z2477 u64 64),Z5865,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3353,(R (R Z7632 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3625,(R (R Z7850 u64 64) u128 128),(R u4 Z146 4)⟩,⟨Z1108,Z4637,Z1108,Z1108⟩,⟨(R u103 Z2010 103),(R (R Z5470 u91 91) u106 106),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2718,(R (R (R Z6945 u64 64) u80 80) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R u68 Z372 68),Z3809,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1282 u91 91),(R Z5101 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2195,Z5576,Z2195,Z2195⟩,⟨(R Z2883 u64 64),Z7220,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z635 78),Z4220,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1472,(R Z5218 u91 91),Z1472,Z1472⟩,⟨Z2350,(R Z5783 u106 106),Z2350,Z2350⟩,⟨(R Z3073 u64 64),Z7496,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z928,Z4412,Z928,Z928⟩,⟨(R u103 Z1803 103),Z5355,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6533 u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3415,(R (R Z7666 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3692,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1152,Z4678,Z1152,Z1152⟩,⟨(R Z2052 u39 39),(R Z5490 u91 91),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2741 117),Z7018,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3860,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1317,Z5134,Z1317,Z1317⟩,⟨Z2233,Z5673,Z2233,Z2233⟩,⟨(R u57 Z2926 57),(R Z7295 u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z742 79),Z4284,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u96 Z1581 96),Z5255,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2413,Z5815,Z2413,Z2413⟩,⟨(R Z3104 u128 128),(R (R (R Z7530 u64 64) u94 94) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u4 Z973 4),Z4504,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1851 68),Z5384,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2610,Z6744,Z2610,Z2610⟩,⟨Z3472,(R Z7733 u94 94),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R (R (R Z7740 u64 64) u94 94) u128 128),(R u1 Z5 1)⟩,⟨(R u4 Z984 4),(R Z4554 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1860 68),Z5391,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2634,Z6795,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z173 68),Z3712,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1161,Z4690,Z1161,Z1161⟩,⟨(R u103 Z2059 103),(R Z5498 u91 91),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2748 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3866,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1334,(R Z5150 u106 106),Z1334,Z1334⟩,⟨Z2239,Z5680,Z2239,Z2239⟩,⟨(R u121 Z2932 121),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z747 79),Z4298,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R Z5272 u106 106),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2430,Z5822,Z2430,Z2430⟩,⟨(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128),(R (R Z7538 u64 64) u128 128),(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3547,Z7772,(R u65 Z29 65)⟩,⟨(R u53 Z1027 53),(R Z4570 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1914 117),Z5411,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2669,(R Z6845 u94 94),Z2669,Z2669⟩⟩,⟨⟨(R Z250 u14 14),Z3739,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u96 Z1210 96),Z4728,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2121 121),(R Z5542 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2786 117),Z7125,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4128,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1364,Z5172,Z1364,Z1364⟩,⟨Z2274,Z5701,Z2274,Z2274⟩,⟨(R u126 (R u121 Z2973 121) 126),(R Z7429 u80 80),(R u126 (R u121 Z2973 121) 126),(R u126 (R u121 Z2973 121) 126)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4346 u91 91),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u65 Z1692 65),Z5295,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z5844,Z2454,Z2454⟩,⟨Z3321,Z7600,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3586,(R (R Z7814 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1082,Z4618,Z1082,Z1082⟩,⟨Z1962,(R Z5447 u91 91),Z1962,Z1962⟩,⟨Z2697,Z6913,Z2697,Z2697⟩⟩,⟨⟨(R u4 Z340 4),Z3786,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1242 57),Z5082,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2154,Z5562,Z2154,Z2154⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7189 u80 80),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z599,Z4186,Z599,Z599⟩,⟨(R u96 Z1439 96),Z5194,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2318,(R Z5768 u106 106),Z2318,Z2318⟩,⟨(R u121 Z3026 121),(R Z7464 u80 80),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z897,Z4394,Z897,Z897⟩,⟨(R Z1762 u106 106),Z5328,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2501 u128 128),(R (R Z6309 u80 80) u94 94),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3373,(R Z7644 u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3641,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1123 u94 94),Z4651,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u103 Z2024 103),(R Z5477 u91 91),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2727 53),Z6978,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3829,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1294,Z5108,Z1294,Z1294⟩,⟨Z2210,Z5583,Z2210,Z2210⟩,⟨(R Z2906 u128 128),Z7243,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u79 Z641 79),Z4238,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5226,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 Z2382 126),Z5792,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R Z3078 u64 64),(R (R Z7511 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z941,(R Z4475 u106 106),Z941,Z941⟩,⟨(R u4 Z1822 4),Z5362,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2582,Z6569,Z2582,Z2582⟩,⟨Z3424,Z7680,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3501,(R Z7750 u94 94),(R u1 Z13 1)⟩,⟨(R u4 Z990 4),(R Z4558 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1871,Z5396,Z1871,Z1871⟩,⟨Z2646,(R (R Z6817 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R u1 Z180 1),Z3718,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1176,Z4696,Z1176,Z1176⟩,⟨(R u103 Z2064 103),(R Z5503 u91 91),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u53 Z2754 53),Z7048,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z478 78),Z3881,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1339 u94 94),(R Z5154 u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2243,Z5684,Z2243,Z2243⟩,⟨(R u121 Z2938 121),(R Z7400 u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z751 79),Z4304,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u96 Z1637 96),Z5277,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u103 Z2435 103),Z5827,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3211,(R (R Z7545 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3566,(R (R Z7786 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u117 Z1053 117),(R Z4578 u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1931,(R Z5419 u91 91),Z1931,Z1931⟩,⟨Z2678,Z6853,Z2678,Z2678⟩⟩,⟨⟨Z277,Z3758,Z277,Z277⟩,⟨(R u96 Z1216 96),(R Z5063 u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2128 121),(R Z5546 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2806,(R Z7135 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z557 4),Z4141,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1398,Z5177,Z1398,Z1398⟩,⟨(R Z2289 u106 106),(R Z5753 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u126 (R u121 Z2979 121) 126),(R Z7437 u80 80),(R u126 (R u121 Z2979 121) 126),(R u126 (R u121 Z2979 121) 126)⟩⟩,⟨⟨Z833,(R Z4355 u91 91),Z833,Z833⟩,⟨Z1706,Z5302,Z1706,Z1706⟩,⟨Z2461,Z5851,Z2461,Z2461⟩,⟨Z3333,Z7607,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3594,(R (R Z7836 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1090,Z4626,Z1090,Z1090⟩,⟨Z1968,(R Z5451 u91 91),Z1968,Z1968⟩,⟨Z2709,(R Z6932 u80 80),Z2709,Z2709⟩⟩,⟨⟨(R u4 Z347 4),Z3795,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1251 57),(R Z5088 u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2161,Z5567,Z2161,Z2161⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7193 u80 80),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4196 u91 91),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1453,Z5205,Z1453,Z1453⟩,⟨Z2334,(R Z5773 u106 106),Z2334,Z2334⟩,⟨(R u121 Z3037 121),(R (R (R Z7473 u64 64) u80 80) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z913,Z4400,Z913,Z913⟩,⟨(R Z1787 u39 39),Z5334,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6413,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3380,(R (R (R Z7651 u64 64) u94 94) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3647,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1128 u94 94),Z4662,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u103 Z2028 103),(R Z5482 u91 91),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2732 53),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3837,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1302,Z5114,Z1302,Z1302⟩,⟨Z2217,(R Z5665 u106 106),Z2217,Z2217⟩,⟨(R Z2910 u128 128),Z7261,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4254 u91 91),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R (R Z1523 u14 14) u32 32) u62 62),Z5230,(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R (R Z1523 u14 14) u32 32) u62 62)⟩,⟨(R u78 Z2389 78),Z5798,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3093,Z7520,Z3093,Z3093⟩⟩,⟨⟨Z956,Z4491,Z956,Z956⟩,⟨(R u4 Z1831 4),(R Z5376 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2600,(R (R Z6697 u64 64) u128 128),Z2600,Z2600⟩,⟨Z3430,(R (R Z7687 u64 64) u128 128),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3530,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),(R Z4562 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1891 53),Z5400,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2660,Z6826,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z202 65),Z3726,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1180,Z4706,Z1180,Z1180⟩,⟨Z2083,Z5523,Z2083,Z2083⟩,⟨(R u53 Z2760 53),(R Z7073 u80 80),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3885,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1344,Z5162,Z1344,Z1344⟩,⟨Z2248,Z5689,Z2248,Z2248⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7411 u80 80),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z4312,(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z5285,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2439,Z5832,Z2439,Z2439⟩,⟨(R Z3235 u64 64),(R (R Z7565 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3574,(R (R Z7793 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4587 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1942,(R Z5425 u91 91),Z1942,Z1942⟩,⟨Z2683,Z6861,Z2683,Z2683⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3763,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R u96 Z1222 96),Z5072,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2140,Z5551,Z2140,Z2140⟩,⟨(R u53 Z2817 53),(R (R Z7144 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z564 4),Z4158,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1415 u32 32),Z5182,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2293,(R Z5758 u106 106),Z2293,Z2293⟩,⟨(R u57 Z3001 57),(R (R Z7446 u80 80) u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4368 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1724,(R Z5315 u91 91),Z1724,Z1724⟩,⟨Z2469,Z5859,Z2469,Z2469⟩,⟨Z3341,Z7623,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3603,Z7843,(R u4 Z143 4)⟩,⟨Z1101,Z4634,Z1101,Z1101⟩,⟨(R u103 Z2005 103),(R (R Z5466 u91 91) u106 106),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2715,(R (R Z6936 u80 80) u94 94),Z2715,Z2715⟩⟩,⟨⟨(R u68 Z361 68),Z3805,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1271 121),(R Z5095 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2191,Z5572,Z2191,Z2191⟩,⟨(R Z2880 u64 64),(R Z7200 u80 80),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4200,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1464,(R (R Z5212 u91 91) u106 106),Z1464,Z1464⟩,⟨(R Z2347 u125 125),(R Z5778 u106 106),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3066,(R (R (R Z7485 u64 64) u80 80) u128 128),Z3066,Z3066⟩⟩,⟨⟨Z917,Z4408,Z917,Z917⟩,⟨(R u103 Z1796 103),Z5339,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6497,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3386,Z7660,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3675,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1137,Z4671,Z1137,Z1137⟩,⟨Z2046,(R Z5487 u91 91),Z2046,Z2046⟩,⟨(R u117 Z2737 117),Z7009,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3854,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1312,Z5131,Z1312,Z1312⟩,⟨Z2224,(R Z5669 u106 106),Z2224,Z2224⟩,⟨(R u57 Z2920 57),Z7283,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),(R Z4274 u106 106),(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨Z1566,(R Z5248 u106 106),Z1566,Z1566⟩,⟨Z2402,Z5807,Z2402,Z2402⟩,⟨(R Z3100 u128 128),(R Z7527 u94 94),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z968 u91 91),Z4501,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1837 4),(R Z5381 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2607,Z6727,Z2607,Z2607⟩,⟨Z3469,(R (R Z7704 u64 64) u128 128),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3538,(R (R (R Z7767 u64 64) u94 94) u128 128),(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),(R Z4566 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1907 117),Z5405,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2665,(R Z6839 u94 94),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z218 65),Z3733,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1189,Z4718,Z1189,Z1189⟩,⟨(R u57 Z2093 57),Z5527,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2782 117),Z7093,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u79 Z526 79),Z3954,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1349,Z5167,Z1349,Z1349⟩,⟨Z2264,Z5694,Z2264,Z2264⟩,⟨(R u57 Z2950 57),(R Z7423 u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4341 u91 91),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u1 Z1668 1),Z5291,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u103 Z2444 103),Z5839,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7577 u64 64) u128 128),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3579,(R (R Z7802 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1069 117),Z4599,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1949,(R Z5430 u91 91),Z1949,Z1949⟩,⟨Z2692,(R (R Z6883 u64 64) u128 128),Z2692,Z2692⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z3780,(R u103 (R u79 Z327 79) 103),(R u103 (R u79 Z327 79) 103)⟩,⟨(R u96 Z1228 96),(R Z5078 u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2147,Z5558,Z2147,Z2147⟩,⟨(R u117 Z2834 117),Z7170,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4169,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1431 96),Z5187,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2308,(R Z5763 u106 106),Z2308,Z2308⟩,⟨(R u57 Z3011 57),(R Z7453 u80 80),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z882,(R Z4384 u106 106),Z882,Z882⟩,⟨Z1736,(R Z5321 u91 91),Z1736,Z1736⟩,⟨(R Z2478 u64 64),Z5867,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3355,(R Z7633 u94 94),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3629,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1114,Z4640,Z1114,Z1114⟩,⟨(R u103 Z2011 103),(R (R Z5472 u91 91) u106 106),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2722 53),(R (R Z6958 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3823,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1288,Z5103,Z1288,Z1288⟩,⟨Z2196,Z5577,Z2196,Z2196⟩,⟨(R Z2885 u64 64),(R (R Z7226 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u79 Z637 79),Z4224,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1473,(R Z5219 u91 91),Z1473,Z1473⟩,⟨Z2353,(R Z5785 u106 106),Z2353,Z2353⟩,⟨(R Z3074 u64 64),Z7501,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z932,Z4418,Z932,Z932⟩,⟨Z1805,Z5356,Z1805,Z1805⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6545 u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3417,Z7668,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3696,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1153,Z4681,Z1153,Z1153⟩,⟨(R Z2053 u39 39),(R Z5491 u91 91),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2742 117),Z7020,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3861,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1322,Z5135,Z1322,Z1322⟩,⟨Z2235,Z5674,Z2235,Z2235⟩,⟨(R u57 Z2927 57),(R Z7303 u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z743 79),Z4286,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z5268 u106 106),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R (R Z2423 u15 15) u39 39),Z5817,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7531,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z976 4),Z4509,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1853 68),Z5386,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2611,Z6745,Z2611,Z2611⟩,⟨Z3475,(R Z7735 u94 94),Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3489,(R Z7744 u94 94),(R u1 Z7 1)⟩,⟨(R u4 Z986 4),(R Z4555 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1862 68),Z5392,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2635,Z6801,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z174 68),Z3713,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1162,Z4692,Z1162,Z1162⟩,⟨(R u103 Z2060 103),(R Z5499 u91 91),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2751 117),(R (R Z7033 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3868,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1335 u94 94),(R Z5151 u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2240,Z5681,Z2240,Z2240⟩,⟨(R u121 Z2933 121),Z7379,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z748 79),Z4301,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u79 Z1593 79),(R Z5273 u106 106),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u79 Z2431 79),Z5823,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128),Z7540,(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3548,(R (R Z7775 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u53 Z1032 53),(R Z4574 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1917 117),Z5412,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2671,(R Z6846 u94 94),Z2671,Z2671⟩⟩,⟨⟨(R Z254 u14 14),Z3741,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1212,(R Z5058 u91 91),Z1212,Z1212⟩,⟨(R u121 Z2123 121),(R Z5543 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u117 Z2787 117) 126),(R (R Z7127 u64 64) u128 128),(R u126 (R u117 Z2787 117) 126),(R u126 (R u117 Z2787 117) 126)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4130 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1367,Z5173,Z1367,Z1367⟩,⟨Z2275,Z5702,Z2275,Z2275⟩,⟨(R u121 Z2974 121),(R Z7430 u80 80),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4352 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z5297,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2455,Z5846,Z2455,Z2455⟩,⟨Z3323,Z7601,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3589,(R (R Z7816 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1084,Z4620,Z1084,Z1084⟩,⟨Z1963,(R Z5448 u91 91),Z1963,Z1963⟩,⟨Z2698,(R (R Z6916 u64 64) u128 128),Z2698,Z2698⟩⟩,⟨⟨(R u4 Z341 4),Z3787,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1244 57),Z5084,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2157,Z5563,Z2157,Z2157⟩,⟨(R u117 Z2845 117),(R Z7190 u80 80),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z618,Z4188,Z618,Z618⟩,⟨(R Z1444 u91 91),(R Z5198 u106 106),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2319,(R Z5769 u106 106),Z2319,Z2319⟩,⟨(R u121 Z3027 121),(R (R (R Z7467 u64 64) u80 80) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z899,Z4395,Z899,Z899⟩,⟨(R Z1763 u106 106),(R Z5330 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2502 u80 80),(R Z6313 u80 80),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3375,(R Z7647 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3642,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1124 u94 94),Z4653,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u103 Z2025 103),(R Z5478 u91 91),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2728 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3830,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1296,Z5109,Z1296,Z1296⟩,⟨Z2212,Z5585,Z2212,Z2212⟩,⟨(R Z2907 u128 128),(R (R Z7247 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u78 Z683 78),Z4242,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5227,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u78 Z2383 78),Z5793,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3086,(R Z7512 u94 94),Z3086,Z3086⟩⟩,⟨⟨Z942,(R Z4476 u106 106),Z942,Z942⟩,⟨(R u4 Z1825 4),(R Z5373 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2584,Z6573,Z2584,Z2584⟩,⟨Z3425,(R (R Z7681 u64 64) u128 128),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3503,(R (R (R Z7753 u64 64) u94 94) u128 128),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),(R Z4559 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1879 53),Z5397,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2649,Z6818,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z181 1),Z3719,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1177,Z4697,Z1177,Z1177⟩,⟨(R u103 Z2065 103),(R Z5505 u91 91),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2756 53),(R (R Z7052 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3882,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1340 u94 94),(R Z5156 u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2244,Z5686,Z2244,Z2244⟩,⟨(R u121 Z2942 121),(R Z7403 u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),Z4309,(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),Z5278,(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨(R u103 (R u79 Z2436 79) 103),Z5828,(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,⟨(R Z3232 u64 64),(R (R Z7556 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3568,Z7787,(R u65 Z34 65)⟩,⟨(R u117 Z1056 117),(R Z4579 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1935,(R (R Z5421 u91 91) u106 106),Z1935,Z1935⟩,⟨Z2679,(R (R Z6855 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨Z281,Z3759,Z281,Z281⟩,⟨(R u96 Z1217 96),Z5065,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2131 u106 106),(R Z5547 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2807 53),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4142,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1403,Z5178,Z1403,Z1403⟩,⟨(R Z2290 u106 106),(R Z5754 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2981 121),(R Z7439 u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4356 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z5303,Z1712,Z1712⟩,⟨Z2463,Z5853,Z2463,Z2463⟩,⟨Z3335,(R (R Z7611 u64 64) u128 128),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3595,(R (R Z7839 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1093,Z4628,Z1093,Z1093⟩,⟨Z1971,(R Z5453 u91 91),Z1971,Z1971⟩,⟨Z2710,(R Z6933 u80 80),Z2710,Z2710⟩⟩,⟨⟨(R u4 Z351 4),Z3799,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1254 57),(R Z5090 u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2162,Z5568,Z2162,Z2162⟩,⟨Z2859,(R Z7195 u80 80),Z2859,Z2859⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4197,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1458,Z5207,Z1458,Z1458⟩,⟨(R Z2342 u125 125),(R Z5774 u106 106),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u121 Z3039 121),(R (R (R Z7478 u64 64) u80 80) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z914,Z4402,Z914,Z914⟩,⟨(R Z1788 u39 39),Z5335,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6477,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3382,Z7653,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3651,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1129,Z4663,Z1129,Z1129⟩,⟨(R u103 Z2029 103),(R Z5483 u91 91),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2734 53),Z7004,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3839,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1305,(R Z5128 u106 106),Z1305,Z1305⟩,⟨Z2219,(R Z5666 u106 106),Z2219,Z2219⟩,⟨(R Z2911 u128 128),(R (R Z7264 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),Z4258,(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),Z5231,(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z5799,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3094,(R (R Z7521 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R Z964 u91 91),Z4493,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1833 4),(R Z5377 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2601,(R (R Z6705 u64 64) u128 128),Z2601,Z2601⟩,⟨Z3441,(R Z7689 u94 94),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,(R Z7763 u94 94),(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),(R Z4563 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5402,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2661,Z6827,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z206 65),Z3727,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1181,Z4708,Z1181,Z1181⟩,⟨(R u57 Z2086 57),Z5524,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2763 53),(R Z7085 u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3886,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1346,Z5164,Z1346,Z1346⟩,⟨Z2253,Z5690,Z2253,Z2253⟩,⟨Z2946,(R Z7412 u80 80),Z2946,Z2946⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R Z4322 u91 91),(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),Z5286,(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨(R u79 Z2440 79),Z5834,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3237,Z7567,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3575,(R (R Z7796 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4588 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1945,(R Z5426 u91 91),Z1945,Z1945⟩,⟨Z2684,(R (R Z6873 u64 64) u128 128),Z2684,Z2684⟩⟩,⟨⟨(R u79 Z315 79),Z3775,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u96 Z1223 96),(R Z5073 u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2141,Z5552,Z2141,Z2141⟩,⟨(R u53 Z2819 53),Z7149,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z566 4),Z4162,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1418,Z5183,Z1418,Z1418⟩,⟨(R Z2294 u106 106),(R Z5760 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z3002 57),(R (R Z7447 u80 80) u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4374,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1729,(R (R Z5317 u91 91) u106 106),Z1729,Z1729⟩,⟨Z2472,Z5861,Z2472,Z2472⟩,⟨Z3351,Z7625,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3613,(R (R Z7845 u64 64) u128 128),(R u4 Z144 4)⟩,⟨Z1103,Z4635,Z1103,Z1103⟩,⟨(R u103 Z2007 103),(R (R Z5467 u91 91) u106 106),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2716,(R Z6941 u80 80),Z2716,Z2716⟩⟩,⟨⟨(R u68 Z366 68),Z3806,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1279 121),(R Z5096 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2193,Z5573,Z2193,Z2193⟩,⟨(R Z2881 u64 64),(R (R (R Z7201 u64 64) u80 80) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4206,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1469,(R Z5214 u91 91),Z1469,Z1469⟩,⟨Z2348,(R Z5779 u106 106),Z2348,Z2348⟩,⟨Z3068,(R (R (R Z7487 u64 64) u80 80) u128 128),Z3068,Z3068⟩⟩,⟨⟨Z919,Z4409,Z919,Z919⟩,⟨Z1799,(R Z5353 u106 106),Z1799,Z1799⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6517,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3412,Z7662,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3677,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1146,Z4672,Z1146,Z1146⟩,⟨Z2047,(R Z5488 u91 91),Z2047,Z2047⟩,⟨(R u117 Z2738 117),Z7014,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3858,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1313,Z5132,Z1313,Z1313⟩,⟨Z2225,(R Z5671 u106 106),Z2225,Z2225⟩,⟨(R u57 Z2921 57),(R (R Z7286 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4275 u106 106),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1568,Z5251,Z1568,Z1568⟩,⟨Z2404,Z5811,Z2404,Z2404⟩,⟨(R Z3101 u128 128),(R Z7528 u94 94),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z969 u91 91),Z4502,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1838 4),Z5382,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2608,(R (R Z6730 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3470,(R (R Z7717 u64 64) u128 128),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3539,(R (R (R Z7768 u64 64) u94 94) u128 128),(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),(R Z4567 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5407,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2666,(R Z6840 u94 94),Z2666,Z2666⟩⟩,⟨⟨Z225,Z3735,Z225,Z225⟩,⟨(R Z1203 u32 32),Z4720,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2095 57),Z5528,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2783 117),(R (R Z7094 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u79 Z532 79),Z3962,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1358,Z5168,Z1358,Z1358⟩,⟨Z2267,Z5695,Z2267,Z2267⟩,⟨(R u57 Z2954 57),(R (R Z7424 u80 80) u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z4342 u91 91),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u1 Z1677 1),Z5292,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u103 (R u79 Z2445 79) 103),Z5840,(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7586,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3582,Z7806,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1070,Z4610,Z1070,Z1070⟩,⟨Z1950,(R (R Z5444 u91 91) u106 106),Z1950,Z1950⟩,⟨Z2693,(R (R Z6900 u64 64) u128 128),Z2693,Z2693⟩⟩,⟨⟨Z334,Z3782,Z334,Z334⟩,⟨Z1231,Z5079,Z1231,Z1231⟩,⟨Z2149,Z5559,Z2149,Z2149⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z7171 u64 64) u128 128),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4174,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1432 96),Z5189,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2310,(R Z5764 u106 106),Z2310,Z2310⟩,⟨(R u57 Z3012 57),(R Z7454 u80 80),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z885,Z4388,Z885,Z885⟩,⟨Z1744,(R Z5323 u91 91),Z1744,Z1744⟩,⟨Z2481,Z5870,Z2481,Z2481⟩,⟨Z3357,Z7635,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3633,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1115,Z4646,Z1115,Z1115⟩,⟨(R u103 Z2012 103),(R Z5473 u91 91),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2724 53),Z6967,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3826,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1289,(R Z5105 u106 106),Z1289,Z1289⟩,⟨Z2198,Z5578,Z2198,Z2198⟩,⟨Z2891,Z7229,Z2891,Z2891⟩⟩,⟨⟨(R u79 Z638 79),Z4226,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1485,(R Z5221 u91 91),Z1485,Z1485⟩,⟨Z2359,(R Z5787 u106 106),Z2359,Z2359⟩,⟨(R Z3075 u64 64),Z7507,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z935,Z4420,Z935,Z935⟩,⟨(R u103 Z1808 103),Z5357,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2560,(R Z6549 u94 94),Z2560,Z2560⟩,⟨Z3418,Z7671,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3707,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1155,Z4682,Z1155,Z1155⟩,⟨(R Z2055 u39 39),(R Z5493 u91 91),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2744 117),(R (R Z7021 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z440,Z3862,Z440,Z440⟩,⟨Z1328,Z5137,Z1328,Z1328⟩,⟨Z2236,Z5676,Z2236,Z2236⟩,⟨(R u57 Z2928 57),Z7315,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z744 79),Z4290,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u96 Z1583 96),(R Z5269 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R Z2426 u15 15) u39 39),Z5818,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7535,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z978 4),Z4510,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1854 68),Z5387,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2613,(R (R Z6747 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3477,(R Z7737 u94 94),Z3477,Z3477⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3491,(R Z7746 u94 94),(R u1 Z11 1)⟩,⟨(R u4 Z987 4),(R Z4556 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1863 68),Z5393,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2639,Z6803,Z2639,Z2639⟩⟩,⟨⟨Z175,Z3715,Z175,Z175⟩,⟨Z1165,Z4693,Z1165,Z1165⟩,⟨(R u103 Z2061 103),(R Z5500 u91 91),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z7035 u64 64) u128 128),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R Z466 u14 14),Z3875,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1336 u94 94),(R Z5152 u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2241,Z5682,Z2241,Z2241⟩,⟨(R u121 Z2934 121),Z7388,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z749 79),Z4302,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u79 Z1595 79),(R Z5274 u106 106),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u103 Z2432 103),Z5824,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128),Z7542,(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,Z7778,(R u65 Z31 65)⟩,⟨(R u53 Z1038 53),(R Z4576 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1924,Z5414,Z1924,Z1924⟩,⟨Z2673,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R u78 Z263 78),Z3750,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u96 Z1213 96),Z5059,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2125 121),(R Z5544 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u117 Z2788 117) 126),(R Z7132 u94 94),(R u126 (R u117 Z2788 117) 126),(R u126 (R u117 Z2788 117) 126)⟩⟩,⟨⟨(R u4 Z554 4),Z4134,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1394,Z5174,Z1394,Z1394⟩,⟨Z2276,Z5704,Z2276,Z2276⟩,⟨(R u121 Z2976 121),(R Z7432 u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4353 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),Z5299,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2458,Z5847,Z2458,Z2458⟩,⟨Z3327,Z7603,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3591,(R (R Z7817 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1087,Z4622,Z1087,Z1087⟩,⟨Z1965,(R Z5449 u91 91),Z1965,Z1965⟩,⟨Z2703,Z6928,Z2703,Z2703⟩⟩,⟨⟨(R u4 Z345 4),Z3789,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1248 57),Z5085,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2159,Z5565,Z2159,Z2159⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7191 u80 80),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z619,Z4190,Z619,Z619⟩,⟨Z1447,Z5200,Z1447,Z1447⟩,⟨Z2320,(R Z5770 u106 106),Z2320,Z2320⟩,⟨(R u121 Z3028 121),(R Z7470 u80 80),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z908,Z4396,Z908,Z908⟩,⟨(R Z1764 u106 106),Z5332,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6321 u80 80),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3376,(R Z7649 u94 94),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3644,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1126 u94 94),Z4657,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u103 Z2026 103),(R Z5480 u91 91),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2729 53),(R (R Z6991 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3833,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1299,Z5111,Z1299,Z1299⟩,⟨Z2213,(R Z5663 u106 106),Z2213,Z2213⟩,⟨Z2908,(R Z7253 u94 94),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z685 78),Z4243,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1499 u125 125),Z5228,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z5795,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3088,Z7514,Z3088,Z3088⟩⟩,⟨⟨Z944,Z4489,Z944,Z944⟩,⟨(R u4 Z1827 4),(R Z5374 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2585,Z6581,Z2585,Z2585⟩,⟨Z3427,(R (R Z7684 u64 64) u128 128),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3505,(R (R (R Z7758 u64 64) u94 94) u128 128),(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),(R Z4560 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1881 53),Z5398,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2658,Z6824,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z186 1),Z3722,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1178,Z4698,Z1178,Z1178⟩,⟨(R u103 Z2066 103),(R Z5507 u91 91),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2757 53),(R Z7068 u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z493,Z3883,Z493,Z493⟩,⟨Z1342,Z5157,Z1342,Z1342⟩,⟨Z2245,Z5687,Z2245,Z2245⟩,⟨(R u121 Z2943 121),(R Z7404 u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z4310,(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),Z5282,(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨(R u79 Z2437 79),Z5829,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R Z3233 u64 64),(R (R Z7560 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3570,Z7789,Z35⟩,⟨(R u117 Z1058 117),(R Z4580 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1937,(R Z5423 u91 91),Z1937,Z1937⟩,⟨Z2680,Z6857,Z2680,Z2680⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3760,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u96 Z1219 96),Z5066,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2137,(R Z5548 u106 106),Z2137,Z2137⟩,⟨(R u53 Z2808 53),Z7137,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4143,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1404,Z5179,Z1404,Z1404⟩,⟨(R Z2291 u106 106),(R Z5755 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z2999,(R (R (R Z7443 u64 64) u80 80) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z843 65),(R Z4358 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1717,Z5307,Z1717,Z1717⟩,⟨Z2465,Z5856,Z2465,Z2465⟩,⟨Z3337,Z7613,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3596,(R (R Z7841 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1098,Z4629,Z1098,Z1098⟩,⟨Z1974,(R (R Z5464 u91 91) u106 106),Z1974,Z1974⟩,⟨Z2713,(R Z6934 u80 80),Z2713,Z2713⟩⟩,⟨⟨(R u4 Z352 4),Z3801,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1268 121),(R (R Z5092 u91 91) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,Z5569,Z2189,Z2189⟩,⟨Z2865,(R Z7197 u80 80),Z2865,Z2865⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4198,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1459,(R Z5208 u91 91),Z1459,Z1459⟩,⟨(R Z2345 u125 125),(R Z5775 u106 106),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3052,(R Z7479 u80 80),Z3052,Z3052⟩⟩,⟨⟨Z915,Z4404,Z915,Z915⟩,⟨(R Z1790 u39 39),Z5336,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6489 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3384,Z7656,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3671,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1134,Z4664,Z1134,Z1134⟩,⟨Z2030,(R Z5484 u91 91),Z2030,Z2030⟩,⟨(R u53 Z2735 53),Z7005,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3840,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1310,Z5129,Z1310,Z1310⟩,⟨Z2220,(R Z5667 u106 106),Z2220,Z2220⟩,⟨(R u57 Z2914 57),(R (R Z7277 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4266,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1553,Z5232,Z1553,Z1553⟩,⟨(R u126 (R u78 Z2394 78) 126),Z5801,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3098,(R Z7523 u94 94),Z3098,Z3098⟩⟩,⟨⟨Z966,Z4498,Z966,Z966⟩,⟨(R u4 Z1834 4),(R Z5378 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2602,(R Z6716 u80 80),Z2602,Z2602⟩,⟨Z3445,(R Z7692 u94 94),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3534,(R (R (R Z7765 u64 64) u94 94) u128 128),(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),(R Z4564 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1903 117),Z5403,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2662,(R (R Z6828 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z207 65),Z3729,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1182,Z4709,Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z5525,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2780 117),Z7087,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z517,(R Z3914 u91 91),Z517,Z517⟩,⟨Z1347,Z5165,Z1347,Z1347⟩,⟨Z2254,Z5692,Z2254,Z2254⟩,⟨(R u57 Z2948 57),(R Z7418 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4330 u91 91) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1659,Z5288,Z1659,Z1659⟩,⟨(R u103 Z2441 103),Z5836,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7574,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3577,Z7797,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1065 117),Z4592,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1946,(R Z5427 u91 91),Z1946,Z1946⟩,⟨Z2690,Z6874,Z2690,Z2690⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z3776,(R u103 (R u79 Z316 79) 103),(R u103 (R u79 Z316 79) 103)⟩,⟨Z1224,Z5074,Z1224,Z1224⟩,⟨Z2143,Z5554,Z2143,Z2143⟩,⟨(R u53 Z2821 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z574 68),Z4166,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1419 u32 32),Z5184,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2295,(R Z5761 u106 106),Z2295,Z2295⟩,⟨(R u57 Z3003 57),(R (R Z7449 u80 80) u94 94),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z864,Z4376,Z864,Z864⟩,⟨Z1734,(R Z5319 u91 91),Z1734,Z1734⟩,⟨(R Z2475 u64 64),Z5863,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3352,(R (R Z7626 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3620,(R (R Z7847 u64 64) u128 128),(R u4 Z145 4)⟩,⟨Z1105,Z4636,Z1105,Z1105⟩,⟨(R u103 Z2008 103),(R (R Z5469 u91 91) u106 106),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2717,(R Z6944 u80 80),Z2717,Z2717⟩⟩,⟨⟨(R u68 Z367 68),Z3808,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1280 121),(R Z5098 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,Z5574,Z2194,Z2194⟩,⟨Z2882,Z7210,Z2882,Z2882⟩⟩,⟨⟨(R u78 Z633 78),(R Z4214 u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1471,(R Z5215 u91 91),Z1471,Z1471⟩,⟨Z2349,(R Z5782 u106 106),Z2349,Z2349⟩,⟨Z3072,Z7492,Z3072,Z3072⟩⟩,⟨⟨Z922,Z4410,Z922,Z922⟩,⟨(R u103 Z1802 103),Z5354,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6529 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3413,Z7665,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3691,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1151,Z4673,Z1151,Z1151⟩,⟨Z2050,(R Z5489 u91 91),Z2050,Z2050⟩,⟨(R u117 Z2740 117),(R (R Z7015 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3859,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1316,Z5133,Z1316,Z1316⟩,⟨Z2230,Z5672,Z2230,Z2230⟩,⟨(R u57 Z2922 57),(R (R Z7292 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),Z4282,(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨Z1571,Z5252,Z1571,Z1571⟩,⟨Z2407,Z5813,Z2407,Z2407⟩,⟨(R Z3103 u128 128),(R Z7529 u94 94),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z970,Z4503,Z970,Z970⟩,⟨(R u68 Z1848 68),Z5383,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2609,Z6736,Z2609,Z2609⟩,⟨Z3471,(R (R Z7722 u64 64) u128 128),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3540,Z7770,(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),(R Z4568 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5408,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2667,(R Z6843 u94 94),Z2667,Z2667⟩⟩,⟨⟨Z228,Z3737,Z228,Z228⟩,⟨(R Z1207 u32 32),Z4726,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2100 57),Z5529,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u117 Z2784 117) 126),(R (R Z7117 u64 64) u128 128),(R u126 (R u117 Z2784 117) 126),(R u126 (R u117 Z2784 117) 126)⟩⟩,⟨⟨(R Z543 u91 91),Z4122,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1359,Z5169,Z1359,Z1359⟩,⟨Z2268,Z5697,Z2268,Z2268⟩,⟨(R u57 Z2955 57),(R Z7426 u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R Z4343 u91 91),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1680,Z5293,Z1680,Z1680⟩,⟨(R u79 Z2446 79),Z5842,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R Z3263 u125 125),(R Z7588 u94 94),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3583,(R (R Z7807 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1076,Z4611,Z1076,Z1076⟩,⟨Z1954,(R Z5445 u91 91),Z1954,Z1954⟩,⟨Z2694,(R Z6902 u80 80),Z2694,Z2694⟩⟩,⟨⟨(R u4 Z335 4),Z3783,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1235,Z5080,Z1235,Z1235⟩,⟨Z2151,Z5560,Z2151,Z2151⟩,⟨(R u117 Z2836 117),Z7184,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4177,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1433 96),Z5191,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2313,(R Z5765 u106 106),Z2313,Z2313⟩,⟨(R u57 Z3014 57),(R Z7457 u80 80),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z887,Z4392,Z887,Z887⟩,⟨(R Z1760 u106 106),(R Z5324 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2485,Z5993,Z2485,Z2485⟩,⟨Z3359,Z7641,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3635,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1118,Z4648,Z1118,Z1118⟩,⟨(R u103 Z2013 103),(R Z5474 u91 91),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2725 53),(R (R Z6970 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3827,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1290,Z5106,Z1290,Z1290⟩,⟨Z2204,Z5580,Z2204,Z2204⟩,⟨Z2897,Z7233,Z2897,Z2897⟩⟩,⟨⟨(R u79 Z639 79),Z4230,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5223,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 Z2377 126),Z5789,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3076,Z7509,Z3076,Z3076⟩⟩,⟨⟨Z938,(R Z4473 u106 106),Z938,Z938⟩,⟨Z1815,Z5359,Z1815,Z1815⟩,⟨Z2576,(R (R (R Z6565 u64 64) u94 94) u128 128),Z2576,Z2576⟩,⟨Z3420,(R (R Z7672 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3708,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1158,Z4683,Z1158,Z1158⟩,⟨(R u103 Z2057 103),(R Z5495 u91 91),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 Z2745 117),(R (R Z7026 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z450,Z3863,Z450,Z450⟩,⟨Z1329,(R Z5148 u106 106),Z1329,Z1329⟩,⟨Z2237,Z5677,Z2237,Z2237⟩,⟨(R u57 Z2929 57),(R (R Z7331 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z745 79),Z4291,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5270 u106 106),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2428,Z5819,Z2428,Z2428⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7536,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z980 4),Z4511,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1857 68),Z5389,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2622,(R Z6781 u80 80),Z2622,Z2622⟩,⟨Z3479,(R Z7738 u94 94),Z3479,Z3479⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32551 ok32551)
