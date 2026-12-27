import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s34696 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 2056379) (lf 103364025614356) (lf 155659)) (node (lf 87971601793166) (lf 927853682484691020) (lf 87971601793166) (lf 87971601793166)) (node (lf 8389107765) (lf 8486529190285791756334) (lf 8389107765) (lf 8389107765)) (node (lf 52232909938719) (lf 9298194966416557129828) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 1006739467) (lf 3178809) (lf 127554087092256) (lf 1006739467)) (node (lf 3825606697) (lf 1135026961791287386) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489704943750) (lf 8412634134196832010298) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642343) (lf 15234940950) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1543675923) (lf 3375473) (lf 1044953867785846872) (lf 1543675923)) (node (lf 91277957943849737030778894) (lf 8412679154799943008286) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644900102929465358) (lf 9298140910026889052236) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177957) (lf 972880880249536572) (lf 16175177957) (lf 16175177957))) (node (node (lf 85232590957989897410068490) (lf 1026915281966759980) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 134702591025317) (lf 9150548925446248644652) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748167) (lf 138553498501216) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023635) (lf 101164465455116) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1597579) (lf 17114808566) (lf 720658407912374294) (lf 1597579)) (node (lf 2617548835) (lf 1035941172919189582) (lf 2617548835) (lf 2617548835)) (node (lf 1432179320012783646) (lf 9150422829054728552500) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 53332689952801) (lf 1022399588180606988) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 112711552835723) (lf 3260741) (lf 96768163708966) (lf 112711552835723)) (node (lf 3959808043) (lf 1144040758115811430) (lf 3959808043) (lf 3959808043)) (node (lf 14027399365) (lf 139650460008506) (lf 14027399365) (lf 14027399365)) (node (lf 132506789388489) (lf 1022407286104293408) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 83572884127876) (lf 3187075) (lf 83572884127876) (lf 83572884127876)) (node (lf 62125695688721) (lf 9372026940224896368670) (lf 62125695688721) (lf 62125695688721)) (node (lf 62128917192783) (lf 9372062994310682837068) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927727) (lf 124807858077766) (lf 7449927727) (lf 7449927727))) (node (node (lf 270363) (lf 11678031918) (lf 270363) (lf 270363)) (node (lf 135252279705750) (lf 9298276000423524368428) (lf 135252279705750) (lf 135252279705750)) (node (lf 12691792317210438467608) (lf 139654889193596) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16980582645) (lf 666610816484802574) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 319495) (lf 3244303) (lf 90170288537626) (lf 319495)) (node (lf 125905692598437) (lf 15436128358) (lf 125905692598437) (lf 125905692598437)) (node (lf 13624729795) (lf 136351522422836) (lf 13624729795) (lf 13624729795)) (node (lf 1892579) (lf 1022399588314824718) (lf 1892579) (lf 1892579))) (node (node (lf 96217938911371) (lf 3473751) (lf 103366441533496) (lf 96217938911371)) (node (lf 33538393350157) (lf 94568603549726) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893198019) (lf 9372026955618059157562) (lf 13893198019) (lf 13893198019)) (node (lf 892971) (lf 1022413883442593828) (lf 892971) (lf 892971))) (node (node (lf 14429642899) (lf 774706006252159006) (lf 14429642899) (lf 14429642899)) (node (lf 16174686353) (lf 7527109346167288709164) (lf 16174686353) (lf 16174686353)) (node (lf 132505178579145) (lf 8486484171881704013902) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510992464) (lf 5903597691702104670220) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 499725) (lf 12080685108) (lf 499725) (lf 499725)) (node (lf 2039993) (lf 8855355985369596788782) (lf 2039993) (lf 2039993)) (node (lf 1794139) (lf 9298239994716249522262) (lf 1794139) (lf 1794139)) (node (lf 16712130775) (lf 90169483231246) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1106053) (lf 3195173) (lf 10335535130) (lf 1106053)) (node (lf 11745435815) (lf 981902375571374166) (lf 11745435815) (lf 11745435815)) (node (lf 56630687948871) (lf 9371954894725486215220) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 1022425976996937748) (lf 1892455) (lf 1892455))) (node (node (lf 5435957261) (lf 3490145) (lf 127555966140476) (lf 5435957261)) (node (lf 130304007577741) (lf 7896134291938117009438) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 126457528238156) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859755) (lf 16845684774) (lf 1859755) (lf 1859755))) (node (node (lf 12416393367) (lf 1144001175831429150) (lf 12416393367) (lf 12416393367)) (node (lf 12550824083) (lf 9298077842039919706156) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 126458199326806) (lf 14430134467) (lf 14430134467)) (node (lf 974965) (lf 6936669403027247153164) (lf 974965) (lf 974965))) (node (node (lf 52228882915343) (lf 918836587625283642) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399648923) (lf 8043744282121173909550) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389402701) (lf 9371981937213971415130) (lf 8389402701) (lf 8389402701)) (node (lf 136905641238713) (lf 82473304375316) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 548883) (lf 1139548161054703804) (lf 891794096388620308) (lf 548883)) (node (lf 6509830175) (lf 13691314252) (lf 6509830175) (lf 6509830175)) (node (lf 16980091067) (lf 9298239972726016966702) (lf 16980091067) (lf 16980091067)) (node (lf 69825364418639) (lf 9298276031209849946212) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 10403029131) (lf 3359035) (lf 101166076067876) (lf 10403029131)) (node (lf 11879653543) (lf 1035951068523839584) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 113262180548666) (lf 5973286983) (lf 5973286983)) (node (lf 66527500738601) (lf 1022407285701640218) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403094675) (lf 3482023) (lf 10403094675) (lf 10403094675)) (node (lf 131403519221927) (lf 8265123216608507674654) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405666967751) (lf 8855446073854818779212) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484325) (lf 12617277500) (lf 16980484325) (lf 16980484325))) (node (node (lf 120407194820747) (lf 1116987274648551468) (lf 120407194820747) (lf 120407194820747)) (node (lf 9002857885867424759972) (lf 8855419034664868462636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 136354743648356) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056371) (lf 103363488743436) (lf 2056371) (lf 2056371)))) (node (node (node (lf 7158066364012550996100) (lf 3195139) (lf 96767089967126) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 1144027563506122759) (lf 12013838499) (lf 12013838499)) (node (lf 12416589985) (lf 7896125296833490157620) (lf 12416589985) (lf 12416589985)) (node (lf 53332287299617) (lf 1022408384273760268) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 918828891447050372) (lf 3260743) (lf 11140579366) (lf 918828891447050372)) (node (lf 12550774955) (lf 1135039056553410672) (lf 12550774955) (lf 12550774955)) (node (lf 15638077641) (lf 9150548933142830039098) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803273) (lf 1022420480244023328) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1237015) (lf 3416479) (lf 1237015) (lf 1237015)) (node (lf 97318524526761) (lf 7895990184446622285868) (lf 97318524526761) (lf 97318524526761)) (node (lf 101553901350691461298454544) (lf 123159127523406) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194343) (lf 124808529166416) (lf 16175194343) (lf 16175194343))) (node (node (lf 4093861901) (lf 1008901983103090734) (lf 4093861901) (lf 4093861901)) (node (lf 1515577) (lf 98967723868206) (lf 1515577) (lf 1515577)) (node (lf 136904298930391) (lf 8855419057754612645974) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980549813) (lf 675618013592076302) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1368199) (lf 3178773) (lf 96767358402586) (lf 1368199)) (node (lf 8412490009117514285188) (lf 16643981317) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 8265105214304626065460) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 78071970119694) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 6420178585566483398790) (lf 3342681) (lf 12348801080) (lf 6420178585566483398790)) (node (lf 90673421238059478307651596) (lf 6862999530218191224862) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698504331) (lf 113263388508236) (lf 14698504331) (lf 14698504331)) (node (lf 614443) (lf 1022424878559035428) (lf 614443) (lf 614443))) (node (node (lf 1677910037) (lf 837756401035460638) (lf 1677910037) (lf 1677910037)) (node (lf 3557187619) (lf 8264979109117012951084) (lf 3557187619) (lf 3557187619)) (node (lf 132506252353737) (lf 9371927887421373104206) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074449) (lf 5682263784414951669772) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 34636831121435) (lf 981883683739484212) (lf 34636831121435) (lf 34636831121435)) (node (lf 16711622837) (lf 8265069182209072152622) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825607806998102042) (lf 9372081014206750490710) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2089207) (lf 101164599672846) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1646727) (lf 3326247) (lf 96767761055776) (lf 1646727)) (node (lf 127005338427555) (lf 1026938371845161046) (lf 127005338427555) (lf 127005338427555)) (node (lf 113812943986883) (lf 9298194940028278063156) (lf 113812943986883) (lf 113812943986883)) (node (lf 108203214755541699262988326) (lf 16845537300) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 9731956877) (lf 3424613) (lf 13959299134) (lf 9731956877)) (node (lf 6936768500368374268044) (lf 9371873817837565493278) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707800064226900869260) (lf 139651667968076) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224444023323630321834) (lf 1022435874480783408) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14563877013) (lf 810742499986800684) (lf 14563877013) (lf 14563877013)) (node (lf 33538930286613) (lf 9298086849239174463532) (lf 33538930286613) (lf 33538930286613)) (node (lf 981902380672499858) (lf 139652339056726) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974899) (lf 6936696424625011425292) (lf 974899) (lf 974899))) (node (node (lf 52231030431767) (lf 981886982274367546) (lf 52231030431767) (lf 52231030431767)) (node (lf 1126003273486385306) (lf 9298122879135705120814) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 53332690034775) (lf 9372063002007264231514) (lf 53332690034775) (lf 53332690034775)) (node (lf 1121531563521802424) (lf 693635712783958036) (lf 1121531563521802424) (lf 1121531563521802424))))) (node (node (node (node (lf 1335429) (lf 69826438225983) (lf 972858889681436692) (lf 1335429)) (node (lf 123705863954585) (lf 1080976069815566412) (lf 123705863954585) (lf 123705863954585)) (node (lf 16980091061) (lf 9372080992216517935150) (lf 16980091061) (lf 16980091061)) (node (lf 105784551419033653416149022) (lf 9372026979807314968678) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 11476787339) (lf 3506491) (lf 90166262218788) (lf 11476787339)) (node (lf 12416524453) (lf 1080989263820882020) (lf 12416524453) (lf 12416524453)) (node (lf 7047028805) (lf 117660227125306) (lf 7047028805) (lf 7047028805)) (node (lf 128108608659657) (lf 1130506870898262042) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 12013723795) (lf 3424627) (lf 12013723795) (lf 12013723795)) (node (lf 1071953480082866342) (lf 9371927861033094037534) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1071971074416656582) (lf 9298185946023162839116) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16980484269) (lf 127558583386174) (lf 16980484269) (lf 16980484269))) (node (node (lf 837756402512576650) (lf 1144008872412823596) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9002857885867424645268) (lf 8855446056262632734764) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 972895731106496662) (lf 136354877866086) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 9224480056518695862450) (lf 107761535320076) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 303109) (lf 3383707) (lf 114359276273686) (lf 303109)) (node (lf 29140078338083) (lf 14630821978) (lf 29140078338083) (lf 29140078338083)) (node (lf 12617908384) (lf 113261777895476) (lf 12617908384) (lf 12617908384)) (node (lf 123709555343520) (lf 124803965501452) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 43433863553039) (lf 3457359) (lf 103365904662576) (lf 43433863553039)) (node (lf 11745452171) (lf 1144046255808168048) (lf 11745452171) (lf 11745452171)) (node (lf 6107537483) (lf 9298140900131284402234) (lf 6107537483) (lf 6107537483)) (node (lf 8855486620552901755048) (lf 1022431475360464928) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10256777031044749778950) (lf 3359103) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 11879702673) (lf 7600869300864496861228) (lf 11879702673) (lf 11879702673)) (node (lf 132505178595533) (lf 136353267253326) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114718439) (lf 124809066037336) (lf 17114718439) (lf 17114718439))) (node (node (lf 4093911061) (lf 1116988374160179246) (lf 4093911061) (lf 4093911061)) (node (lf 11511308765289616048152) (lf 9297969756748374245422) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136904298930377) (lf 8486511197877514797142) (lf 136904298930377) (lf 136904298930377)) (node (lf 8523817079) (lf 5903651735997144842254) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 335879) (lf 3227927) (lf 103364428267546) (lf 335879)) (node (lf 1368103) (lf 16912449541) (lf 1368103) (lf 1368103)) (node (lf 918844288368394372) (lf 8486484157588052852788) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 130307766132901) (lf 1022399588717477908) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 7600842271574514024582) (lf 3473755) (lf 1044938474622795836) (lf 7600842271574514024582)) (node (lf 103915460059301) (lf 102265185058846) (lf 103915460059301) (lf 103915460059301)) (node (lf 42336231399437) (lf 8412643151291691417676) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056429) (lf 15235055652) (lf 2056429) (lf 2056429))) (node (node (lf 2214797333) (lf 10604306462) (lf 2214797333) (lf 2214797333)) (node (lf 1482931) (lf 9371783753541599313964) (lf 1482931) (lf 1482931)) (node (lf 8855378520966094717072) (lf 9371981930616901648462) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507057660081) (lf 6936642381429482881036) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 52229017165847) (lf 1026919680147488820) (lf 52229017165847) (lf 52229017165847)) (node (lf 1531963) (lf 119858445107246) (lf 1531963) (lf 1531963)) (node (lf 1126020317460381850) (lf 9371954915616207143002) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2039929) (lf 9529966606) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1646725) (lf 3457325) (lf 846764697184600096) (lf 1646725)) (node (lf 1384489) (lf 1135024762163740679) (lf 1384489) (lf 1384489)) (node (lf 118211393151171) (lf 9298276004821570879540) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407143297191) (lf 1022408384944848918) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10805715085) (lf 3408231) (lf 114362363281476) (lf 10805715085)) (node (lf 8707709974640019669132) (lf 125354929586206) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695823) (lf 8855401037858544992332) (lf 1695823) (lf 1695823)) (node (lf 7584194637) (lf 16845766704) (lf 7584194637) (lf 7584194637))) (node (node (lf 7969822190145161576596) (lf 918828891043889196) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 93091568025196665124454420) (lf 123156845821996) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232775721031) (lf 131956025983066) (lf 52232775721031) (lf 52232775721031)) (node (lf 111830139851395718072385586) (lf 7231862344203410636812) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 86441664369572064459407374) (lf 1026922978682372154) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 33539064504365) (lf 9150566940944269787182) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690001999) (lf 9298185957018279116896) (lf 53332690001999) (lf 53332690001999)) (node (lf 2056315) (lf 720657310548230164) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1335431) (lf 14093884496544365527102) (lf 5903651740395191353366) (lf 1335431)) (node (lf 15100813465) (lf 13825531982) (lf 15100813465) (lf 15100813465)) (node (lf 34638576082975) (lf 8043618184630142189620) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510338129) (lf 9372081028500401651824) (lf 6510338129) (lf 6510338129))) (node (node (lf 1155085) (lf 3547567) (lf 114360215797796) (lf 1155085)) (node (lf 15637881001) (lf 1144039658604183652) (lf 15637881001) (lf 15637881001)) (node (lf 13490512069) (lf 126456320278586) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404841) (lf 124804905287706) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7748434236364146507923) (lf 3408249) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1071952929991475342) (lf 9150611968144450551838) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1071971074416623758) (lf 9371981929517390020684) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7584211023) (lf 1044959921273897028) (lf 7584211023) (lf 7584211023))) (node (node (lf 981886983751221386) (lf 837765197262700590) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12013854871) (lf 9298194935630231552044) (lf 12013854871) (lf 12013854871)) (node (lf 1108003719927611542) (lf 138554572243056) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131061) (lf 118756651761676) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1351813) (lf 3260681) (lf 6936696432321592819738) (lf 1351813)) (node (lf 95119098552483) (lf 15033171975) (lf 95119098552483) (lf 95119098552483)) (node (lf 4765294659) (lf 119858847760436) (lf 4765294659) (lf 4765294659)) (node (lf 123709555343520) (lf 1044959917515800588) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 81605370723245044590043142) (lf 3260753) (lf 114361021104176) (lf 81605370723245044590043142)) (node (lf 1417261) (lf 1144050653854679160) (lf 1417261) (lf 1417261)) (node (lf 13893214411) (lf 9298167921729048674362) (lf 13893214411) (lf 13893214411)) (node (lf 909421) (lf 1044959918857977888) (lf 909421) (lf 909421))) (node (node (lf 118208171548823) (lf 3473791) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879686289) (lf 8412526040109193527340) (lf 11879686289) (lf 11879686289)) (node (lf 132506252353743) (lf 8265105228598277226574) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718383) (lf 1859678) (lf 17114718383) (lf 17114718383))) (node (node (lf 499745) (lf 837768495663366196) (lf 499745) (lf 499745)) (node (lf 12416622745) (lf 7600977388355065577518) (lf 12416622745) (lf 12416622745)) (node (lf 1117015867454570648) (lf 8486529212276024311894) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8523800663) (lf 84671925010446) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 598033) (lf 3195163) (lf 936833391197290522) (lf 598033)) (node (lf 88859811084653856798556166) (lf 17046683653) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026932878649892996) (lf 9371927873127721943092) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003074085041039229092) (lf 1022408384810631188) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 3288473615) (lf 3277151) (lf 114361826410556) (lf 3288473615)) (node (lf 97318390243469) (lf 7600977379558972555294) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167947789) (lf 117661435084876) (lf 5167947789) (lf 5167947789)) (node (lf 2056431) (lf 1022420480646676518) (lf 2056431) (lf 2056431))) (node (node (lf 5972959257) (lf 1080950781048127518) (lf 5972959257) (lf 5972959257)) (node (lf 1532083) (lf 8043699245025388494892) (lf 1532083) (lf 1532083)) (node (lf 1728595) (lf 9372081009808703979598) (lf 1728595) (lf 1728595)) (node (lf 8892402629997261095088) (lf 6936651388628737638412) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 17044242358287) (lf 1135006071204577332) (lf 17044242358287) (lf 17044242358287)) (node (lf 94905178124558541550665754) (lf 131953073193006) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794715) (lf 9371972930014716657754) (lf 794715) (lf 794715)) (node (lf 13872496543863466033208) (lf 972855591146553358) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1384601) (lf 3309873) (lf 107762877497376) (lf 1384601)) (node (lf 7046766631) (lf 1144031961552699399) (lf 7046766631) (lf 7046766631)) (node (lf 7896134315035445444742) (lf 112162668904506) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870067985174806694) (lf 1022431474689376278) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14027071633) (lf 3359083) (lf 118760544075846) (lf 14027071633)) (node (lf 26941189316623) (lf 138549069316126) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523106831) (lf 8412697194487219961932) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693613) (lf 15235219512) (lf 7315693613) (lf 7315693613))) (node (node (lf 6107389979) (lf 963864887183458348) (lf 6107389979) (lf 6107389979)) (node (lf 103915996995733) (lf 138550008840236) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232641372183) (lf 125359358771296) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007251) (lf 792710506539778060) (lf 2007251) (lf 2007251))) (node (node (lf 87421577519247) (lf 1135009369605242938) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860077) (lf 8486511175887282241582) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332689936415) (lf 9298240000213807661152) (lf 53332689936415) (lf 53332689936415)) (node (lf 1007675) (lf 90169885884436) (lf 1007675) (lf 1007675)))))) (node (node (node (node (node (lf 286731) (lf 2072701) (lf 81370169196564) (lf 286731)) (node (lf 87971601760398) (lf 13690830853) (lf 87971601760398) (lf 87971601760398)) (node (lf 8389107757) (lf 9298185929530488422446) (lf 8389107757) (lf 8389107757)) (node (lf 69825364451407) (lf 9371981942711529554020) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 1812045835) (lf 3227961) (lf 792723700679311396) (lf 1812045835)) (node (lf 7046832169) (lf 1135026961925505114) (lf 7046832169) (lf 7046832169)) (node (lf 1646665) (lf 8855355991966666555450) (lf 1646665) (lf 1646665)) (node (lf 66527500755017) (lf 16845553686) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1812127763) (lf 3408241) (lf 14496284760) (lf 1812127763)) (node (lf 97318524510375) (lf 8855401012569777553438) (lf 97318524510375) (lf 97318524510375)) (node (lf 100949364644900102929432590) (lf 9371927886321861476428) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980517101) (lf 1022435875286089788) (lf 16980517101) (lf 16980517101))) (node (node (lf 102815008776339) (lf 1035922481221517356) (lf 102815008776339) (lf 102815008776339)) (node (lf 103915996881045) (lf 9298122878036193493036) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748119) (lf 139653010145376) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023603) (lf 846753699920838668) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1335443) (lf 17114808558) (lf 720658410059857942) (lf 1335443)) (node (lf 2885984291) (lf 1117005966346223694) (lf 2885984291) (lf 2885984291)) (node (lf 12685090993) (lf 9297996781644673400884) (lf 12685090993) (lf 12685090993)) (node (lf 6510288977) (lf 1022401787203895308) (lf 6510288977) (lf 6510288977))) (node (node (lf 112711552868493) (lf 3342661) (lf 101166210285606) (lf 112711552868493)) (node (lf 3959775267) (lf 1135039055815114757) (lf 3959775267) (lf 3959775267)) (node (lf 14564270277) (lf 8043744288718243676218) (lf 14564270277) (lf 14564270277)) (node (lf 132506789388457) (lf 1022408385615937568) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 810731505810817156) (lf 3219847) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11215841098488869093392) (lf 9372080983420424912926) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62127843434513) (lf 9372081008709192351820) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735119) (lf 15235334214) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812111373) (lf 11678048302) (lf 1812111373) (lf 1812111373)) (node (lf 1107986675349635222) (lf 9372062976718496792620) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 103972048137830297584074776) (lf 8265123247394833252438) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712114405) (lf 81373390077966) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 581639) (lf 3260687) (lf 8560036932408750424090) (lf 581639)) (node (lf 125906229469349) (lf 15436144742) (lf 125906229469349) (lf 125906229469349)) (node (lf 14161600707) (lf 138550545711156) (lf 14161600707) (lf 14161600707)) (node (lf 1859779) (lf 1022405085873045518) (lf 1859779) (lf 1859779))) (node (node (lf 113810124955787) (lf 3178841) (lf 101161378496568) (lf 113810124955787)) (node (lf 33538124849165) (lf 9297933719155262193694) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698537163) (lf 9298276008120105762874) (lf 14698537163) (lf 14698537163)) (node (lf 909387) (lf 1022418281489170468) (lf 909387) (lf 909387))) (node (node (lf 14429708439) (lf 774706006386376734) (lf 14429708439) (lf 14429708439)) (node (lf 8855234388183685070992) (lf 7600896322462261133356) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132506252353741) (lf 8855419053356566134862) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510992432) (lf 6936615359831718608908) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1302559) (lf 12080021511) (lf 1302559) (lf 1302559)) (node (lf 16711622809) (lf 9298077843139431333934) (lf 16711622809) (lf 16711622809)) (node (lf 6376087627) (lf 9372026971011221946454) (lf 6376087627) (lf 6376087627)) (node (lf 2040055) (lf 91268994875406) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1187975) (lf 3162407) (lf 127553684439066) (lf 1187975)) (node (lf 127005338443943) (lf 1008923970718318597) (lf 127005338443943) (lf 127005338443943)) (node (lf 98530627489893313900199942) (lf 9298185932829023305780) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273252903) (lf 1022435872601735188) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3288604689) (lf 3514795) (lf 936857579513495614) (lf 3288604689)) (node (lf 103915460010125) (lf 8043708244528061857822) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886822541) (lf 131955086458956) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056395) (lf 1022418282294476848) (lf 2056395) (lf 2056395))) (node (node (lf 14563877015) (lf 783720902088310828) (lf 14563877015) (lf 14563877015)) (node (lf 1482805) (lf 9371864818334892130348) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 131955757547606) (lf 14430134419) (lf 14430134419)) (node (lf 958515) (lf 693631314737446924) (lf 958515) (lf 958515))) (node (node (lf 52231030431771) (lf 927843786880041018) (lf 52231030431771) (lf 52231030431771)) (node (lf 103916399583387) (lf 8265105211006091182126) (lf 103916399583387) (lf 103916399583387)) (node (lf 794701) (lf 9298239996915272777818) (lf 794701) (lf 794701)) (node (lf 136904835801273) (lf 5903651739295679725588) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139105000128700) (lf 7969930269934786052116) (lf 77978150488493595035746308)) (node (lf 53328528793617) (lf 1008918475777507404) (lf 53328528793617) (lf 53328528793617)) (node (lf 139100906021045) (lf 9372026949020989390894) (lf 139100906021045) (lf 139100906021045)) (node (lf 52232641437727) (lf 9372063007504822370404) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 11476770955) (lf 3391803) (lf 846766894060372004) (lf 11476770955)) (node (lf 12416524455) (lf 1135030260460388448) (lf 12416524455) (lf 12416524455)) (node (lf 7047028807) (lf 8265069188806141919290) (lf 7047028807) (lf 7047028807)) (node (lf 108807751456828358694338600) (lf 1022408385213284378) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12013707411) (lf 3539313) (lf 12013707411) (lf 12013707411)) (node (lf 131403519221903) (lf 8412697169198452523038) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858267791) (lf 9371954907919625748556) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906676941) (lf 15235252284) (lf 15906676941) (lf 15906676941))) (node (node (lf 120409073901723) (lf 1135001673023848492) (lf 120409073901723) (lf 120409073901723)) (node (lf 9002857885867424759956) (lf 9150566939844758159404) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 138553766936676) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859795) (lf 972854491232059404) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1089541) (lf 3326211) (lf 101165136543766) (lf 1089541)) (node (lf 11476983971) (lf 1144027564110495822) (lf 11476983971) (lf 11476983971)) (node (lf 103366442483872) (lf 8043699249423435006004) (lf 103366442483872) (lf 103366442483872)) (node (lf 12986944728738332016672) (lf 1022418279878557708) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 918828891648401540) (lf 3293511) (lf 101166881374256) (lf 918828891648401540)) (node (lf 11611234443) (lf 1144046255204073477) (lf 11611234443) (lf 11611234443)) (node (lf 15638143177) (lf 9298122885732774887482) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803241) (lf 1130506871300915232) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10256524826167014998022) (lf 3441021) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11879702701) (lf 8043564137036567134252) (lf 11879702701) (lf 11879702701)) (node (lf 101553901350691461164236816) (lf 125358150811726) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114734831) (lf 1044959922079203408) (lf 17114734831) (lf 17114734831))) (node (node (lf 221197) (lf 1026916381478387758) (lf 221197) (lf 221197)) (node (lf 66524279119913) (lf 7896017207143898185774) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709622509721) (lf 9150566962934502342742) (lf 123709622509721) (lf 123709622509721)) (node (lf 16443547829) (lf 7305586271203111387150) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1630343) (lf 3195157) (lf 828747000140202010) (lf 1630343)) (node (lf 8412526037914533249156) (lf 16644087928) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953832472922519257092) (lf 8855401024664405458996) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 107598678076773038304280644) (lf 1044959917650018318) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 7600770206283894702214) (lf 3359067) (lf 882808885621538876) (lf 7600770206283894702214)) (node (lf 90673421238057828838834188) (lf 98966650126366) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1679437) (lf 7896134317226884448332) (lf 1679437) (lf 1679437)) (node (lf 109412288176133264657432618) (lf 1022425978070679588) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214797335) (lf 837756401169678366) (lf 2214797335) (lf 2214797335)) (node (lf 3557187603) (lf 8412553061706957799468) (lf 3557187603) (lf 3557187603)) (node (lf 132506252353681) (lf 9371954909019137376334) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192074417) (lf 5903624713299868942348) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 52229017165851) (lf 981883683873701940) (lf 52229017165851) (lf 52229017165851)) (node (lf 136901614280873) (lf 9298086850338686091310) (lf 136901614280873) (lf 136901614280873)) (node (lf 137453652033738) (lf 8412724223781565628506) (lf 137453652033738) (lf 137453652033738)) (node (lf 16577781975) (lf 846754801579950094) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1187973) (lf 3375405) (lf 8560118000500578123808) (lf 1187973)) (node (lf 15503515811) (lf 1080981567239487574) (lf 15503515811) (lf 15503515811)) (node (lf 118211393167559) (lf 9371981916323250487348) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214782563297027211302) (lf 1022401787874983958) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10805715087) (lf 3457381) (lf 770110) (lf 10805715087)) (node (lf 8707709976289488486564) (lf 117658348077086) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062963875027697804) (lf 8043744298613848326220) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1941613) (lf 124806381682736) (lf 1941613) (lf 1941613))) (node (node (lf 12416458905) (lf 837764097616855084) (lf 12416458905) (lf 12416458905)) (node (lf 31339638464533) (lf 9371873825534146887724) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 123159932829786) (lf 1761367) (lf 1761367)) (node (lf 811091) (lf 720652912501719052) (lf 811091) (lf 811091))) (node (node (lf 52231030431759) (lf 981886982408585274) (lf 52231030431759) (lf 52231030431759)) (node (lf 9224218816401005428890) (lf 9371909855430677545006) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690034767) (lf 9372081016405773746266) (lf 53332690034767) (lf 53332690034767)) (node (lf 9187586568371679461560) (lf 84672327663636) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 1597573) (lf 14093884496544902529118) (lf 118757188632596) (lf 1597573)) (node (lf 10805829777) (lf 1135019265209892940) (lf 10805829777) (lf 10805829777)) (node (lf 16980091053) (lf 7600896326860307644468) (lf 16980091053) (lf 16980091053)) (node (lf 105785658228184424664121374) (lf 9298276032309361573990) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 13624270987) (lf 3522875) (lf 1044925280483262500) (lf 13624270987)) (node (lf 15637749925) (lf 1117018060839911524) (lf 15637749925) (lf 15637749925)) (node (lf 5973352521) (lf 119859250413626) (lf 5973352521) (lf 5973352521)) (node (lf 128108608659625) (lf 124804905025562) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14161207443) (lf 3539315) (lf 14161207443) (lf 14161207443)) (node (lf 8781442908838841073806) (lf 8412724190796216795166) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 936862535504150670) (lf 9371972922318135263308) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 15906480301) (lf 2056254) (lf 15906480301) (lf 15906480301))) (node (node (lf 981871590588432522) (lf 810743599364210734) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12416508055) (lf 9298167914032467279916) (lf 12416508055) (lf 12416508055)) (node (lf 1108004270019068054) (lf 138553901154406) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2007157) (lf 108861046964236) (lf 2007157) (lf 2007157)))) (node (node (node (lf 565253) (lf 3178761) (lf 118757322850326) (lf 565253)) (node (lf 29140078370853) (lf 14630838362) (lf 29140078370853) (lf 29140078370853)) (node (lf 12349472928) (lf 8043708256622689763380) (lf 12349472928) (lf 12349472928)) (node (lf 15101264032) (lf 1022425976460066828) (lf 15101264032) (lf 15101264032))) (node (node (lf 43433863667727) (lf 3490127) (lf 11811668016) (lf 43433863667727)) (node (lf 12550758563) (lf 1135043454465704056) (lf 12550758563) (lf 12550758563)) (node (lf 6107553867) (lf 9371927876426256826426) (lf 6107553867) (lf 6107553867)) (node (lf 9150634525732254580904) (lf 1022435873407041568) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10256777031044682629126) (lf 3383707) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16174686383) (lf 98967589650476) (lf 16174686383) (lf 16174686383)) (node (lf 114912858316945) (lf 138552290541646) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040911055) (lf 15235481688) (lf 16040911055) (lf 16040911055))) (node (node (lf 270357) (lf 1135002772669693998) (lf 270357) (lf 270357)) (node (lf 1405189058262794264) (lf 102266258800686) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 136904298930329) (lf 8855446079352376918102) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121147495) (lf 693632412101591054) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 139269) (lf 3277079) (lf 84668704079898) (lf 139269)) (node (lf 56628003282983) (lf 16912523388) (lf 56628003282983) (lf 56628003282983)) (node (lf 8412634141899923931268) (lf 8855419039062914973748) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134705812644005) (lf 1022401787740766228) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1187857) (lf 3490139) (lf 12616974396) (lf 1187857)) (node (lf 95119232770189) (lf 8043618172535514284062) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448837) (lf 8855365009061525962828) (lf 5436448837) (lf 5436448837)) (node (lf 1941707) (lf 16845668388) (lf 1941707) (lf 1941707))) (node (node (lf 3825410069) (lf 963857190736281630) (lf 3825410069) (lf 3825410069)) (node (lf 12550840499) (lf 7600977387255553949740) (lf 12550840499) (lf 12550840499)) (node (lf 8855446076609906966672) (lf 9298239990318203011150) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132506789224625) (lf 7969660049559096819724) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 34636831121423) (lf 1080962875541815348) (lf 34636831121423) (lf 34636831121423)) (node (lf 34638710399027) (lf 123156980039726) (lf 34638710399027) (lf 34638710399027)) (node (lf 1126020317460381850) (lf 8486529214475047567450) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 66527500640313) (lf 107761669537806) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1253521) (lf 3522861) (lf 103364830920736) (lf 1253521)) (node (lf 2751782949) (lf 1135024762902249558) (lf 2751782949) (lf 2751782949)) (node (lf 127007486173379) (lf 9372062981116543303732) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805189808295) (lf 1022413882503069718) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879456909) (lf 3424615) (lf 118760409858116) (lf 11879456909)) (node (lf 8707709976289488437388) (lf 126454441230366) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523139655) (lf 9150548943038434689100) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584194605) (lf 1022420481854636088) (lf 7584194605) (lf 7584194605))) (node (node (lf 1269787) (lf 927836090298646572) (lf 1269787) (lf 1269787)) (node (lf 101716973740197) (lf 125355869110316) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775720983) (lf 136354072559706) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023669) (lf 7674584201973245181964) (lf 2023669) (lf 2023669))) (node (node (lf 88521357615255) (lf 1035930177802911802) (lf 88521357615255) (lf 88521357615255)) (node (lf 4094124085) (lf 9298140893534214635566) (lf 4094124085) (lf 4094124085)) (node (lf 69825498701911) (lf 8855473106447699329120) (lf 69825498701911) (lf 69825498701911)) (node (lf 1024123) (lf 87970862596116) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1597575) (lf 115457101795695841518534718) (lf 693636810148102166) (lf 1597575)) (node (lf 15100813457) (lf 963883579015348302) (lf 15100813457) (lf 15100813457)) (node (lf 69823216705583) (lf 8264979113515059462196) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510338081) (lf 9372081032898448162936) (lf 6510338081) (lf 6510338081))) (node (node (lf 3020038157) (lf 3178821) (lf 118758262374436) (lf 3020038157)) (node (lf 1400875) (lf 1117019160351539302) (lf 1400875) (lf 1400875)) (node (lf 14027399367) (lf 131953878499386) (lf 14027399367) (lf 14027399367)) (node (lf 136904835915977) (lf 137999044821018) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1220629) (lf 3424633) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 9298185920734395400222) (lf 1450033) (lf 1450033)) (node (lf 1071970524325265550) (lf 9298239989218691383372) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7584210991) (lf 15235317828) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214813717) (lf 918829990421299246) (lf 2214813717) (lf 2214813717)) (node (lf 16577257623) (lf 9371981911925203976236) (lf 16577257623) (lf 16577257623)) (node (lf 1777753) (lf 139654083887216) (lf 1777753) (lf 1777753)) (node (lf 8389566565) (lf 9396011020) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1613957) (lf 3293449) (lf 720660606935629850) (lf 1613957)) (node (lf 99517413499043) (lf 15033491552) (lf 99517413499043) (lf 99517413499043)) (node (lf 5570617411) (lf 123157382692916) (lf 5570617411) (lf 5570617411)) (node (lf 827491) (lf 9396051980) (lf 827491) (lf 827491))) (node (node (lf 81605370723245044522893318) (lf 3342673) (lf 118759067680816) (lf 81605370723245044522893318)) (node (lf 26941055131685) (lf 1144052852877934716) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980291) (lf 9371954898024021098554) (lf 13758980291) (lf 13758980291)) (node (lf 893027) (lf 15235022880) (lf 893027) (lf 893027))) (node (node (lf 14429659287) (lf 3506559) (lf 14429659287) (lf 14429659287)) (node (lf 16174686381) (lf 8855247897879028072492) (lf 16174686381) (lf 16174686381)) (node (lf 123709085573265) (lf 9298122896727891165262) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040714415) (lf 2056286) (lf 16040714415) (lf 16040714415))) (node (node (lf 4093812749) (lf 918833288956182580) (lf 4093812749) (lf 4093812749)) (node (lf 16711622837) (lf 112161863598126) (lf 16711622837) (lf 16711622837)) (node (lf 1117012018962432152) (lf 9150621006130030886998) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 7986798679) (lf 720654009865863182) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 598041) (lf 3490079) (lf 114359544709146) (lf 598041)) (node (lf 10847144904496058220550) (lf 17046741118) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1630279) (lf 8412724202890844700724) (lf 1630279) (lf 1630279)) (node (lf 8707908163813707907236) (lf 1022413882368851988) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 5435957263) (lf 3318163) (lf 972880879913992252) (lf 5435957263)) (node (lf 130304007577765) (lf 112160789856286) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 119860458373196) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958091) (lf 124805710331942) (lf 1958091) (lf 1958091))) (node (node (lf 5973155865) (lf 1116979578067157022) (lf 5973155865) (lf 5973155865)) (node (lf 1466531) (lf 8265060173910305767468) (lf 1466531) (lf 1466531)) (node (lf 6107619411) (lf 119861129461846) (lf 6107619411) (lf 6107619411)) (node (lf 1085498367919390896) (lf 82472767504396) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 34636696870935) (lf 1144013270325116980) (lf 34636696870935) (lf 34636696870935)) (node (lf 94905178124558541550600218) (lf 136351119769646) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389353549) (lf 8855473103149164445786) (lf 8389353549) (lf 8389353549)) (node (lf 113643491687329514818043960) (lf 118756785979406) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1646745) (lf 3375413) (lf 114359947362336) (lf 1646745)) (node (lf 3288670245) (lf 1008926172224684122) (lf 3288670245) (lf 3288670245)) (node (lf 8486430125394151096454) (lf 7896125300132025040954) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 1022435872735952918) (lf 1908841) (lf 1908841))) (node (node (lf 14027202705) (lf 3391851) (lf 13288325190) (lf 14027202705)) (node (lf 34637904994319) (lf 139648580960286) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232238784527) (lf 8486484170782192386124) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389501005) (lf 16845832248) (lf 8389501005) (lf 8389501005))) (node (node (lf 32437673615371) (lf 981879285692973100) (lf 32437673615371) (lf 32437673615371)) (node (lf 103916265447573) (lf 139649520484396) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151174) (lf 126458870415456) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007219) (lf 8560081960708442816524) (lf 2007219) (lf 2007219))) (node (node (lf 720663361889681550) (lf 1135009369739460666) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 8389107771) (lf 8855446057362144362542) (lf 8389107771) (lf 8389107771)) (node (lf 69825498701855) (lf 9372026976508780085344) (lf 69825498701855) (lf 69825498701855)) (node (lf 2072827) (lf 96766955749396) (lf 2072827) (lf 2072827)))))) (node (node (node (node (node (lf 548875) (lf 14020088513050675347516) (lf 9932619796) (lf 548875)) (node (lf 87421510402190) (lf 13691297868) (lf 87421510402190) (lf 87421510402190)) (node (lf 12685107381) (lf 8855473078959908634670) (lf 12685107381) (lf 12685107381)) (node (lf 52232909873183) (lf 9298240002412830916708) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 1812062219) (lf 3277113) (lf 8560081973902582349860) (lf 1812062219)) (node (lf 7046897705) (lf 1144034161046044762) (lf 7046897705) (lf 7046897705)) (node (lf 4899528773) (lf 9298077849736501100602) (lf 4899528773) (lf 4899528773)) (node (lf 66527500754985) (lf 1022405086678351898) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5570256915) (lf 3441009) (lf 127557845188696) (lf 5570256915)) (node (lf 97318524510351) (lf 9298122870339612098590) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644899552838074382) (lf 8412724216084984234060) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177933) (lf 124807186989116) (lf 16175177933) (lf 16175177933))) (node (node (lf 120407194820755) (lf 1080958477495304236) (lf 120407194820755) (lf 120407194820755)) (node (lf 134702322458773) (lf 9371909854331165917228) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415303) (lf 126459138850916) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056419) (lf 7969840193544191967244) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1597587) (lf 140204511772910) (lf 87970996813846) (lf 1597587)) (node (lf 11208532131) (lf 1144027563506122757) (lf 11208532131) (lf 11208532131)) (node (lf 12685090977) (lf 9371783757939645825076) (lf 12685090977) (lf 12685090977)) (node (lf 6510288929) (lf 1022405085738827788) (lf 6510288929) (lf 6510288929))) (node (node (lf 774698310208405636) (lf 3211591) (lf 846767995719483430) (lf 774698310208405636)) (node (lf 11745468587) (lf 1135039056419192944) (lf 11745468587) (lf 11745468587)) (node (lf 15638012101) (lf 8265105217603160948794) (lf 15638012101) (lf 15638012101)) (node (lf 136904835899593) (lf 1022413883174158368) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 98966046916740) (lf 3375485) (lf 98966046916740) (lf 98966046916740)) (node (lf 11216124826914795094032) (lf 7527055302971760164908) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62128917192781) (lf 117661569302606) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523735087) (lf 16845946950) (lf 8523735087) (lf 8523735087))) (node (node (lf 4093861909) (lf 963865986829303854) (lf 4093861909) (lf 4093861909)) (node (lf 135252279607446) (lf 9372080991117006307372) (lf 135252279607446) (lf 135252279607446)) (node (lf 12691900407449987383320) (lf 8412697199984778100822) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16712114357) (lf 5682272792713718054926) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1171591) (lf 3293455) (lf 792718203121172506) (lf 1171591)) (node (lf 125906229502117) (lf 16107217008) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161633475) (lf 139650057355316) (lf 14161633475) (lf 14161633475)) (node (lf 1859747) (lf 1022413881966198798) (lf 1859747) (lf 1859747))) (node (node (lf 113811198697611) (lf 3227993) (lf 12348538936) (lf 113811198697611)) (node (lf 90673421238059478307651620) (lf 95668115193886) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893197963) (lf 9372062984415078187066) (lf 13893197963) (lf 13893197963)) (node (lf 909355) (lf 1022420480512458788) (lf 909355) (lf 909355))) (node (node (lf 7895918115861830975622) (lf 783713205641134110) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466419) (lf 102266124582956) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 9150566958536455831630) (lf 123709085556881) (lf 123709085556881)) (node (lf 111225344864161882050265136) (lf 639588119208902668) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 18144022454295) (lf 12080701492) (lf 18144022454295) (lf 18144022454295)) (node (lf 12416622761) (lf 113261375242286) (lf 12416622761) (lf 12416622761)) (node (lf 6376087579) (lf 9298276023513268551766) (lf 6376087579) (lf 6376087579)) (node (lf 17114783975) (lf 96766553096206) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1253511) (lf 3211559) (lf 738678306127511584) (lf 1253511)) (node (lf 15503532199) (lf 1008923970718318599) (lf 15503532199) (lf 15503532199)) (node (lf 98531217785703672605851654) (lf 9371972909123995729972) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798918) (lf 124804502634516) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5436088337) (lf 3375461) (lf 108857959956542) (lf 5436088337)) (node (lf 130304812884133) (lf 8265069173412979130398) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062963875027697860) (lf 136353133035596) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056363) (lf 1022425978875985968) (lf 2056363) (lf 2056363))) (node (node (lf 10805780629) (lf 783720902222528556) (lf 10805780629) (lf 10805780629)) (node (lf 31339638579237) (lf 113261241024556) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698569923) (lf 136353804124246) (lf 14698569923) (lf 14698569923)) (node (lf 974947) (lf 84671790792716) (lf 974947) (lf 974947))) (node (node (lf 34636696838159) (lf 12483338298) (lf 34636696838159) (lf 34636696838159)) (node (lf 1126003273486450858) (lf 8855401021365870575662) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1024097) (lf 9372026973210245202010) (lf 1024097) (lf 1024097)) (node (lf 1121531563521933528) (lf 6936669407425293664276) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 1138821) (lf 139105000063164) (lf 936830092662407188) (lf 1138821)) (node (lf 10625756950164884619280) (lf 1026932874152804428) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 139100906021037) (lf 9298276001523035996206) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364418591) (lf 9372081021903331885156) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 13624254603) (lf 3440955) (lf 846766896207855652) (lf 13624254603)) (node (lf 15637749927) (lf 1035953267547095140) (lf 15637749927) (lf 15637749927)) (node (lf 5436416069) (lf 9150512904345811009594) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404901) (lf 1022413882771505178) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14161191059) (lf 3359091) (lf 14161191059) (lf 14161191059)) (node (lf 96218744414351) (lf 8855419026968287068190) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405666967695) (lf 8486529206778466173004) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906676909) (lf 16845865020) (lf 15906676909) (lf 15906676909))) (node (node (lf 120409073868947) (lf 1135001673158066220) (lf 120409073868947) (lf 120409073868947)) (node (lf 9002839869819446395028) (lf 9298140892434703007788) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 139653278580836) (lf 135804116066455) (lf 135804116066455)) (node (lf 1859763) (lf 76972122685452) (lf 1859763) (lf 1859763)))) (node (node (node (lf 106501) (lf 3416479) (lf 103364159832086) (lf 106501)) (node (lf 8338730055520019054755) (lf 14362386518) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12617973936) (lf 9298077846437966217268) (lf 12617973936) (lf 12617973936)) (node (lf 123709622460577) (lf 1022420478901846028) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1171471) (lf 3342663) (lf 846773493277622320) (lf 1171471)) (node (lf 11745452195) (lf 1144046255673950320) (lf 11745452195) (lf 11745452195)) (node (lf 1663051) (lf 9371909862027747311674) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063176) (lf 1022424878290599968) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 84023517438318590189256710) (lf 3473789) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132503030849709) (lf 8412499018511429255212) (lf 132503030849709) (lf 132503030849709)) (node (lf 114912858317001) (lf 126457662455886) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194319) (lf 15235416144) (lf 16175194319) (lf 16175194319))) (node (node (lf 499739) (lf 1080959577006932014) (lf 499739) (lf 499739)) (node (lf 66524279119897) (lf 8043591159733843034158) (lf 66524279119897) (lf 66524279119897)) (node (lf 136903762043081) (lf 9298140915524447191126) (lf 136903762043081) (lf 136903762043081)) (node (lf 1135043461982748852) (lf 675618015739559950) (lf 1135043461982748852) (lf 1135043461982748852)))) (node (node (node (lf 139271) (lf 3162391) (lf 8560117997202043240474) (lf 139271)) (node (lf 8412526040113556504708) (lf 16643981319) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311491) (lf 9150548929844295155764) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280612) (lf 15234875406) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 7600842263877932630150) (lf 3391835) (lf 936852081955291196) (lf 7600842263877932630150)) (node (lf 97318390292645) (lf 8043591150937750011934) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 8043708269816829296716) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958125) (lf 124805576376356) (lf 1958125) (lf 1958125))) (node (node (lf 3825410071) (lf 927828393717252126) (lf 3825410071) (lf 3825410071)) (node (lf 3959840803) (lf 9150422824656682041388) (lf 3959840803) (lf 3959840803)) (node (lf 8855446076609906966728) (lf 9150621001731984375886) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507191877809) (lf 6051198665889813790732) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 18144022421519) (lf 1026919680013271092) (lf 18144022421519) (lf 18144022421519)) (node (lf 16711622825) (lf 9371873826633658515502) (lf 16711622825) (lf 16711622825)) (node (lf 137453652033690) (lf 8855446081551400173658) (lf 137453652033690) (lf 137453652033690)) (node (lf 2023655) (lf 103363622961166) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1253509) (lf 3391789) (lf 101165807632416) (lf 1253509)) (node (lf 15503581351) (lf 1117010364392734806) (lf 15503581351) (lf 15503581351)) (node (lf 127007486189767) (lf 9298239976024551850036) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805324288167) (lf 1022405086409916438) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11879456911) (lf 3539301) (lf 15570108478) (lf 11879456911)) (node (lf 8707655931444491223180) (lf 119857371365406) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062962225558880396) (lf 8265105227498765598796) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584194661) (lf 1044959919931719728) (lf 7584194661) (lf 7584194661))) (node (node (lf 14563942553) (lf 837764097751072812) (lf 14563942553) (lf 14563942553)) (node (lf 33538661720085) (lf 117659287601196) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775721043) (lf 125358956118106) (lf 52232775721043) (lf 52232775721043)) (node (lf 811059) (lf 87970325725196) (lf 811059) (lf 811059))) (node (node (lf 86441664369572614550798350) (lf 1008908580172857402) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1126002723126591642) (lf 8486484154289517969454) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 69825498701915) (lf 8486529217773582450784) (lf 69825498701915) (lf 69825498701915)) (node (lf 1121531562716496056) (lf 6493974571253223391252) (lf 1121531562716496056) (lf 1121531562716496056))))) (node (node (node (node (lf 1138823) (lf 14093884496544902529086) (lf 9932881940) (lf 1138823)) (node (lf 123705863954577) (lf 1144026464464650316) (lf 123705863954577) (lf 123705863954577)) (node (lf 139100905971885) (lf 102266661453876) (lf 139100905971885) (lf 139100905971885)) (node (lf 1843297) (lf 9372063008604333998182) (lf 1843297) (lf 1843297))) (node (node (lf 11476885643) (lf 3309887) (lf 11006361636) (lf 11476885643)) (node (lf 12416589993) (lf 1135032459349426276) (lf 12416589993) (lf 12416589993)) (node (lf 7047094345) (lf 123157785346106) (lf 7047094345) (lf 7047094345)) (node (lf 136905372803303) (lf 137999044558874) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12013756563) (lf 3252619) (lf 12013756563) (lf 12013756563)) (node (lf 1071953480082866318) (lf 9371954882630858309662) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 8781587041621250719886) (lf 8855473095452583051340) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584211047) (lf 1022425980218163268) (lf 7584211047) (lf 7584211047))) (node (node (lf 981886983952621714) (lf 810743599498428462) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16577405095) (lf 9371972904725949218860) (lf 16577405095) (lf 16577405095)) (node (lf 9076770979996205891734) (lf 139653412798566) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389599349) (lf 936825694615896076) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1155205) (lf 3211529) (lf 10067099670) (lf 1155205)) (node (lf 55528894341157) (lf 15033171973) (lf 55528894341157) (lf 55528894341157)) (node (lf 103366442483872) (lf 9298086853637220974644) (lf 103366442483872) (lf 103366442483872)) (node (lf 15101198496) (lf 1022431474018287628) (lf 15101198496) (lf 15101198496))) (node (node (lf 81604190059559036492267526) (lf 3178833) (lf 107763951239216) (lf 81604190059559036492267526)) (node (lf 12550758539) (lf 1135043454599921784) (lf 12550758539) (lf 12550758539)) (node (lf 6107521091) (lf 8412724206189379584058) (lf 6107521091) (lf 6107521091)) (node (lf 9150666052579047833768) (lf 87967574769696) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 118207768879251) (lf 3408255) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879686313) (lf 7896017206044386557996) (lf 11879686313) (lf 11879686313)) (node (lf 123709085573321) (lf 139651802185806) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040911023) (lf 16846094424) (lf 16040911023) (lf 16040911023))) (node (node (lf 4093911053) (lf 1144009971790233646) (lf 4093911053) (lf 4093911053)) (node (lf 1515701) (lf 8264979110216524578862) (lf 1515701) (lf 1515701)) (node (lf 1117015867454570696) (lf 9298167937122211463254) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8121147479) (lf 693632414249074702) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 204817) (lf 3293463) (lf 10335272986) (lf 204817)) (node (lf 56628003266595) (lf 16912449543) (lf 56628003266595) (lf 56628003266595)) (node (lf 1026930679425286276) (lf 9150566944242804670516) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108474179749) (lf 1022405086275698708) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1140973581) (lf 3539291) (lf 107764756545596) (lf 1140973581)) (node (lf 103915460059277) (lf 8412553054010376405022) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388872717) (lf 9298086866831360507980) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941675) (lf 1022413883576811558) (lf 1941675) (lf 1941675))) (node (node (lf 5972893717) (lf 981871589245796382) (lf 5972893717) (lf 5972893717)) (node (lf 12148170915) (lf 112161729380396) (lf 12148170915) (lf 12148170915)) (node (lf 8855446076609906933904) (lf 9298276019115222040654) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1085498367919587536) (lf 666609716973174796) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 52229017165839) (lf 1116991672560844852) (lf 52229017165839) (lf 52229017165839)) (node (lf 34638710399003) (lf 125356003328046) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510305357) (lf 8855464095949909688410) (lf 6510305357) (lf 6510305357)) (node (lf 13872496543863466164312) (lf 108861181181966) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1384593) (lf 3359023) (lf 87967238963232) (lf 1384593)) (node (lf 3288670247) (lf 1144031961552699397) (lf 3288670247) (lf 3288670247)) (node (lf 127008023044291) (lf 9372080995515052818484) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870068535266394310) (lf 1022418280549646358) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14026940557) (lf 3457383) (lf 127556503011396) (lf 14026940557)) (node (lf 1433647) (lf 131951999451166) (lf 1433647) (lf 1433647)) (node (lf 52232238784587) (lf 9371909871923351961676) (lf 52232238784587) (lf 52232238784587)) (node (lf 8389501029) (lf 1022435875017654328) (lf 8389501029) (lf 8389501029))) (node (node (lf 3959676955) (lf 11543814188) (lf 3959676955) (lf 3959676955)) (node (lf 101716973740181) (lf 131952938975276) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106488855) (lf 138553095848026) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056437) (lf 738667311011233804) (lf 2056437) (lf 2056437))) (node (node (lf 88521357615247) (lf 1080966174076698682) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570860085) (lf 9371927869829187059758) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690001951) (lf 9298194964217533874272) (lf 53332690001951) (lf 53332690001951)) (node (lf 1040507) (lf 6936714443421567451156) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1204363) (lf 140204511772910) (lf 693636812295585814) (lf 1204363)) (node (lf 1008894837821472912) (lf 981897977524863054) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 69823216705567) (lf 8412553066105004310580) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690018385) (lf 1022395190134030348) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 5167521805) (lf 3195205) (lf 11006623780) (lf 5167521805)) (node (lf 3154485291) (lf 1117019160485757030) (lf 3154485291) (lf 3154485291)) (node (lf 14564270279) (lf 136351925076026) (lf 14564270279) (lf 14564270279)) (node (lf 136904835915945) (lf 1044959918455324698) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10182836929063844724740) (lf 3449251) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 62125695688749) (lf 9150620975343705309214) (lf 62125695688749) (lf 62125695688749)) (node (lf 1712209) (lf 9372026965513663807564) (lf 1712209) (lf 1712209)) (node (lf 8523735143) (lf 16845930564) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214813709) (lf 927837189676056622) (lf 2214813709) (lf 2214813709)) (node (lf 101167016493206) (lf 9298239971626505338924) (lf 101167016493206) (lf 101167016493206)) (node (lf 66526963769431) (lf 138555109113976) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389566517) (lf 127552744914956) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 122887) (lf 3326217) (lf 720660609083113498) (lf 122887)) (node (lf 125906229436579) (lf 15301910628) (lf 125906229436579) (lf 125906229436579)) (node (lf 13356277955) (lf 125356405981236) (lf 13356277955) (lf 13356277955)) (node (lf 843875) (lf 15234859020) (lf 843875) (lf 843875))) (node (node (lf 96217938927759) (lf 3342675) (lf 11811930160) (lf 96217938927759)) (node (lf 33538393350181) (lf 6641602572536254922782) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698520779) (lf 8486529196882861523002) (lf 14698520779) (lf 14698520779)) (node (lf 1007725) (lf 16845635616) (lf 1007725) (lf 1007725))) (node (node (lf 10671546515) (lf 3539327) (lf 10671546515) (lf 10671546515)) (node (lf 132503030833297) (lf 9297969755648862617644) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178595473) (lf 9371909873022863589454) (lf 132505178595473) (lf 132505178595473)) (node (lf 1974385) (lf 15571116136) (lf 1974385) (lf 1974385))) (node (node (lf 172045) (lf 927840488210939956) (lf 172045) (lf 172045)) (node (lf 1515689) (lf 7896125293534955274286) (lf 1515689) (lf 1515689)) (node (lf 9150593986187843141784) (lf 9298194958719975735382) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 17114800375) (lf 720654012013346830) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 598057) (lf 3244321) (lf 972862188216320026) (lf 598057)) (node (lf 10847144907794660253702) (lf 17046683655) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 56630151028807) (lf 8855446060660679245876) (lf 56630151028807) (lf 56630151028807)) (node (lf 9003056068993060733092) (lf 1022418280415428628) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 2214731789) (lf 3342687) (lf 118759872987196) (lf 2214731789)) (node (lf 103915728511117) (lf 8855355976573503766558) (lf 103915728511117) (lf 103915728511117)) (node (lf 112713566560397) (lf 123158993305676) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958059) (lf 1022424878693253158) (lf 1958059) (lf 1958059))) (node (node (lf 10268893333) (lf 1134993976576671774) (lf 10268893333) (lf 10268893333)) (node (lf 1466515) (lf 8486421102795223040044) (lf 1466515) (lf 1466515)) (node (lf 12470404365078690807826) (lf 123159664394326) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1085498367650955440) (lf 5903651734897633214476) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 52228882915351) (lf 1144013270459334708) (lf 52228882915351) (lf 52228882915351)) (node (lf 94905178115550791936065562) (lf 138550143057966) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 745549) (lf 9150621008329054142554) (lf 745549) (lf 745549)) (node (lf 136905775456473) (lf 9530228750) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1646761) (lf 3424565) (lf 118757993938976) (lf 1646761)) (node (lf 3825541157) (lf 1080983766262743130) (lf 3825541157) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 8043699252721969889338) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243941) (lf 124804636852246) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7674638256168252850316) (lf 3457387) (lf 118761215164496) (lf 7674638256168252850316)) (node (lf 34637770711055) (lf 8043744273325080887326) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232104501263) (lf 8855419052257054507084) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389500973) (lf 1022425979681292348) (lf 8389500973) (lf 8389500973))) (node (node (lf 50031738740763) (lf 981879285827190828) (lf 50031738740763) (lf 50031738740763)) (node (lf 134702859493557) (lf 8043744281021662281772) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511432038939215052822) (lf 131956428636256) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056439) (lf 96766418878476) (lf 2056439) (lf 2056439))) (node (node (lf 720663361889681550) (lf 1144016568860000314) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 4094074925) (lf 9298167915131978907694) (lf 4094074925) (lf 4094074925)) (node (lf 52232909938767) (lf 9372081019704308629600) (lf 52232909938767) (lf 52232909938767)) (node (lf 2089211) (lf 8560117993903508357140) (lf 2089211) (lf 2089211)))))) (node (node (node (node (node (lf 286739) (lf 139105000128748) (lf 107762072190996) (lf 286739)) (node (lf 1318945) (lf 13690830855) (lf 1318945) (lf 1318945)) (node (lf 12685107373) (lf 9298194936729743179822) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451359) (lf 9372026978707803340900) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 9597722763) (lf 3309881) (lf 96768029491236) (lf 9597722763)) (node (lf 11342766245) (lf 1144034161180262490) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 9371864826031473524794) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642341) (lf 1130491477735243802) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10134659219) (lf 3457393) (lf 15570108510) (lf 10134659219)) (node (lf 97318524477583) (lf 9371909846634584522782) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300559) (lf 8486511192379956658252) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177901) (lf 1044959920737026108) (lf 16175177901) (lf 16175177901))) (node (node (lf 102815008776331) (lf 1116987274514333740) (lf 102815008776331) (lf 102815008776331)) (node (lf 6936804533563976614036) (lf 8486484153190006341676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 131956697071716) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056403) (lf 846753702068322316) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1597603) (lf 3162371) (lf 90170020102166) (lf 1597603)) (node (lf 11476967587) (lf 1144027563976278094) (lf 11476967587) (lf 11476967587)) (node (lf 12685025441) (lf 112162266251316) (lf 12685025441) (lf 12685025441)) (node (lf 6510223393) (lf 1022407284762116108) (lf 6510223393) (lf 6510223393))) (node (node (lf 918813498284261508) (lf 3227975) (lf 103365233573926) (lf 918813498284261508)) (node (lf 11611234467) (lf 1135039055815114759) (lf 11611234467) (lf 11611234467)) (node (lf 14564335817) (lf 8855401027962940342330) (lf 14564335817) (lf 14564335817)) (node (lf 136904835899561) (lf 1022418281220735008) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 98966248267908) (lf 3391869) (lf 98966248267908) (lf 98966248267908)) (node (lf 11216124826914660876304) (lf 95669054717996) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 101553310987325458780586000) (lf 119860592590926) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449731119) (lf 1022435876628267088) (lf 7449731119) (lf 7449731119))) (node (node (lf 221205) (lf 1008901982968873006) (lf 221205) (lf 221205)) (node (lf 135251876954262) (lf 6862999539014284247086) (lf 135251876954262) (lf 135251876954262)) (node (lf 123709622509769) (lf 8486484176279750525014) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980549861) (lf 5903633721598635327502) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1237127) (lf 3326223) (lf 8560081968405024210970) (lf 1237127)) (node (lf 6641602578041397330052) (lf 16107233392) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8338874188302428700867) (lf 8043744285419708792884) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 1022431474152505358) (lf 1876069) (lf 1876069))) (node (node (lf 113811198828687) (lf 3277145) (lf 118759604551736) (lf 113811198828687)) (node (lf 90673421184014633310388236) (lf 9297942726354516951070) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14698504387) (lf 9372080998813587701818) (lf 14698504387) (lf 14698504387)) (node (lf 811051) (lf 124805576114212) (lf 811051) (lf 811051))) (node (node (lf 1253401) (lf 810734803405406238) (lf 1253401) (lf 1253401)) (node (lf 3959857203) (lf 7896044227642150830124) (lf 3959857203) (lf 3959857203)) (node (lf 132505178579089) (lf 9298140911126400680014) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510795824) (lf 78074720927756) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 18144022454287) (lf 963869285364187188) (lf 18144022454287) (lf 18144022454287)) (node (lf 12416622745) (lf 8043708253324154880046) (lf 12416622745) (lf 12416622745)) (node (lf 6107586587) (lf 9372062999808240975958) (lf 6107586587) (lf 6107586587)) (node (lf 17114783959) (lf 8560117990604973473806) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1384583) (lf 3309863) (lf 90170691190816) (lf 1384583)) (node (lf 11745419427) (lf 1008923973335646294) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821732469624815622) (lf 9150620987438333214772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798886) (lf 1044959918052671508) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5436219409) (lf 3391845) (lf 13288128574) (lf 5436219409)) (node (lf 130303739076749) (lf 9298086841542593069086) (lf 130303739076749) (lf 130303739076749)) (node (lf 936861435992506508) (lf 138552156323916) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1663147) (lf 1022431476434206768) (lf 1663147) (lf 1663147))) (node (node (lf 12416393365) (lf 810742499852582956) (lf 12416393365) (lf 12416393365)) (node (lf 33538930286629) (lf 8043708252224643252268) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569875) (lf 138552827412566) (lf 14698569875) (lf 14698569875)) (node (lf 974931) (lf 6493974566855176880140) (lf 974931) (lf 974931))) (node (node (lf 52228882882575) (lf 12483354682) (lf 52228882882575) (lf 52228882882575)) (node (lf 1126003273486450842) (lf 9150548926545760272430) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1024077) (lf 9298276025712291807322) (lf 1024077) (lf 1024077)) (node (lf 1121531563521933496) (lf 7969687075554907602964) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 1204357) (lf 2089087) (lf 114359142055956) (lf 1204357)) (node (lf 10805829785) (lf 1035940073407561804) (lf 10805829785) (lf 10805829785)) (node (lf 12685058221) (lf 9372062977818008420398) (lf 12685058221) (lf 12685058221)) (node (lf 69825364353055) (lf 9298240003512342544486) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 10403045515) (lf 3473723) (lf 103365099356196) (lf 10403045515)) (node (lf 11879653541) (lf 1035953267681312868) (lf 11879653541) (lf 11879653541)) (node (lf 5973286981) (lf 9298086856935755857978) (lf 5973286981) (lf 5973286981)) (node (lf 136904835916005) (lf 1022420479841370138) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10403111059) (lf 3391859) (lf 10403111059) (lf 10403111059)) (node (lf 792729753094504590) (lf 9298140884738121613342) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 113813078204559) (lf 8855464088253328293964) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484301) (lf 16845094974) (lf 16980484301) (lf 16980484301))) (node (node (lf 120409073868939) (lf 1144008872278605868) (lf 120409073868939) (lf 120409073868939)) (node (lf 9002857884217955877012) (lf 9371927868729675431980) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108004270019068102) (lf 131956831289446) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1728691) (lf 9395748876) (lf 1728691) (lf 1728691)))) (node (node (node (lf 172037) (lf 3514795) (lf 10066837526) (lf 172037)) (node (lf 1351717) (lf 14362402902) (lf 1351717) (lf 1351717)) (node (lf 12617973920) (lf 9371864822732938641460) (lf 12617973920) (lf 12617973920)) (node (lf 15101264080) (lf 76972458229772) (lf 15101264080) (lf 15101264080))) (node (node (lf 25840603766799) (lf 3440975) (lf 8560136023695180660784) (lf 25840603766799)) (node (lf 12550791339) (lf 1144046255204073479) (lf 12550791339) (lf 12550791339)) (node (lf 5302231115) (lf 9150566947541339553850) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579048063144) (lf 1022425977802244128) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10256777027746147745798) (lf 3539325) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11879702697) (lf 6862999537914772619308) (lf 11879702697) (lf 11879702697)) (node (lf 123709085573325) (lf 131955220676686) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194287) (lf 16846028880) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214764557) (lf 1116988373152940039) (lf 2214764557) (lf 2214764557)) (node (lf 1405154423310975000) (lf 8264952088618760306734) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 136903762043033) (lf 9371927891819419615318) (lf 136903762043033) (lf 136903762043033)) (node (lf 2023543) (lf 82472901722126) (lf 2023543) (lf 2023543)))) (node (node (node (lf 204807) (lf 3211543) (lf 101165404979226) (lf 204807)) (node (lf 8412526040113757855876) (lf 16644104312) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125907840344261) (lf 9298122882434240004148) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076771388835266596) (lf 16845488142) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 7600842271574581174406) (lf 3440987) (lf 103360401752124) (lf 7600842271574581174406)) (node (lf 103915728511147) (lf 9297969747952281223198) (lf 103915728511147) (lf 103915728511147)) (node (lf 5167996997) (lf 8265069198701746569292) (lf 5167996997) (lf 5167996997)) (node (lf 1941731) (lf 1044959919126413348) (lf 1941731) (lf 1941731))) (node (node (lf 5972893719) (lf 10604290078) (lf 5972893719) (lf 5972893719)) (node (lf 3959840787) (lf 9297996777246626889772) (lf 3959840787) (lf 3959840787)) (node (lf 8265082710607389065360) (lf 9298194954321929224270) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507057856721) (lf 6493920523659648335884) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 34636831121431) (lf 1026919677798285319) (lf 34636831121431) (lf 34636831121431)) (node (lf 16711622809) (lf 117659421818926) (lf 16711622809) (lf 16711622809)) (node (lf 137453651968154) (lf 9298167939321234718810) (lf 137453651968154) (lf 137453651968154)) (node (lf 2023639) (lf 78071634313230) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1384581) (lf 3440941) (lf 7969840204539308245024) (lf 1384581)) (node (lf 8486285992611741450374) (lf 1135024762163740677) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 9372026952319524274228) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608413863) (lf 1022407285433204758) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14026940559) (lf 3359079) (lf 108864805060676) (lf 14026940559)) (node (lf 8707709976289488486540) (lf 123155906297886) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062963875027648652) (lf 8486466156383682871372) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8389533805) (lf 15235153968) (lf 8389533805) (lf 8389533805))) (node (node (lf 14564139161) (lf 918828890909671468) (lf 14564139161) (lf 14564139161)) (node (lf 93091568025198314593337380) (lf 119858310889516) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106587207) (lf 126458467762266) (lf 48934106587207) (lf 48934106587207)) (node (lf 679987) (lf 6936714439023520940044) (lf 679987) (lf 679987))) (node (node (lf 86441664369572614550765582) (lf 1026922978548154426) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548349) (lf 8855419035764380090414) (lf 1548349) (lf 1548349)) (node (lf 53332690034719) (lf 8855464099248444571744) (lf 53332690034719) (lf 53332690034719)) (node (lf 1121530463204868280) (lf 6936696429023057936404) (lf 1121530463204868280) (lf 1121530463204868280))))) (node (node (node (node (lf 1204359) (lf 14093884496544902398014) (lf 127553281785876) (lf 1204359)) (node (lf 15100813471) (lf 13825515598) (lf 15100813471) (lf 15100813471)) (node (lf 1135011022429913260) (lf 7896044232040197341236) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6510338137) (lf 9372081023002843512934) (lf 6510338137) (lf 6510338137))) (node (node (lf 13624369291) (lf 3350935) (lf 107763145932836) (lf 13624369291)) (node (lf 15637815465) (lf 1135032459483644004) (lf 15637815465) (lf 15637815465)) (node (lf 7047159881) (lf 125356808634426) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404873) (lf 1022425977399590938) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14161240211) (lf 3375481) (lf 14161240211) (lf 14161240211)) (node (lf 1071953480082833550) (lf 8486529181489698734110) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1071971074416656526) (lf 9298194953222417596492) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8523751535) (lf 1022431477776384068) (lf 8523751535) (lf 8523751535))) (node (node (lf 981886983952621706) (lf 837765197128482862) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 16577405079) (lf 9150620983040286703660) (lf 16577405079) (lf 16577405079)) (node (lf 1108004270018969750) (lf 136355548954736) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8121131109) (lf 114358605185036) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1220741) (lf 3227913) (lf 127553416003606) (lf 1220741)) (node (lf 88253503491431971867082756) (lf 15033475168) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1597507) (lf 117659824472116) (lf 1597507) (lf 1597507)) (node (lf 123709555343520) (lf 124803965763596) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 81605370651179753903570950) (lf 3244369) (lf 108863462883376) (lf 81605370651179753903570950)) (node (lf 6862972516324592599178) (lf 1144050653250650119) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107521035) (lf 8855446063959214129210) (lf 6107521035) (lf 6107521035)) (node (lf 9150666052578913616040) (lf 124805307940896) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10671562903) (lf 3441023) (lf 10671562903) (lf 10671562903)) (node (lf 132503030833321) (lf 8043591158634331406380) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178595529) (lf 8043744299713359953998) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114718415) (lf 127558583386206) (lf 17114718415) (lf 17114718415))) (node (node (lf 270349) (lf 1144009971924451374) (lf 270349) (lf 270349)) (node (lf 12416622761) (lf 9297996778346138517550) (lf 12416622761) (lf 12416622761)) (node (lf 1008925627905540248) (lf 9371954913417183887446) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8523800679) (lf 8559982882616152113166) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 335889) (lf 3326231) (lf 891797394923503642) (lf 335889)) (node (lf 10846892702916925472774) (lf 16912539772) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1026932878448541828) (lf 9298140896832749518900) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074085041039229124) (lf 1022407285298987028) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 2214731791) (lf 3244383) (lf 108864268189756) (lf 2214731791)) (node (lf 103915728511141) (lf 9297996769550045495326) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436448781) (lf 9371873843126332932172) (lf 5436448781) (lf 5436448781)) (node (lf 1958115) (lf 1022418281623388198) (lf 1958115) (lf 1958115))) (node (node (lf 3825475609) (lf 1080950780913909790) (lf 3825475609) (lf 3825475609)) (node (lf 12148170899) (lf 7896125292435443646508) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609772716176) (lf 9372062995410194464846) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1085498367919587504) (lf 81373255860236) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 52231030448159) (lf 1135006071070359604) (lf 52231030448159) (lf 52231030448159)) (node (lf 94905178124558541550665770) (lf 126455514972206) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389402715) (lf 9298185953719744233562) (lf 8389402715) (lf 8389402715)) (node (lf 13872496543863466164280) (lf 114358739402766) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1646737) (lf 3457327) (lf 10737926176) (lf 1646737)) (node (lf 3825541159) (lf 1144031962022789206) (lf 3825541159) (lf 3825541159)) (node (lf 127008023109831) (lf 7600977394952135344186) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266394278) (lf 1022425977131155478) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879587985) (lf 3342697) (lf 114362497499206) (lf 11879587985)) (node (lf 34637904994343) (lf 136350046027806) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232238784583) (lf 8265123241897275113548) (lf 52232238784583) (lf 52232238784583)) (node (lf 7315693645) (lf 1044959920468590648) (lf 7315693645) (lf 7315693645))) (node (node (lf 6107160603) (lf 11543830572) (lf 6107160603) (lf 6107160603)) (node (lf 103915996995749) (lf 136350985551916) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232641470535) (lf 139652607492186) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007267) (lf 90169349013516) (lf 2007267) (lf 2007267))) (node (node (lf 88521357582479) (lf 1116994971095728186) (lf 88521357582479) (lf 88521357582479)) (node (lf 4094124077) (lf 8412724199592309817390) (lf 4094124077) (lf 4094124077)) (node (lf 69825498701903) (lf 9371981940512506298464) (lf 69825498701903) (lf 69825498701903)) (node (lf 1007707) (lf 8560027921910960783380) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 1335435) (lf 140204511772910) (lf 84672461881366) (lf 1335435)) (node (lf 1335331) (lf 1026933973798649934) (lf 1335331) (lf 1335331)) (node (lf 69823216607263) (lf 8855274923874838855732) (lf 69823216607263) (lf 69823216607263)) (node (lf 53332690018337) (lf 1022398488668962828) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 5167751181) (lf 3227973) (lf 127554355527716) (lf 5167751181)) (node (lf 3959791659) (lf 1135033558995271782) (lf 3959791659) (lf 3959791659)) (node (lf 15638012103) (lf 138550948364346) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803301) (lf 16845586458) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 810731505810817156) (lf 3473785) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 62125695688745) (lf 9298239963929923944478) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843434573) (lf 9298276018015710412876) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927759) (lf 1022435875957178438) (lf 7449927759) (lf 7449927759))) (node (node (lf 4093911067) (lf 927837189810274350) (lf 4093911067) (lf 4093911067)) (node (lf 135252279705766) (lf 9372026947921477763116) (lf 135252279705766) (lf 135252279705766)) (node (lf 66526963769417) (lf 139654620758136) (lf 66526963769417) (lf 66526963769417)) (node (lf 7852564533) (lf 5903624714399380570126) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 188423) (lf 3162383) (lf 87971265249306) (lf 188423)) (node (lf 99517413531813) (lf 15301927012) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161584323) (lf 131953475846196) (lf 14161584323) (lf 14161584323)) (node (lf 1876195) (lf 16845471756) (lf 1876195) (lf 1876195))) (node (node (lf 113810124972175) (lf 3424599) (lf 127555160834096) (lf 113810124972175)) (node (lf 26941055082509) (lf 7527046288075924013086) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 9298239979323086733370) (lf 13758980235) (lf 13758980235)) (node (lf 893003) (lf 1022408385884373028) (lf 893003) (lf 893003))) (node (node (lf 118208171532435) (lf 1089543) (lf 118208171532435) (lf 118208171532435)) (node (lf 16174686377) (lf 9371756731943835041836) (lf 16174686377) (lf 16174686377)) (node (lf 123709085556937) (lf 8265123242996786741326) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129454063665) (lf 5460875833932270125068) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 499733) (lf 927840488345157684) (lf 499733) (lf 499733)) (node (lf 1515673) (lf 8486421103894734667822) (lf 1515673) (lf 1515673)) (node (lf 1117015867454455960) (lf 9371981935014948159574) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16712130791) (lf 87970459942926) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 79791760605869320014184452) (lf 3178789) (lf 1044919782925385754) (lf 79791760605869320014184452)) (node (lf 11342766243) (lf 17046757502) (lf 11342766243) (lf 11342766243)) (node (lf 56630687899719) (lf 9298167918430513791028) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074083391570215076) (lf 1022420479438716948) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 3288473613) (lf 3375457) (lf 12617236540) (lf 3288473613)) (node (lf 130304812916909) (lf 113260301500446) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912724033677) (lf 125358016593996) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859787) (lf 124805710594086) (lf 1859787) (lf 1859787))) (node (node (lf 10805780631) (lf 1144001175697211422) (lf 10805780631) (lf 10805780631)) (node (lf 12550824099) (lf 8855355984270085161004) (lf 12550824099) (lf 12550824099)) (node (lf 14698602707) (lf 125358687682646) (lf 14698602707) (lf 14698602707)) (node (lf 1085497268139327664) (lf 6051225687487578062860) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 34636696870927) (lf 918836587491065914) (lf 34636696870927) (lf 34636696870927)) (node (lf 94905178124557991190806554) (lf 139649654702126) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1024091) (lf 9298194960918998990938) (lf 1024091) (lf 1024091)) (node (lf 136905641238745) (lf 127552879132686) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 7379454317793767374980) (lf 3473717) (lf 10738188320) (lf 7379454317793767374980)) (node (lf 7046766629) (lf 1117012563415990362) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489772093574) (lf 8265060181606887161914) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66527500755045) (lf 1044959918186889238) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1204243) (lf 3285391) (lf 13959413840) (lf 1204243)) (node (lf 91277957943850287122169894) (lf 8265105202209998159902) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364644900102929465414) (lf 9150566957436944203852) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315497005) (lf 1022431477239513148) (lf 7315497005) (lf 7315497005))) (node (node (lf 50031738707979) (lf 1008900883591462956) (lf 50031738707979) (lf 50031738707979)) (node (lf 101716973625493) (lf 8265105209906579554348) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038389123694614) (lf 136354475212896) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023651) (lf 8560117989505461846028) (lf 2023651) (lf 2023651))) (node (node (lf 87971601793174) (lf 1144016568994218042) (lf 87971601793174) (lf 87971601793174)) (node (lf 68723570810925) (lf 9371954891426951331886) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364451415) (lf 9150621013826612281444) (lf 69825364451415) (lf 69825364451415)) (node (lf 2056411) (lf 8560136008302017871892) (lf 2056411) (lf 2056411)))))))
set_option maxRecDepth 524288 in
private def p34696 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13a478e8e3f09aa2832945c04506314a263be86d90eea1a7c3ab84230fcd4a1e077807ea50b09441d1419782de01fa0cac197003a06528e7c7250f72473a8bbc7ff1bae45dc2ec8df0a2ef1ffc6eb8a97152a45dc2ee8d10a507180c69d51778efa1b8c36c87750a861d6c3aa84eb052e1aa4079807f0b6608648bb528186820cfc03f527f865a1cbc18a527787b649dc2e4527d8abe110c23c527b874e0e7c0878161028949e63ff8737098620943c085caa3031ff48c052779126226446a47c58ffa1f14398881ea4a3494440f48bf923a22fa88cc7170bfe1ee488c527581f601fa8eac899112523d648488f48d971b2c8ea888ea4e711dc33a49319262222440ac7f5102a1da41eb5271a2ce2492937c74306360c42405c4091015475e31e91d6a4db1edc38e8812a4d703b406552698dbe1e2c2e85267855e4802932c4610cc9498e15791319002102489852618e06202292fc35923a549762988514a42312e42725151894a01fa887c80124b20fac887835f06c24842405c801101620343bd9150a4b720e402f525990021b9c15982b52219220e48a8882a4af2004204880c910f236c44352558cde1aca929c13700fd20c6418886aa4a31e0c1f2524f8e2e204a926c72f0eb5492e47e86caa4931c1c2619224a48f1cbc18851cba396202a40ec7c71039491623090faa41f20043c7835f06c2483c2e94927900217343c783ec905b20b449352438a3e1d1a920c35923c948fe4188925100948f640082af07d148ee15786e8a473031c28b5223a44622fa465c933119520663fa8818a46f200415a818f07d548d603b807b043948ce23b910aa3371c8c40c48238e56208a470c72d233520be41788e0a24720048915231821e064a917c2b5030e480288dc3a9063610aa2dcc801223516d62da807b0b7148b640083eca457050c0ff46af90021aba914c801031647fa913c7cf02860e9a2cbc1430b23165c3c08590a44b1cb43745223923a24da910c4c5098200a290fd1e3243b1fd43db871d102919ae31e866aa437190439984770f9619e28fac4b923e9486614682870cb1485e320864504dd446688c881291f320c447c86caa42b0ccc21848d3905e234a909c92911994846264920e812f025c0c6920f898e00a2906c2a92265482e25f84bb0051154e2a988cc888b025c222811700514826400840923f5481e33e8666a40b477c49b52038c861914014520190020d641f651ff8abe174a8fec7b90c12204a8fdc70f101947e64938929120547de889890090eb1bcc8ed874310ea24cc48051f58e26466a8f9c71723e31fd440a51ef8c7e1e9c3848658a3db41dc80281af1f1d47ae06391e9855e0c528f3c217086547963e781430741478e8e18930a3c31e3c2cc51df923a23ca8eec2a105fd476e14e831d05fd23ee47d86caa3b3104c8be51d788c219aa460c8f5121223028dec81b237a0bfa8eac90911f9474e36e86d907c9474619d82eaa39f1fdc150841b02f245568aa881aa39b05e48ab51cb8ef2172a8e4c55f0f9e050c2cc48138fea204a8e3c51d0e8147160b981f307b60fbc21551c3926624928e0c90910ed46fe3fa82a108360c0440d91bd90ee242449c51bb8f860f043f551b98766017c442883991fe20e28dbc35d0f22044c1d051b5887a11ea1c8c039050e08941254387870e1dec1c840a5806a0b7405251b38abe1732085c10d02161e428d8c35307c946be3e78144a35b0d441d051ab806e1e94093510b8f9a442a8d4c03702ce01fa8d3c2250492091c3d5838aa34b089412451a38096110425c8478a343012415282a704dd467e144828705d5467624c849b09c9466e40082a90dd1466639984b90dd1047e084811ea32f0a041d751958212059c08f5193854a1c4c8c8c4bd0dd1463e025849f00fd4636840873f20f5462e171918686ff04241bf811ea313461c053871305d5461e01a80a490c3248c43051858ffa1ef48c051838a7e01fa8c0c739103d45fe07980a6a2fb1fec38487a7101145ee1e69179879e01fa8bbc6390fd21f9407a83cd079e45d6254807ea2e7062c8ad5171820e0492893c7ff224d45be3fa841d228644b440d516d80e616da8b5c73b0a3545a60c281890051459e499888884bf0d6c1de825f073d459610781370405458e39d82ad04ce0c628b0c21301f9154e41689348a9b153403b8552a2bf050c102515d813e3e3a8adc8010552101c1f4512b8dfe44aa8acc40f0855455e3fa841b0e4a0a8440c9155a25a0f6a890c63b0f3e1be4890515386b22004204880922a31b541f2514f86a60e3a8a6c63f0cad452e4288915108145263e78790a28f1ffc25e85d0a28b12bc36551438fea10740ba83f7053e0f6a8a0c3c9071544fe1ac879091bf444c46f513d8f4244ee3fd880aa273113401451298ffe44a289bc7ff0abe130c2e951358f3a1bf41ff8804a2672004898c35907c944be3fa881710321d8435c8804a23f0f643b1911ea25b24d4445c929111544ae04f82caa253157c893c4c30b9544961a383d6a2470d6415783e4a24308d4327511f87b61b04402511d894a1ad288dc35907cd4466365893511f724a447d51178ffa208a88ac43d09321e8c22a5113926624c2888c82f1275443e2e8878f07d544362e885650ace00a2885c6410e6a09b433c510988821202357c7c910491ab6356807d0d5d) (ReplayFast.packedGroup 6 0xb3c37448778e4a00ec32b82a1068e0f5c44788931212226443b893d243a2a3434a89f12557470c128831b05fd4aa67f98f6d034640fa946c72d0a721d6a8e1c69521a31ca43ab4931900a470c49850cba1964342458c9091161432e32490caa47f17fc4094a15936a3da40d19038936b066c0d78f608d971bd431d879d0fe600d401d89fd0d9626d4150834707ae12b4444893311ca192c26784ed1429487e91f8888a2ff1fcc90f88048d9727f44da82a1068e0f5c39086caa2f324f490e4f3586662a2a797c36f11d723ac484887e9e4b00d401c832d054a0bb278ec8e9123a21ba3c2c7a50f093bee36e875a8f0b00dc01c83510f090fb618283ec9da71cb429c87549d070abc18c4e698a621d5240fc72b103d33de1e0839e95170f042194a69806a00e43ab86dd05d927c6394867693a31f042d487e491e71cbc1998756918b0f043e187e68caf18fc32b48af91e6247445747f187820d641cf46578f461a7c32b452b8a5600d401d86e309da294c3ff87f0906f242447547f1940a176c518478587820e322d2c71d0cc9168e48a883700bd14a6294928d00bd14ae29587750efa27c44e886ab0db233dc3ad8785151629a495386950cf6191c3f887890e7a1f447978ebd01ca168c3f18efb02ae0d0403f85af02c605a47418e69007e00bc2d28f25090e231419d824f1da609f48dc486180be218411b48c58f361bd431d838d071608bc1f7864d100a23a448e892a8b4b11f401383330f121df413783a28b473cbc3ba877d254e3af407287d11e6a124c0ac86290a5222dc48a88c50b4914ae3ba877d13e2274435586d919ee1d6c53492a70d2a1cf43e884f11e5e3af407292ab0fd23cd40ac86290a5611fc95480ed22f114ae7978f35092613c43c3877d0ad6168c4628915116e14ac78e92a90b2a03b40b0807e9e3b132c23d91b500423c7426a917f1c7d4aae79792ab0b5e01fc0768e4f09f63cea955cf2f09e211fc79284f71e754a9e5a58b390fd1230e461884d9242213294fc5b300fd2ce60b58b3894d31b6437180450096145453487e3253e4aa4953490f9252243c3b852a99e5e3c9427c8e4ea54f1e1c023804b0efa165450d8f350aea3c9294fc0471d053b8623088c099ef1e1454589d113e24a7c3be877519ee1fa43a986ab22f23cd477887870efa1b9436c8047008a01240258e831c9e3b841898f250b2a0be42ba89a49097248c425529f93e21e144e88a8b19ee03d407c854b0a8e4a7a952cb3f25430fd45a8529f8c8e3cd475e8e3f08b23c7426c862519b933de32387ff254203d407c854b0a8e116479d8f1d1d7a38fc26c861b253e33da951c5d7253d211643c88db10894a863f186ab14d201fc0b681691d7a06cc734529f8bb6337294ec10102594a6e94d85e90bd617b469e529ba536352c2fe8db6a53717fc3018d38a53334fc3048da2a52f36bc2f88d48a2ef17cc2fb8d369517274435589f10db22a2c3ad83c122ed17566ba8d810baa339a94ac47d0a354a4e2a5807ea2ef1df43ba87e90f121df4949929522ee01fa94ac0f908654a4e3c4877d2523011c02483a6a51f1e7c488c91d12221dc2942c841122a231241fc921107d4a0e94292831b594a162ff86091a8d2a2e545877d0eea30761e087e891831eec2bd88c10cc92a2e3fe8da113a21f8c35589f1151616cc60e8a69809229a260ecb4b00fe03cc75e81b71c7d2a2e3ff8a8b1b9e2a0c60e4a8b93a21f8c34a89f1251e37d454585af02c636d42ff87b70e3a200465c831b0fe21e243be833b06662e4c5fe829f08364a148de4a8b95164a02947c9d10efa1e243f18a1f183945de0b183a0983b27c44e887530d562d2c79786271d792d2e0b68b3981ee01fa534c7890efa0e7a50fc04700920e8a506c3f907ea259a4e8c7750efa0f043f3478593e21e143be86d90eea29a44e8869f0eae1d5432b87e70cb20a5407d803b00fe006414a83c90676091a4e8c9f10db22d2c4e882950d561d5a4f8c77d0db21dd43548755094e1f924e8cb4b14d228344f8917710023c341a089d093e32d2c5348a0d0dca1b64400875b251e3c344e880f505de0f244f88a1f183927c61fa8b3893a30f244e8917b13de0fd44e649d193e20fd44e8528f8ffe375c54a8a9700fe152c2a38df10baa3442944c0f900fd2d2e5348a0d0efa1dd43f386ab0d522d2a8bbca95152e4a025a5cf0d16960fcc8bb4b4b8db220044f889ef25222d2c03f51778f121b643ba8b39071600dc1fd8a9700fe4a045a5c75b01f210d259cc3fb18c529a650687890efa20043ba8a690d3e3c341e787e91df605b40b4838b1cd20da46318c1d086a0fe419d8b3894d31df43ba87e502de1f9a50fc3ff169528363be877507821fa45348a0d02da3af2506ca690eea1df41e087e70d521aac94491771d7a4a3c37186d90eb63cbc50680f700fe463c0228f250a2a393c27c8a1e94d31dd43be83c10fce1a5435486ab0fd24a248bb86d9252a4a3c3ad8f2f14d216a49494a69941a1b8c36c929700fe463c0228a8f14d23c9428a8461143d4a5e0798e3f1e5e1b8c27584d719bd4a3e3ff928ea52b1dd43be83c10fd24a248bb87ff0b664a54947d28f0bae35b294acf2f2527189c6bc529193e227bc940486190c220d241cc05f1072231a947cd6d1af2176c2a18cdea51b20dc48a88b6941b3cbc371803b006a)) (q (ReplayFast.packedGroup 6 0x22a647f88b8914f23fc454489f922a227a428c91510a1226648a88a690e72264439485b91c6216a474c90924952376484890691b7247448d487d923a21f244bc91d11d1157644b855c9193225c46e48a3912e228a45ec89711ed22ee44b88c8915b225c45d489d912e22b244ac8db112921e646d887890cf236c4334829924620a2431c923113921664918858904f2484413483d9242218a3b8c9130ee120ee48687708abb22f42ae405f907a017a41ac83b00bd20ce41a805e905720cc02f400b9056002a414c8290015455620d87250fea05e415091549127224c44c893d1035481e38a863d240d4b86303841d02fa0f643b787f507b61b243b486c51036233649a8929119a17228cdc7f523350f5e3fc83d687bf1fe41ef43d98ff20f621eec7f907b9206e3fa881a8b931fdc2e4464d8c761932327c63b0c9d11060258440a593011496451798e0e45e267bc64319ed4ae63fe92b8903f1ff440f526b808a49aa4f8c64113e12a262988a8893e71c144f952b18e0a4ac2295c7fb0a5549f6025927ca4ff0a9493f48238ffa208a930c7fb24c120763fe881ca35f011c8d740a581e6029290cc63f243146d602591b4a3d71cec8f551fb8ff647ea8fec72323f947fe3ff91fea3671ffc8d951b1900246c28d2c2872349465601b9194823f00dc08f52df8112462a137c04904dd11f6025847c8903012c240447b809611ea23cc04b08f111fe025847ea213012c88448218ffa2082412c7fd1049092601c82488b9f1ffc2e745cd8ffe17322e5c7ff0b9517463ff85d0815300d405440a7806a029a116c6450459111e3218446824b00dc0924121806e0482066c0450199034602280d08cf3190433c5171806e45c20a2c0470289033e02280ce8193011406440cb808a032a055c0350155048e01b8122a5bb00dc09346598c7e196232ec63f0cb919de32086768ceb190433a42478072091a127c039049d092e01c824a849b00e412644538076114a228c03b08a1115e01d845688ab00ec22a4459807611621f2c80107c90f9e40083e687d320041f443eb90020faa89ac7f32269196e31f865a8cbf18fc32f480d8ff62032404c7fb1011201e3fd88068a0f011428352738fe649ca32bc7010cad3c963838f24a4d31ffc93452178092485a88ac03b22294b6e16082bd1eed209e413800aa5b3032404880930dd14b5e85f90bb0fa642aa96ac47d0c86110c3c852d38dc20ad4159879125a315842b18028a59f41cc966d0d90c524372888c71d0ccd22ce3fa87230a02206c88888b28a0f03bc28392c88883110423d52cb8eee1dfc3f252c98126032a963c04500920c4a956c64104da4ab295dd2bb0c12183c58252bb95ce4ad63068d3aa53f1be411a82c4a52b0d6491352738fee1fd46f5521f8f821cb4320869524e546860258590a2ff18ec31e8e00a2f30cf44f451458f6e1ee46de50a99fa20be48544a8582762a12806d049201306747be4fa18f82164c3bc87e89e8b1c9438e8c068fdf008426292948fdb1fb43b987ee9dc32a8431c4cf7893a128c2234aa18b624a7a4fec9fd19cd2a660b181610fd12a2639684b90a2d2a162d7859094ef4a44011810f04de0e9a534c1b3036e3d52513d00d1f4213e48044a0f9f6a3e840d18f44941b005400b819293fb17746ba49f38e5a14c43ad49e98e5a14f43ad43c38f860f0c09b83a093b71cb435485370ea901863c280609293224c44c91788ba71fcc90f406180c20034035806d0ba60ccc397875b13b63c941e0894893b70ccc39782af062a0d643e183c124020e8421981f3043a14e406545d38f0a14ac52992bb0076195c50692b90ba6264c4e689b913b61bd43cd89ab854221da4d3c7c319ed21de20d8a0e8ba714ac52992bb141a21dc2e94949882e10b243bc3c10572105c95a46cb846a42522e9d2b9257600ec32b85d3135627bc4c08a99083621da2e9c035007201bc2e9896306760bb43e183c123861b748d084330eb60e7c3bd87e90c5a17944d345d38c764ae495d803500c2004c01c806f00e21b2c4a4841b0832263c4af87c307820cec53482ed1516470c33d86dd0dce468410b8aa1074a33dc390814303e607dc3bd878f08fa29dc2e987e90a362a142cd8a270ab64a6c7704949a57200d401c806f12d627f419d82ed0f860f0420f91c30dce46841cf843312920e943c781f30ba6177c4f446cba5724aec365887713e5283601a803907de288450689b907fe25aa510c33b05e5283e39289318fe624c2444c153237120c6418888893e71e743f9803b0cae258c4b58981224a1bd490f4877a57600d401c833b05da470c14d86dd0dc21d6c43b85e5134e150c47ec5e7133521de3e187f30076195c47e887713dd23f639287f30c761bd48bf89f3224a17944478a891212150c29c88fd141e451451052c58ef2160c3f4517f8dea1e748bf46cb8076195c54c898f067629a48e1867b0d962a8295dc06100de0044038801300da4aea961c63b11ca21ec326836f0cf60ea43f352c18f361bd4402c7f310094afe32092aca57b0cec15482eca5771f0c1e0835919ee0e8490b826f0d2a1ca43aa87ed0cea161c2db853908f14ae63de881e90ff21fc438c90910e14ade3bd87e6a56b00dc01c92b3a11e40041b590c0a56300d401d854309dd4abe39685390a3144961509124a55b1a543df89f0859f) (q (ReplayFast.packedGroup 6 0xfaaa28c1650241513e3318258a89b213441e812b04ae070c17a80c8a8971b5437384eaa89312a42ab874f0e921ba2a23c7e328721c0435951bf913a215a28cd1bf0a31511607d8556a887127c23f54418d9a1b6c275543f8e264e32a1ec16d0b7950ee39f9106a8731f8c35a5437a7be04842df87a5021550d61a89402a8671f2441051e18f9e050c8f09226a8631f3439a826d0ced50be36986e705d550b638891d2a857136c27086e8874b09f4018803f029a496a1cec3a50f060e72a14ca170c0628c2a13c50b0199509608a808907c20662a11c1150f2150861a88790870b0a4c011810b070a507e329824aa83b0424090541b87321e42a0cc65508a9505e42188d8a82b0224053541386ba00a29fcd3f910810976433825ca823021c07480ca902b444c8b388148ecb1fe43b288e9111e24e440a47658eca1db4a07d1f1281b44b41eb540b811603d4053540989861742a03c28f049550161488248a8071f0c1cf515180764542294c4930c520394294540191b61f5a9ffc7b50b3a17a42bd53fd8ed20f5a9fdc085016d4fe6428812aa7ef1f3433c53f58e4a0a8449853f38ab635da9f8cd9f0f3231129f7d2d10b254fb63db921d240a16929f5c78f0b25469e24c91a6a7d3236c49b53e7844208da9f2c2d904914f8e733836d1d9d4f8601d803509d14526400835922914f7e0b492dca7bb05b42db807704394f6e1b083eaa57b4af418a53d981e202aa9ebc73304d619e29eac84b109d4f4e39986e8a7a302240c953cf81d202aa9e6c72510354f2e3d4840b06a6202436a83eaa79309fc92d45b9881216e29dec359277a445a9e3c72517f54f163d88816a7871f0c9bd53c184da0e9a9dfc10f028929de53b826f003e064a981c3bb26054ef636e922ca7771c4440453798f864de29dcc07302414ede38893b588262022888c72522214ece117864ca7631ccc3e584770ce94ebe11a879f0c994eb620f8816a74f107c9d353ab8ed2206a9d4c3f512114e9e3928818a6070d4498153a5876a101421753a3880e4d4a9d0c3c1085d474e3d48808923b10248e9891d10114e7e3ec83a907414e761e087a10fd14e6e3d98910a7331ea49cbc41110114e561ad826ea7270fec960539186a20eec1c4538f854a0c529c6c2a50dd14e2e1a992d323614e2691086e8a6131eac984537d8b524df29c3c7cb0f214e1629784b926931ccc9a453838f5645329c0c7bd10414dfe0438028980b1c94602537d8f824dee3d2937987921fa29bbc2450cb14dd637e8b74a6e71f2c33b51c58e4e47129b8c2b507d14dbe33d8676a6db0abc9a3536b8f2a365a9b4c83b12494d9e03e80790b7d45063d29140983f307c63683f3197d307e20083fb183d4d9603a80790439247636686d51239474e3b9877b23a620929b1d36308020ff45ce536398da100c59d536188e600a29afc17507b10b9617286e8a6bb0914386865ea6b71c2c22a5359868e0f729abc29f07b54d5639d86e8a6a70aa41f25351812203429a7c2a9268d4d360459186a69712f42e5534988ee14429a3c40523614d163c8843f08a14d0e8968816a68319ec22d8674a67f19ec2cd87d4a67b478c402533b8f421efc347870922fa4b6432c841308220f34114c229048d4ce621e8478a66f201493883d8a66b12ac33a5333838a40ba998c10f235d4cbe104907e9147112c451805ea65b1c24995c7a7100d4ca649187d5117322e448b53278e16113c8a653258fea10741a3881b2647243c49a532187520e2298fc08f01914c763d092d909561fa298dc53b0c6d4c6614c86b0a62f1e5c33f87d6a62b0a6435a531382ce048a988c41d11264b82987c23523114c3604780d090f3042c0914325906a21e4192530b8a5e18d2984c24507114c1e8de9106a60b0a1413b8914a6071e941c55301909a20aa97fc08f24d54bf604780caa5f71b4c40352f98a5e12e428852f78f7a209297ac331065e01fa979c739222d4bc63878806a5df10248be52ed8e6e2072975c59d22054ba607c821ca5cf3efc0e78faea5cb0a048dc52e3851e093a96cc7a10fcd4b1614b86b0a5870ce419a807e864f20d443c8326a57b03ac03f529d8abe172a93dc2970f461ac293bc59d0fa9499615083dea4a30a5c35a524b8f7a476e39b8824a39703b406751c5853a23a28dfc6db0a2546f686487d32205469e21e847ca3131e7c96151258ff2471288fc7f924ed44663fa9118a2231fd48de510d808a4b623f7c0150fdd29de1ae8a76918318f44604b39a52249ea43ac31d10e928863ff910c936b00e48d34933806a4622494c7f3223d248e3dd926492431ffc8e5491d8ffa494248dc725237d245631e911092271e0496243ed90020fb2486c1b1136924263fc9124920f00fc94e45a58c7a169247fc707144123de38392bc91df0a5459c48e78e36476a093c035024d0dfe0b3837e8cd318f433443db8ff20f6a325c63b0c95199631e8664846f00c411b444b8066112a097c03f025d04b601f812c826700fc0994131807e04c2095c03f02550476017811c816b00f405a40b7807a02da05dc03d017502e601e80b884b3010412c425b8082096a12bc04104ad0976020825c88cb010c23244678086119a231c04308c5205e3fa88168ccf18f4333486d925221b2471c92911cd20ee499883a917324cc47748a191fe2282421c8ff1085) (ReplayFast.packedGroup 6 0x12742df550790a604b2a82c8e9111e0f72990c6ed2641540e0b292dcaa03362433e8d90a9ff3394670867f19bd53f609688c30b4153ee0848124a9f3035492d4fd3823e01944e74df38c7e19147e94def9bde37b43438df29bdf19fc3408dee90f7459c43d4ead8c923ab2a7bc14b025953d6021803f1ced53ce053801d024553c631f86411ac219fc6af54ef8efe1e2c2c94ef99e7a3ccc3e98ef8a9db02fc28b54eb8c7e1914149824aa9d318fc3218454a9cf12842294a1f8efe1e3450f49cf806e273aa0dc16725b94dde25080f509be155a1ecc93511160f624a4c41b1292242296aceb9034206cc55b8e9d1cce019408f5299836606dc70f4ab783422ada106c5a30419495607a854ea22b18245724fdf831206149014fdb8c1e34e27e9c29104953f06407929b25313e8e7538ea106d6395273ecf211e6215d473e4e4f865a1d5a55bce9d036606dc7338e39139f04240449202938718fc32089af80f601e435848c781f61552450c7170f6247c242ec7ab26ed162e24f858a809f00fc0278fae907320e42d04671906a221c8cb40518d9a1b5418a404f80823f0c0218fd5009e0e4c7e480510f4a21747ed88a1093e19c2450c7ab0f4a01047e180431faa162c338485d82c6161c339c49d0b7501460208fc307263f2402780431faa45c47d186731fb6058c2c3849d0b7644543d187df1fa60e440288fde8ce745c47d180411f860e4c7e4804f00823f0c4e1836b1f820e4432987a30ce33f7c3e98a4c8b170a3492a4443887a11521ccc8a1118d01467e0836b0c92273a027c0411f86010c7ea8e4f009e058c2c3849d0b76011c1cd839907261f9c33792d4809f01047e180431faa011c7278e4d009e01f41cd839904ca014496a404f80823f0c02783931f91013e1d4804f1f7e01047e180431faa393c726858b00ee03e4023839b073246dc028879125aa110c2b4867108f2163626185168b170ea40278fbf02be01047e180431faa011c7278e4d07360e648db8051028a162c49f807e8b17013c7df8fdd1fb6010c7ea849b1fae187410b8a3880a3162c2c68790809f01047e180431faa393c726804f0b161634a0d404f9fb6539c10380411f86010c7ea804d009e014451c94e90cde19cc7ef839304da3f443e28fc90fa60ecc4d78ab71106107c106c85d041953a60208fc300863f54727804707360e6496a849b0c6d19ce33786730fc9539e30f8fdca9cb3e8c1b58fc8a9c7089412350ad81e6461a852d0a505ee42b29ffc55b27fd53861ac87cd0741537e1258391052619da1f2c35f05660f92a6ec65f05264532a6dc71305e151fe0b4811ea11b1e5ca3f4f879f0e423415f90ac9f0703cc07d84e89e873e0c0f581d71e863da43a8c0eb263d1d363a8874d0dd1536602380450409483e0c5920f24b1535e25e85cea4b3062c92c922ca41f1e3c90746af8e561abaa6ac75d08521fb2a69d17b00fe1aac3f65471a8e2245aa68c7cb2715533e37a867f246d474e20591d2a99b1f0c1d054cb8e062032a64d33d10251d7e940875d8ebe1b343ae54c78e0a150c3aa49238c7a248a92bc70324ad53160af8144a9871f1c41054c18cca1f5422d859b0b1d52fe3d092f0a97b116c28e8510a6531c6431e868126511cde39b9116a97724b446e8740a41f1744264920ea973157c2c754b788ee1f2c2c7523f8f7248fa914d22903161b9c91654b58d0e1f52a59c7a122a552c60c583e6a33319048cc54af87de44caa56c695118944fe400913ea95712f48ff54a98552101c89954a78f560914a52c40f0711528e137839ea943130c288547da8fa1932a4fc7d511721992a4ec7d72937236c48254998e06201aa4bc68d0e521d52a4ac5ab0c6d2076395881ca637085498d549388521fa2a48c293049d523e34787eaa91b11848fe8609127222c427f548b8ffa1f24a1054898e2e1bc42928740a90f0a7c1eb54798e1e4e62a3bc67b28db0c6c3a153798f9a1e42990c7170f621a1ca3691f0a4230bac1788339014d2cb629792109347268c96083ef08060fec5965237927224dc41b88db0c9a1f5c1179320965b2c9c9068bb2934717943778b2d0bbe179c5ea8bd317662f445dd83fb28de20145d487930f2a2f6c3e184bd1342268c1e493790b6651e43f386a722a2151410d8634a27351dc49c4b2d8dde2cb41f788050f3a10145d44b2d8dde177c2f38b2d100a1e4c3ce8ba906a62f544d189a117a22eec887818d246e1c2ca428245047a44e4a43548586a65212a43c4bd246e13b427280f5230d2cb62ef840308022ea4a43920d1659521e1a987ab134626845938bd1048a443c0c69485a29e0e240b381208e1b091438682eaa9070f243f65401a80224daa40c6870c9a51f43eb547f8d0e192aa3ec8e3123151ee3a086230fa94ece41b93b2921721cc48554798e161394276914d01ea1a9c352807ea8ef23743a154758f021faaa39c7c3077646b2a38d113102551be3ce83f510094dde3869376a71720049c5546da3ee1d02a35c6ab00c201faa34c54d0aae03bc28d54678222044ca32c7df0fba1e42a31c023003a04d49f7546182165142a2fc2fd04ad4f4e23e847923464f4aa2ec11302221e42a2dc08701d2461c0539411019250fe25c873b287d211e44e8846a8b31cd4188545782020472a2ac6cd0db613a2277c4ef0da6139aa29c35f0566)))) (q (q (ReplayFast.packedGroup 6 0x49a404555d98d2a1fb2808d01109c9139e91a9365043a552c07c84e6abaf057c0a295d58ace172a273c4e726b74d6c27555d389ce13ac3858442ab9b0d64ae441edab9a07b246fd24f11be18aaae8c0eb25f93f662f28fd8ab9b216c49d55cb8f020e82ae1c3b523594e7e01080250aca06442e84fd9a14a35d42f18ce7097a3f642e552798ef60e828b1c0f1219f02248c34fd9a14a35d42f18ce7097a144c3c0855f1ace4f748678da124f234cc57c85f50b9e4e048c08d9d261a2f742ce80b31fb1433e2898af90abe359c2fa85650ace1e043bc85e319ce12f452b8a5322c6173c0c7802907ca10943f490cea2c7144c57c855f1ace17d43ff878b0f021de4a308c9f02ea107482a856703220224880cf8d037a400a289c2170a2642962ec95c28a27085c2898d6b042e083c1099101237a42949cf84bd0b961e0410b91631042360a8b1c217097a172c51d8a3724b232541fd85650ace00a494e8d5d0ef2083c10995cb1afe1e548b18939126e24d447a88dd11b620b4ae692c1100a35e437e932716e201fc11c86eb0cb149663c79258ab9b35fc3ca87b9147619ec3eb83a92b9a573c4f995d10e4634a2ae8c67b085a27cc1f78d292582248c6bc868d1af5573e38282970ea6454427255cd9afe1e546be86ef0e2e1d0c402831b07de10b28b1ca37147612f494e8d5d0b961e3c8fe8d290b9e49640fa8c95151235f4450841b22c62f4aae5c4bd0b961e043bc8c1cab930f041d055c78dde51ba9cfc217237a12f49cf55c58f2a5322852d1bd097a4a74852939f8312173a8dec5e719b9440610b8d808a27085c10782130bc617946ba8a5314ae339c3ff84bd253a359c2e587790f1e1e043c585670aca51842e79259031200a428990a58b6e571425384a320231c4c8c384ee8a2707d43c0878f0ef2179452b8a53041e084c8088d3323b636842f991012b8e429403f918f0952144a880cda10be6433e9758d9ca023178c2f28ce70be2433cae38d9d0b3a404488081bf21b610948de50cf8be207cc3c0878f0ef2295c529820f0426429403f9151273e12a46d084e50d9a2092852cc9f052e0a64149828d071a08b462182ad054e0fcc5ee8417214a433a9cfc7b90f021e3c52b820f042601f4ae48d990e0a1504272844f22a2362cae38d9d0b3a1e5c8fe893711b64e7aae4c7230f72081c9278521127224ec47a882f0c5616746ce95c70cf61a6c4918d92ab8f1e043bc87e49183118433f88c0ab8b16dc25384a309c9570e2ef8d8092c3123421c84f712c1570628c91a72b12468c3998516ab7f1c0432c425d84ba22aaadec4792aba11f2a11c117284556ee3858658ab730b4c374558588725612adbc6190b8a1842adac22104ad56cea1580a6ab6300cc246925aab5f005c0078169094e01faad6c49d00fd56ae0429554ab53132c29355a7913a017aad2c4df014d1d3e3a786b6aa6f0daca9b42f382da16fa174c2e90daa0bcaad1c363075d5686097959fa37e119aacec16d2a954de6011826f06ba4de2acdc1f528b5566600e918687330e642d05597894a1152acac49f08f9564e0b787e3095616eaac8c0f1014d563e0789186ab1b1dcc1cb838aab17009421b81450ad6118aac4c43d09321142ac3c4df0a9d505e25185b68c27036c27d86190b8a02dca0b8612ab0b121c2315583853201faac0c14d050a55fe09583b32afb221c42a557b83e64efaabcc08101aa02daabbc7010ead5176a2e8144aaeb127423c5573810e03a40535571887225862bc846292bf25844af807eaadf129c31685bcaadb02244995535821254d2ab5c00f002e01faab4c00d002a01fa1c0c10b02410dce1c083730f21559e03980770b7d559625380f90a9d558e3e087bf08f9558602184391145557e29d8aa0aabb1ccc33b555b86f64652045c08b011a1ba232ac65508a5556627d81d5016d50662529418aaaf0bf405a54e3850e538aaaac4f9016d554e0ec82f9016955460ec93fa88cb10e43318464aa9f058c9df554d81d2461aaa5c03501e201faaa4c4850872118ca16c44b10c62292951c51909721444a20873b2a41105620a942c8bab4a8c2ea55478e023b4a2eac5d51ad6178466d52a3a54617524fec9fd0617177c2f38cda860b0c1418586e8aa8b15d4096554380f201ec33786b4aa8309dc1d746538ca60e42a9fc8352a7b221c1d7553b90ce096aa9cc07700ea1154013824aa79300c40a7803f092e4f22a9bc27d075d54d60b48120a2db01dc8b6553385320a4432c420d81c60832a98c5550a9e1c14276552f81220c14066517581f645d2a96c033091e496a7a4c085016924364868f49033e3d42a95c8e311e154a604792029d871b84a944e5f9cbe3b0c779836d1cb9391e06b8e46a76b1c443bb93b4aa530bc4a0382eeaa4f1a046c25525829204040954f198cfe363a78bcf171e321234795552381d2548604380c89c573bcc0da8e2aaa3f00e401a82f0aa3b007409043b1a4b61f4c1d854078c7e1914a03551b82d216faa8cc1210715545e2518454aa2b0e2c1d0951382ba041c0904e5faa26397c1b38e56aa270da41b58ec4876322141d84ec9806600c47644f17892a124478b4e53aa2606c40cf8e52aa27397c0cd8e8e9c6b03740728e34aa1b543471681af1cbd54360d8950caa23005403180a6aa1f021c066550d836a387aa85c16f2a13) (ReplayFast.packedGroup 6 0x27c37f82c882cf059ca0e56b189661722921c71924855abe3408742ad5b14bc28b56ab8d0e384ab54c5bb0c6152063769480ad4f022c05356a5ac46064ab51c40d24195a8625c9238ad3f03cc055569d8d9a1b6c272569b8e361d0a456c0250249017e02f88ad0a4d5a6632c865d093210f43858450ad2f012c23a8028a66b16ec3399334ad2b03d4867569386220c3c39d92fcad23058c0a2568f84da51629e0c7cd2781380e3408e02ad1b011c0228202a9bb56248a6849f29b95a2e0c58927924e1b9c2e75689862249ac18c568786be5924916568584ce0c3aa6ed4dd0d6a4532b41d21904dd5a06137839cacff1ecc38a86810cce22e43eb567d8de60b22b3dc659223a197ab3cc0c7040159de32f94dd048d59d61ac92670abe063c2b28b3904ce00a2b39c7b10f723592b38c7050e5a12e454485112a9a110c27452398e7648e2a8cc2af2459521604480a8a7671a1c3cb86ed2272228418d893927660baaa02c353290a04248a79405071552161a99485049201e41489518acdf0a6424f86b6acdb0cecb35c7070eb505860b08144acd309b43e69431073e19ec1d487d6a8ef1cd418894770ced599e33d8742a3630abc8d85665817e1462b31c1070289598615682670459597e672809f16ed597637a879b0c99596e2e685cf0ace465e2648028a307159426385ca8a8b15148c14301a272228418f83211272465c8e08041007a0c028cbc8a1127220dc846893711b644e434387b12caa1f540ad952d110a465ab2cc72d0a2d595e15482eaa8a75924a2956558d0e594ea0088a0aa0b1fe4a8251398e2e1bb445086872271594614e929ea4bf497c88b526f8e6a50c4136867b24dd4cae49286c526554aae95592beac9f0a9438386e8a23f181c0be8819102e1b143618767223d59368859431093e11e2b25d13523c64e9a470c707098623820f6c7250c1e02cc0f6881aac93007c0118192ac8f1c6c3928d9aac8b1bdc37c8b54ac871bdc3768ce2924320343698920a93b52743a15211803e0a9c9085641813e0ff47b7563fa7d22282b1ec3ff053a0c7489a929f125f21cc497533da67a47c2949c54925254d7e1a383f326bd58ee10b8430a90f0d1c1f89486aa4f1a1ca935619852e58627a1c1c31e8551ae354946a8733123c1cc5561890a5582994c7bb265114a60ac8528a5a72004969563980e65072b06c15b2c190c5e0ec83168c2702143095379a42e4de2ae2c7b12b89554e0429552a8c701b4a31548d8e465232988c607262121d638d8874936b0a1c4da5289808e4a22a52c3b5294956ae06d95aaaaab036caaa555981b65562232c49108c955160a79544ac6f17948de539f898e4e7aa27c279289d511e2559446a8730a64a1c53178f664c5ab1ac4a30b75582624f9608abb7102caed541f8526507aab7c16d2add19562528654aacb18b4ab253e784e64f9a846c6ed21193b0e3678ec2a86b0eeca1a49238e3e248aa4bc701292d4f5e3e693d6a7cb0a3c9f253058f6e4c1248ac7b71229241e0a489068b4b1edc2d247f18f861fc2093c165024d0dfe01b837eac2f03a4b0b554d810e5532b19c165283954be076952e809f00f402744438932110aa87c0e92a1d58c625194e8a6bb1eac9ae533989324ce2295c6d10a5546d624c91b4a34b00e48d256278e76031c18c55f386ae57ca995d16707ad4c9e3509326a3b3562433a45c78dd6589c6bc85c716e21bf49958d808b8f47646c086ef1afa1aec8ec8d810dde35f419d96271af2171ca548c9507f658c4b19962f0f6258b46bf563388362f4c39782a5062158c61a394a718754766b1391d91af1589e37586f90dea2dc4b138d80ac5352a464a45c78b8e3604b148b710df21af69968d788b8f1bbc6be85c70d77208c6c145c78dea35e431f86fb19ba1bf45b886ef1afa094435c86eb29523254b168d7f0f621e54a538c3b068e0fd4b17841d08362bbc5e9826d0e5e0a9493f8d7b018e34a42e388130c0635ac3ff91908b8f1af435d86b90d8224e449b893511ea2444445866b07ba116c23085c71aba47246b5562f8d721b04a0754a786a20ed4a53562d8d3e58ae3d188c4ac531bacb13c41310191b260598727083e183c40d8939238222c418086c90a09589625585beac4712f494e4197852a065ab10c28f048d56ee22895bb08a9587e24980e71055587607a80aaac37129c2dd5619a5021ad2b0bc0872822585639d80c8ac2707e4b0796118e764c7ab07c1f925f958363e983b2a707091c9c18248ac171e8c32c56098cde11eab03c6d30a2d08fe09092dd003a55ac11f9186ac0b03cc867560381da4c7ab00c6dd0dce146aaffc73d0aa156be0b495af024157f636686dd05d557ee3e08598abf3137cac45175852e45d2afbc0fb052e1d4c1a155f581f2155aad2c0f52b4957ce1aa8028abe303bc2a755ef8e5a12e4af6c7050dd157ae510818d00514a260af928887330e6422555e98e0a12e454495e7860a03b488654a586a25292af2c7790f021fa2af1c5910f82244c2c755e1893611ea18bd55102064fe2000c83f109a02dc000812a861f0c5c36e830eabbf1a3ca1855dd897a1c3c2e587791011576e8d887a90daa2022ae4c3590f8657227ecc60d22523572273cfd91b02144c8528d6b237a12f42e584bd14761e3c3c0855f0aca575c273816b074113863ff84e10112)) (q (ReplayFast.packedGroup 6 0x1cec9c7511fa5c244b488f57f38c1a36b2bf8c2172cf15fbe62b840f17195fb619991e6afd70a94397832d06215fa622d85a49123475449e889111a6156c2ff881b0d871b0c2e457d18a865f42bf3c51f1a655f963408922afc71c0c94657e188ee1662734c72d0e0a39a2befc70311e55f76391860310354bee2e685cf0ef24beabedc7230c12206abe7c7252f9d5f668008ff3033e06d47f594151ead5f5eb0d816f0c655f5636986db0ead5f4e1f98bb0afa31c14926561b8c66586c31a57cf8e462f2a963c2a52d7e1c1c397924d11e60bac96397ceac770cacb1d57cf85264a4abe6c5430eb95f2e34b87cb0e5211bc33a57c98a8618d2b82c3332c755aee8c196baa4171f543a0859b2e091136385920b089a00a2be3c7cb0b25446e38a911a827301cc09c444d889a1392be2c3fd2f870a7418e96b2acfb0a841fb809f063a0f5c418967caf8358bc99e57bf88221ea489d538d8e764e329c3c641270d5eb6bd68806af7b1cb4af457bb8e0e1d5abbac7292ee95ee6388880ca7c31c1401d80352e5a4f82bdbd6970cf15ed60398342af6705ac10e57b1807600d427657af8b7e1652386c32b0e195ddebbb88a0a70f157c9c357ad8ef2172abd5c937103504e609c820f2e715ea60118190af4f0fcc1ec5341895e1d049a084feaf4b478c8fe5477855a51dabd1c3ff26795dd63809774af4312a42a7470d854a1c32bcfc6810cc95e763d8924eadaf1e9c32f96d72ced154e2a9923eaf371c5c91f5799867627cab38c5312ce15ade1fb829f0de65adabcbc4bd09c95e5689688a0af2719043568f3caf231474272578f8dda0c749d78f1d9e3a4a7ab85c7cd2e1556460449590af1b0c6c1d4843291d708d49d788eb06e14e5e38487a7272d5e2e20f91f087b31c8c0ba841d0c1e0f6440d487b868e0a7c11a83dd10f60dc27fac23507fa3fd2926c3332499503e20d87250542503a9a1c41d228618349a157898abe4522bc3c175083a0f648f85785863a1d0abc1c64d06ca1f5abc0c0c70e765dfe91c86e706295df68b388e4aef70d1c630577986a20ed41cf5777926a222ca4357758d1a1d5abb9c20708651c9e2598726aee30ccc187576f818e080abb6d12d26bd5dae133839eaed31e3ca0984c70ba15d9e9a78359136a10141da936d268e1dcc3e683e507ce501436a838b2d06544c1ce57658e260cac1765197a306465c2e557638e46183c40957618cfe245299fd3b1267e52dabafc70705dd5d2619d870724fe0a94ba4575d8cfe4eba335c71d0cd521de1fc829f0dfa21da57fc5ff15fd5d6e89183e504dd26d6a548359080a0ed4ae1839f2a2626d2b80c079077a5c02a85c5932a161662bacc2a107b937b63438dec847b1eac11e838caeaf0a04338511b8d025bb488d8742a6d30d1c9b4946eaeab0a94195968eaea71bb4474575181d6032aba7c0f72e9b0a241a1574b8f9e157c0a18592a8270d6ca095749a8220bbaba3d61d2d3e1d6aba2c18b23655d0e1bb8790acc700e401b838e8ecb1c8c257876482bb0574b3151d98152521415a9200869f1ca41a748278d1a4ec211ec243047a09ba1a7c68d23b245321a6c0c7061d08de1a7834d104e217c11b57418c1a368ab9fc72d0a621d62b9ec72523e154c693495310ba127c63e689f0a22b0a1c1374fdb9fb6183488a4fdb9fb62bfab9dc7170dde4cf269fc7ff0e5e464a45cc67f262e22e448a4ae595ca5cec30786071a7d5cee6e886051a955ce610181ff011e0332572cb151612180c572523b8e5e48eab27c72f2c9d5cde25185beae6b127c2c857338b2616442b0847aabd357a44f956d991165b62b98d0df1f9a079c81656e787c61ba2a98c5650ace5b9c37453e180e200ec01a806b2a624f82b97c7050a625ae2b96c5312e5712e4274572984a25bbab93c1bb1eb95b2eb1284ab2d954e3638893b527195c962518458ae4700ec01c865eae4303ac886571fad12099c04b571d844a0bb2b8dc4bd09d55c660a0856302315c5e3e6839eae2b1a34a18539b8c7a4e6ab89c77f06b248040c392910306480ab88c7cf25a55c3e04580a8ae1b1b7c3c856b7ad6e0f72b85c7330ce95c26af98790ae0f460cb2657058a3a18c2a3bc26928ed5c0e8d2838cae0305141d054758ef251d2b7fc4950b455a8629796a0adfb1efc33a47eb8ef61e0c3f556fb895e23a2393c72711d15be627b8664adef01240258678adeb1b9c17656af8e2a5abab79c7c723015bc6112826eaddf1c5434087b30ccd5bb634087b30fad5b1e31e96c6add7042c092566186b65982b74c4c30b9d5b9e15882ad0051508ea118190adcb130c91c56e38992131caf9802904760e229c8c7a527215b863d59326817b02f407e5253840207fc05e9252adbf18f438f88e8936b26d41c356dd8abe1e42b6dc027089a59dab6cc17307b95b5ea71835b244d5b5639d84c30dd15b4e0448198ada3115427756cf84da0e7a419c829013620cab37d4312cde442ab66c73b0a21242e4858746ad9701e435b56c9a9ae460c8b454818de608d434394810c9a1da479756c78f7624429b7d1c111ba0bfc3a1825126dd5b1612883a9073d5b0e2518450ad831b4c37382f0ad5b12e4b5655d389de1264ae956bf807200d417456bd804200940c856bba6ba21742528450ad7312e427556b78eda23a28c8c70523215ad63e589f0ad67) (q (ReplayFast.packedGroup 6 0x364c8ef871d2f5507c615287a9078e5d9c64f832d0eea1ddcb27872f0e0e2be420e87b10f261dec3b98313015a141c3ac93c50cf624dc49d88db10b61f5c1d483a3025207c21efc25104da5d846c9425386e635c2105c7b12f3a4fa4a5a40afaece02ba0f7c45b0d9102be2f29877310224ec42d8935111624dc46d88bf1272237445886b90f561e943d48c9f3106082c6c980af0e521ccc6cc98611a661bb4c0640af854210741e387b10f521dcc057867b0cee19d4128845b12361b2469993b11ace16742be857b03b20f7a057c2a10e4a10743d48a5114aa0f1c3d883630f261f5c3ea83a902b6167c0f782512222246c14080af0ce107be3d483c70b3a359c3bd87730cf20e8c22d8477025234cc05985030c5207ba105d877310224e449b88db1276216c3d48c9f310610745288a5511ea0f1c3d886b906c61e4c3bd87730cfe5d8498b93ed0faa094412983a902b612241d18129075e221492d820b015e07bac41c7a911ea0f1c35c877b0ee6620c6c996c5aec25b1498b58838f5261bc5ee5881878e1ec49368817274e107464c986f176561de2f287a915f1478e8f18818b0cb10641ed50cbaf32432a1e3c3c730c9432e3d59670878f1de49a598770f4a35ca1b9c7ab0f4a1de43bb87750ee61c1c19d96bf086a0dcc1e283c7219657f494985490eae5bdc359587f88ee5f849a493d7028248829fec819102e1b149fe472785421c9ac3ec939274d432e38395fd0eb5422e865908ab0f71de43b98598a7575e64b3853378fea1c8c25788e9111e24e49d583d68ed30fec0ba933d0ed24cda58ec67d163952c620294b0b0f31decc3358778f4a1ea42ef8d9cb0eb1c5c40c41f182ea07c2c32d8650f521e946ce58658f4a5d262f38ce4adf35be43a053f58f5217529b0c73304d6145c28880c326c1361617b920697ab1dcc41046b98f4a1ae43d58d888d731eac35c9871192d1ae635c87ab1b0a2f54c3287932866363420d83fb27e90f7e3b783dea87f1de49a546b98f5636145ea98650d821ae437786fb0dfa361c66f8b73076a208ca54840f1b1a325c3d8841b23e224d4445943f1af20fecc3287ab0ef20f6c2eb8173228e35b2a1fcd8716e60cec21a83fb042e0f6c0ba8af08ccf24ac46d892d11ea1ecc3c9877b0ee6199cb6287d69b0b1eac6c28d8d0ee646026c2c7730f5661943c987770eea61bcae19779076a361412898750dde1bec37e8d8719be2dcc199927f287e103c21581f72e9161d638e936d192e0ed43d89875083a2bc40a18d5f07f62014ae2892d0be623d46bc96ef2fda361ac3ac71d26da325c1fd933cb0e71cbc8c8533f8f261de499f58718ee626d2c37c3b52d9d61b624f82930d6d5b3e3bd87732d9d11c62388598b0d723d43325869afd61c1c19682610eae1d6c25486b286fb5c141be97ecb0cf0ed48f258658f561ea46c558638e46180c40954018f625004bce4bcd8e321c6c5e6552781ce5d5a78ccd871e32365aa80d5272a0161866cc8d9d0d0e362ac2fcd2f1a621a1c695585d8d0219f4704585b80f601e435887ecb0b316a49ce58578e2e18343dc8812b0ab1444c29c49d08f961460478190a337183c8cd55838952560ac27c4c3302161362da9102b09717cc3dc924eb0930f043e187e8847b08f41cf5847826e0efc1d058458f62204ac21c67b275d60f62099260a8d3111c2509468aeff0ab4b6a409582861f3c39d80c722be080cbbf983d04ce0984c2093ef0b2e164c04a846b0f1e0c5447783a0b08305b403f849d307f129c28c583da3c2489cb1384710562504abbfc0c70e7603e407b977eb077158c0cc5839803e008c0cc40b5810202d2c1bc2dd2c0960d63d08806b067059408f5831897214c42725355855e4d52488c705122160be25888e8afb747bca718676a23f107488f575d8df25d72bc9c63f2f2548ee400923aa3271ffc8c956db8e165b6ab43c2b32d0d5b563ff96d4a3231ffc8c856598a725962b06c2852c19184e0f08612aaa70364aa9546380ca518a386c40f0e194f863dc97daa5634ac49f053878ffe4e1a335c7b70cd55cb6382972cae271b84b8953af8df24ebaa1cc4ab28714e763e1939cb05b1c0c9cc582ba31e01fc0228518a99f1e6ca6752378f2e48dac14c0750d6d3cbe37c93af046a3cba603cbe9180e11845e55827ae7203b4101582587e60fdc59f4a6994d23fc40de8f6ab0471f2c39493b10eae1d5433a834108de153ac10c4a70a9d607e41091170ee61b3440444bb8a8613ac27794410976565ca6357ad897a1c3cbd649118a861d6a467c8cf11aa24448ea86c707b9573e38287552b9e1d6ac0ec5310a21606e1f88ba4b033027c7cc58178c821ca43ac808b067642b2c0ac7092e452dae04f8b6ab0271a3432d4831906244aac08c0c722d5526e34394b529366032c07c0730aa1603638c85210e81602e8ea83dcb0130a841eb52438de2490ac03cb8f082a3162bf0c7cb2fc160166b5859d1ab5393e383872f1c9d600e38b8740b0031bc45b057ff8ffe190439a9192a7131cb49c454fd829e53f2601c31d18055bee37d96fa8abb157400557fd82e65022bfdc7f90e4a0a8447457f98ff20a7c37988e8a96b1e5ca5a538d8ff64e32bfbc5390c69511e14c9446afeb1e5c37b864ca8171c1ca054b3b87ee0fcc59d540b86760ba4afe82eb281659b2970c0c70656) (ReplayFast.packedGroup 6 0x449c692430195be44a45754253815e0f1c3d886b90c761de41be83df0dea094c1808373099e1c9420d91f112725fec25685ca899f2b14306860f179e44a45e243738602094c0578773136a5b12180d76704a60f7c3bc934b2d9e094c3bc934b078e0f7c35c837d2c8a1ec439286c5083647c2129c3c707be1ae437a837d015e0d8c3c9877b099e170c39283731ad6085cbb38c9313560a8420d83f907de0c041298b6e86e7133c057877b0bfe619c3bd80af06fa133c2e18725078e0f7c35c86f506c61e4c6ae82172ece32444d582a108360fe41f7830116da0dcc6b145c397a2619c2ff8bce899f0df405784cf17a2181c56244cf815e0f1c3d88725099e170c8f8841b2ece1b222e1c0af0c0e0f7c35c86f50c7624e4bb385c32ff62b42267c0af2a7a15ac1e383df0d721bd43d8863b0f262bb430796b5083e133449c8937106e236c99f97671ade324c33f93ed2ff6192c26795488d932b443038c928d8b1bd431d89390b9a172c0c584ad097a5fecb6744cd8e4a5e2a1efc7a9015e1dec1ef8d750c0e17fca3d8af887bf1ea405783df15f218343078d67225234ca1efc7a9015e1dec3bc98671ace18248938d3286fb02bc3fa83c70d7218ec3d487930ef61de43b986c51b024db464f83b530de46b41cf8d9307be19fc38e88f123be222c47189050d9235d49a5951319ce1bdcbfa864b045e0e1c2078b7922860a7c57c88fb06fa13343a08d988d93295c52986030c0e17fc699934f15f11b163b980af0d8a20449b6986f0d92471cb2c860710b6107464951c7878e1ae45798ad10cfe1c74bf346c98ef61dcc1da839f04a20f1c35c86f505ea1ec43c9821706fa471c9fa8d710cfe1c743649761120a23d448f920aa38f1decc3380af0c0617fc69296a10bb63362408cd6b076a181c2ff91ad15de050c6ae46c590220f1c35c86f50f621e4c3bc936d30de216c64c83fb25824cf449286c50e46459c69697fd07b5216e42d921c90234db4bd5980d30c224b446e892b015e20441e386b90dea0bd41da986f0d9235eca1f97ed0c12363c6968687238e5b92c30d3930d7160369b697ab083a02bc40883c70d7261bc579867f2fcf199c9c957ab8ef24d2cb67c5e718f15b16568860d0c1e32448948c88ad6b181c3078d26acb335bc3038af2aa7b54f457685ff15d554f6303860d1ab54d3e04a8d6683e3106c89c40af8ef207c49a583c7015e1ae437a87b10f26177c9a78c9307f653244d5871d27e94d3e9b6934f17a22dbc39284032b89549e8528d6aa87f1decc3383b51ac25b3c5e753ff8596037c16253f597a261bc6b7508daa7a2152430c3ef0f4b0ed410b842e84471e4c3bd9668815f1fd41e386b90c761eac3d287a906c61e4c52a8a5127ea34cc391943f1aea12cc05798611b325e74376820b280224e449a88fb02b620dc46e908d0c9a1d043a1848f04fa0aec111852310c102be3d481f1015e0f1c3bd93ff0b36549c6c0859d28f5549e10b85430c714ffe0f887a927ea34cca1f8d75015e0f1c3d886b90f261dec3b99863126e22fc46d87d50cf619fc6c992c70e52360433a845b27fe51eec338d66a87f50fc0f853f589e21ea45288a5503e2132c1e387b10d721eac3d2879327ea61846cc979d0dda1c5c1059401127224dc0ad883711ba236c846864d0e821d0c247827d01ce168c45b947b0a4d4fd686581f1aa4e02bc9fa837d0f5207c45ee96458bce2eea0f8d3f5015e085c1e387b10d721ea43b98725076a61c4bbc94c723ce09441f7840f06365914ae28c9f083607c29fac0af078e1ae431d87a90ef61de43b9963719ce1bdc9fa94b1224e327c6999659095e24e4bfd88f52ef20f7c5ee5659878e1ec493688130e461c94696986f1789549eb2c95270f52338c6cc85e11af959663d49527015e0f1c3d886b90f261de4bce86ed0e2e1a1ca008939075223743a0874306361754893965929920fbc2898434aa4f549c3d489fcacb35f9c6735527815e085c3bc95270c6a129c89385cd0aa201cc07a941d14d1549e05782170c65531e1da842ea58f1ca4a63485b8d9224da0f7c7292d6a19d412881ee8eb31de43b9858e8d93236c8ef83c70d721dec3b996c48ce3103c1754629898659620f8c2a1222102be3c986b9078e1ec40f88629015e0fec37a92c1299226ac492871d2226205c20e8ac1158a5d5457940af8c520f1c0f886b92ece2d1433883ef0d9202bc64d46c98dea5e7438b8687127220dc46e908d2cba1d043a1844909a608bc28e831b18f250bc38984e4815f5d9c0f880af192a2b4433883ef0c522d14383833b06e64a3410d821919124b1c5d980cf01663f72338c3c70d721bd43d887930ef64b04a64892b0e3a1c9446d8c992cd22eca314c3c703e21ae437a87b10f26100ca648725078e07c435c86f52ece1ec43c986291766100ca64871d30de3262314c3c703e21ae437a87b10f261dcc1fc92c12992249438e9113102e1074bbc8ac504da2bca0f8d7670f522be464f81f10f520f1c20e8b790f62205c2cfc9351116450a0f8c7a915f25d9c64f841d078e294452a87b10d720d8c3c981f11b32082c89c96552642056c24995268627039c33841f18f520f1cbb38c9f15f210740578d810f621c1c0f88bdd06760ed4207928d086a34cc103817503d907c63d483c72ece327c57c841d0f621ae40f8826d07be))))) (q (q (q (ReplayFast.packedGroup 6 0x1bf42ef8b8698cf1f643eb859b0cf616443ae80ef093601fa5cbc1430f9e570c6c78b9724824a54145975b06b20fbc45c83a90f9e48a40a194a929c65bcc6338d929a9b427485e82bf1f35319e3d892971256236c3ec87d70b3619ec2c985910ef25a625cbd241252a0a2cbad835907de22e432e83a90f9e4a4491493851b1e52047098dff1bba319ca548603172e3534b1e809517ad52061ac92290f62520463485df18a15206920929505165d6c1f788b9075252a4a4092971256236ca8087d6a9032e64a408e00a70b5bcc9c28e0f0bbe376ab79ce132c0f177c6ee5385af3a500449a8687105a4a5c7005315a4da481433550a58bca42946ba5301837a3db27fcc66b08b6164254ad519238e09ba4c7c6cd2c0d22e61e092408cbb0d649148a3114f61974980936d0bbe275a32eca7b2246101c980814306b229ec9e091232de6004c038924107524a5412883c1084610948f5847b0cba3fe454a898f1172261a54ac23515293fe601b803500723fe47bb81af20cd2a562ef8a948cbb00e401d8071270a4c54c3d865ca70b1c04c3d9722a603498c53dca7b295225d253dc3c714f60ff44e04a8187fa275a53dca7b078e49041e094a900224a54145826f0076050c0e1856b081244c436a96d722a661ec2c5847700d600dc01a802b001a00e401d80cd009e3f34800902d211e43547c490e101aa0524483827f09224c0253dc011252a4904145826f06b248a40a1851300d627f453d93852e7129ee8528a810bca29ea87ec6270c4a43f245cc9811172260a05ec21301795ee635486ab00fd5ec63b987792f155eaea4c8550af4714bc28c50f79fae13f487b5791a1fe43ec27c8fdcaf0b01a403285b6a4bb1cb4025804509724972ba9c723308927b62f289ecadfb12742538510acb748e4ae89810a963460c8b4965aa41f1a54b7e4b1f88024a5a56ec35329612aa655485f30bfe3732554cdb30bda36a2552d43319362b74ba997912f0a37045528aa90c1a483c58f57919c325e162048920aea7366cba9974515e92b76a198d9b2f0a2b74ba9c60f2ea55e2e023804b0b315d4e8948d2e95bb5d4cbc296230bce2b72bc2d7532866358c6cd860d15e95d4e64d818b29b22914907570d8e262cb2b84c6fb19c507b620f81ecae0715c42ba9034adbb029c0558707011556b602595aca7ff1b9c36a97b0a6af107c875488987ee4d5a327c93710fa24e443888370df20a7c1a383f10f3e08d49d782c506de4ffc1b8864f09220a0c44456cf87f20a7c20d96c58e4a24c2448c7b911215ad637e97a2ad6304a4b50c25107395966b0d96478f021e3cc2356458c6a586c253980ea6e3032498f93709f9f071c7e7563f8ab65ac2a34c56508e651a2485c6f10e360c7448596b2ac5f48749028914aba3126c23e54d18f72183440d54c186360c3a3b1c763100935263dd8d48a93f02bc3ff86df09925c22a3dc7ff2e1a1742a1fc7b71035503613593f6a7eb521c89693e0a7b71314061851aa69f18ecba945d38ba60f723b5c76b0b914cfe1509864a657190431f86b2926324c4995876328194cae8f8876112614b1e3e2826ea52f1bbc4025277876a103c21651d7852609228e3c35f056648b2865c08b0149232e1ac80af076a10141c446c3a226232c2ad85ff0d8648fa6a4c71f23ad2f563db94c8958f0494a7d93da94bb02240144a598ffe5b72449c4132f711d9e3b787670836224c93249b5883a183c40d48c1ac5e5f0499588048f5707fc04782028f5302bc01c8037071914ce29994ec8d7302bc1a9966329a119e694d92968b87469433c986d0ced0f1e1a89866847b0d4405783b52b865de4a8a9513081e08f4b81431f8e3e2302129c4b9303902be5ea80ae846f1ed4230871f04a502be05787ab19d21ae43d48da10dea1fcc2e1863b0f2608dc18f92c1125a20dc32584492ece32841e38bdf136a360c86588111a6a1c9c6bb49b5815e1ea4334c5e51b410f1e05786b90f52368437a85c30f260f1c3d58ce9046e0c7c960892d106e192c49588db11ea1dccbe8986f1b065de46ca89ab04a21ecc33386690e3e552211bc0af0f52368411b831f87f6100c65094a916f508de0578d9b0d721ea46d086f50fe6297452c85c30c760d8c960892d124a20dc47a88dd22ce59746a48d772ece2b1c6508bdf02f20a844da964711d20f743a184b5096e0c7c11b4d49815e1eac67484bd0d721ea46d086f50b861e4c960892d106e192c22488dd11ea366c5638bdf136a591c5bd87410e265e42563c0af078e1dccc3797792e5236524dad6472f0926ae3da927691e3193415d874291c71c14272485b8f665302408c7050a865e5a3bac4050329170e35c83c70cfe02bc6ca87750b861eae2f3885a8eeb1eac3ba80af1aee216c05785d71b051eae33d87ab258e02bc1e386b90d0e366a3d5c6b9078e19fc0578d948eeb0f1c35c80af0cfe365405783c70d721a1c3b9867b0eea19d43948d9a8eeb0f1c35c8687015e366c3d58443097a19ec3ba87051022216c05785430bca360a42dc0af0f523682408d81709d11b260fa95d08d8b17e46a445c3815e1f1467443738f620dca267c67f0b490f7e20d8ac686fb10741fc933c86e758fca5a4301842e5fda129c67f293d02be057877b04a617ec2f685f306022bb4c338d5a860302bc12985f30bee17ec180877930f2) (ReplayFast.packedGroup 6 0x49a6f9d3af2efa521a5cdc0f30a5355a48c3436f89560baa178c29918d50bae14b932a824f2e6c1758299024e1cf436b86e10c7e1b3c32083c1076a1acc6358ec11be6127c2558ec906de3bdc89982f11dda3b1477f8f031dfa010c926875b181610a476c8ea904e614a427b8f0486df1b5c36784230eb50bc65cd83b518ea37cc09386e10c7e3bdc8998e1485d72e6c1b7812705e20bac1da8e111d863c1a175cb9b06de049c37082eb076a384478391331dd90bae5cd81270dc21b3c1da833b1c2237cc17542f19736049c1788e118dae1b3c211875685e32e6c1b781270dc21e3431f8f071dba37cc76782f11fa60fac77b8eed1c2231d2776ceed25493bde37086cf23a13bb61ff83f918490bc61b78b9b1be63b3c78386e10d9e38e417882c3174a2cfc89992a09dbb0ed45cd4ec39be64f8c63a4ec18c7e190414c84a50d653ab6146826e9cbf12ac9954e0b8512485a639ca1f1c152e6e0938b9b18e5385670a8cc698e731cc50f81271c171dfc3c683a1073e057c36b863f0d9e19043ad8757095203e4146946b0d65331613e82811d813196320864518c931ce32081270efe1e343228c73073d165e199859698e710cc632c33f066609ba5d1c33308652abe75f86491db917862f08ce886df0dbc557812717371dfc3c6833f0666485c1cf4b9587220e7a5a8d13528de2d421b7c36f155f19ec36781270dae1d5a1b7c3a9155e049c31f86410636382c1da842306763194639836f172a0ffc785436f974619fc64c836f17352e8e5d18cc506df0ffc1b74e4b9b2a19fc6cf4e0b8cf6382a557c7770cf618fc70686411c2e19fc4628e1a864b3ab475041278eee049c192867b118a2aba70ace11174a0fc47624e078d9e1ddc40343259c2a381c1924e158eee2314bc94e119c1a08d45d24e0b8eee2312703c12707822abcbc94e038e2a1c646a84cc18efe1e341d04c0b851a485a558c63f0c8201dc03a86b0955f190455786870cfa3852557c63f0c82380c70542d78c7e191416b887f851e09221b7c3470f3e0a7c11a929f10fe0dba556c7e909564b12093c6410c7e049c35683c1064b1dfc3c68c6f073d049e093863f1c0e2ab43208e11064a0f041da8d970cfe4b52555c10f2a510c9631f8e070c8238443bf87770fce365c33f8f3c824f18fc7038ab1155a1904708877f0dc21e343bb82072066049c21383a1073e057c63787e71b2e19fc77c8ef71e220c94555807504c2302c72581f7263e2c84916841919812aae36b86e1257a485a192c4270c82384431f8e070cfe3bb41408aab155e1b5c370807d0906129c90b8f2b05ea0c54073832503ee054c733815d0b4e48d2637c77f0c7e19043bb86ad051a1fa45cfc4ab0d61049e10390330c7e381c370878d0eee44cc8828cc11b2e48a433d8b9f276a386437a879b024e0e24117864d112e24ac9c94127a9d631bc76181271cbd2e7e33d863f1c0e19145cf91d70df24e44637879f1cbe0d1c1f8811b11d548a61039033220a365c3bf87770fcd44163709133198218fc70386411c221b3c3bb87d10cfe1ab4783880907f63862819c63f1c0e190470886e10d9e0f041da86ad1b2e37cc637867f1d9e3ae411a842508520bac5cf4e4b9c963c4417d8eec9ff3559c25385549bff0a74bc74c73877a0f0436786e10dae44cc21187570eb631ae254932a98cb31cc632867f18d52e5e36a86dd0ead2a560579663271524566cd8d9f0d0e363245cc6b5287212a431b45978e5e47a2145d22f06b2490414583e7084a48aa235c46b207e06ac7b6446b834206dc7b2428b8516060c23545618ac23fcc0db8f568ac306cc980446b8cba5c4c94a826b0f9e0d6494892d12292050cb4b987a85174a54920828b2eb610242b0846b06b248a42cb94c30cd7177c6bb4597a98615842358da08ac322e40a187cf0ac2165c3ce95c31881165e3e781431b3a15863cc87952b86310a235d29524820a2cbad83ef075209440a18b970ac211acb3f8597295236649ba88048b2f1edc496892b11ea236c3ec859b1ff111ae45c85611b2e2e5c1ac929524820a2c54a81872eb60fbc32e87cf252248a40a19847084a19ac10180bf00fe11ac2cb85a7250d19ae6ce825102861f3c94b892d11ea080c3358ff91a9e116c2cc92d104ce5ce431a95668ac324549c29241252a0a2cbad8359152a556c45c865d0f9e4a440a194a9078e611c211842529c615846ff875d0c6a58922b0c1c30ad6404c85d8593213640cc83e802f0292241c13d80e30ef2158401f88532902496c8828483092256ec879538586b21f3cc239241252a0a2cbad865d0f9e050c2cd8593084610942b0938529031644101918f017e58229c2d241252a0a2c1ac88b90cba1f3c94892290eba4a4c943d0a51afd319e22d9314922b2e5c1ac929524820a2cbad865d07521f3c9488143122a611c21184250f6e319a48acb9706b24a54920828b2eb622e432e82510f9e4a440a1891f11ea24547fc867b02de37fc211875c9bff129c94985be9a9f129c9434b9786b24a54920828b152a5d6c1f188b90cba5c4c1d487cf252248a40a18801172e37fc7098ddf308e108c21287b118ce245c88998631a9e57bc2ee8d169bff2e5c1ac929524820a2cbad83ef117219741d487cf252248a40a194a9308e108c2128dff1256236cb0387b118cf319c1014dff900a)) (q (ReplayFast.packedGroup 6 0x3044558f030852390a455ccc101ba3b644e794ef1e0e030402a805900ae37bc55784291d663a8c7658eaf087215d423395a11156001ca9d4aaf998203042148e6c81bb38f406f80e101823ac406e8ee6939f38f40708f2d155e38f406f80d51c8a05fc4e7816d094e19243bf878b0b3216da557c0dd139f030475d46499c7a037c06a80e1018237bc22486df0d9e190432489cf155e18b47838e6d1c863a947578eb71db23c0c2bc84d91d9613b46774aaf81c23cb24e7cf2d0efe1e2c3168e4302fe1662324c77f0f16164c71e8def0c92273c6f7844915571b7c36784ec939f39ec26c8cd88c9338f407086410c863c1caca8e791e4e3cac794857325950f5631683d487d715cc08181dd29f90f56a778f0685af059410e4135904a51ec7e0812681c705b488240dd88523302060c0591bde037406b80e3026a38d470e8ed91e0638e4714817f1c6610e433180c11c420b5c7118103038a0f5423391bf29ed0f560bf8e330af238da16bcdef02fe38cc21c8edd1c3e38dc0e885792b3e241a060c0dd026a038c71a8ed91c72035c70e8f031c5205fc719866305ae011455580c085af37bc31f864100720b5c54640c1826a037407180d71c3a3c0c7148e351db238e40bf8e330cc61b843c686411c46030471683eb19320f5471842d78c92389a060c9cf006e40cc09a80dd01c6035c70e8f031c5238d476c8e3902fe38cc3318def05ae389c3248e230efe1b5c370878d0c7e1904718922d0392326458b80c1104a45dc60049cf81ba04d4711819b1c3d04d607181351c8e31cc04389cf026a038c73e8e46939f00d495090331ca50fb602a80591db504d606b81351c9909760cb8cc0826b04d40bfc50b155d04d607181351bde01144e7878b254200d47818ed90c8a18fc9f2877f0c82166455b81b31ca2399472b8e591cc2192433185791b7104d60228035010e480c0718f031db2191431f93e5009a034c3c68ec5026a49ac06682f507da0974557813d01fe37bc36f878b0c8239ac7378e711cee39741108439289e32642e8817f10c92abe32086432bc1097607180871d8a00d476c825c826b3b1401a808701c63b6409a825d9cfe3a74819819b1ccd04d632280e30c7e4f9476c8087008a00d490180ff09e2142c65e825d039604d212ecf031bde1dfc36b86e10f1a19047458e891d2e11941108663115620949168e931932219c093841b289d04d632280e30c7e4f9476c8087008a00d490180ff1d8a13c42858cbd0f1a1ddc3bf878b28f63c0c02b80d31bde112436b8dd3104a3a6409380c905ea04d45578ec308ca198c12e41358a16011401a808724061dfc3c5863f161617fc2f68b011626163c09a852f1a9e0ca49e74dd39bde18fc3208e6f1cba19242e28dd29d33021c02280352406081c09e81fe82ff37bc019863f0c820884324882902fe374a65ec78d0eee1dfc3c5947b01c63c0c0268def00661b8431f86411dbe3b3474c8f211e6e088421c86490cc611946e988a5105248b40bf8cbc9db312a495e4ec59d8a07140e88e989d8b021c02280352406034c76280cd09e2142c76c4edba71604b276cc0ff00aa04ac02c8853114e06846f78e992ae23a5a763c43908c53b1632280e30c7e4f940438045006a480c781805705ea3b1c42a8ec510ce3a2cada8e889d8f03fc02a812a9d8b038c17a8087014a3c0c322863f27ca015c42a889510ce3b149c88ec72b6a3b6a762ced92b6a3b129c8c3d508414e2e42988a708c5038e0718eeea70b06cc0d08e5b139e3a329bfc48b24b5452e8a59524a6eb0a648a84e638366398a965c77f0eee53c43f28d649d1f06847475033808e40ca747c1b91d1d4a563cf88eaa4531c74ae24ef582ae3bd2723c0e51c8d3cf66bd867f1af13c6e08194fc9cfb3c0c3bf878d074d37be78d92952c6218bc91486cf0dae1d549658f3d1cfa37bc6bf5295a52a3c6a980c4f10bee2b927e0c4f10bee3f0296ac77f0c7e19043bb85430c5a1ab498c87e8a57b18fc32092bca58b18b494352bd8ea64b126d1c5d91b450bae36b863f0d9e190435682eb0eb545de20d81269e3f45dc7e04e7d9e5a3ce430e8f329cf739f473d85710ae639da73dcf1f0af239ea952c15f2af54a86023810f14b94a5625094e8a51739540de8e24a50f05b410e524181e20872914c63f0c86565a90bc1f3043947e6023804b0b294746022937ea20b129c2db4def8c7e19046f75033820e480a7e9d51d230d3c56902926c9e23178c2f28d009b47368c2f28dac9e1701e4a0e4edd808a3b72783c6410c865742782c0eb043929763228643006a2972781c289060e485a77fc1532a6d31ae14c87e318d53bf63c6877705ae0e2ca034ef785c65532639c0870149319613b825698171b5c3678c6518e6302c3ab4c7398e61b3c479924d1ddb0a346354c7386661b3c3bb83c10866201c6394c6f8efe1ddc63787e69c833bb40e281c71c813bce3a191f9252d2ab63bf863f0c821ddc55687e69d833b0402486d70dc24a2c760c78d1d813bb673681d91c853b7601b86450c86023c0848028984b3b7463a83fb18493b7620083f3198d3b3e7768cc7303631d272ece711cfe198c73b4e2b9de63a9c0d88e2b139e3972765ceaf1d46198c75c4ec98cd2360a761cf150c923b2a760ce112a3138561bd941a864b0c9475c4e118306061c90141279c0e) (q (ReplayFast.packedGroup 6 0x1c5c37794c8801f004c00784e189c225d2009c00f002600d401c8a1313160a94bb2400f801e294a43dc70f006a00ec43d400f8f52004c0078a3c90f712f4276400f801e21ec8fd853f137521ee0078865806e00d401c82351fea0ff40de8f6e801f003c208802b846a2702007c4111382102452589e5140a10241f78797006a003c006803900761c3c01584ed097a06f40d381991ebd00ae01b8035007221ec0d58f4c8027294c038806f14961ea451e926313ca1bdc3cb885f0f6224fc17a802b002624e449b883711ea237446d8865155e2904359871d0cfe4c14bb097df0faa5fd4ada8a4502b620f43a1961f0e812abea18826d0f9a5d5433d977912ea4ebc4e0401390be1ec4037806d00d601c419280132f3a205c9369753148a10745208a170666253c9198aae90cb1e5c42f87b10fae4c5c33d8864980344d440283f913712ce6157926706b248cc13687cd2c4e2ce258dc5f72ea52c4e31d928e961708d4b2042c18582420a580c1e103b2408a56acfbd03ba3e9a547cf511fde06747f24a37818e5804b134a318586259a4e7c9ef0f5227e2432d43114810c96979832500fe296c4e78865064a01fc5478a37146217fc5164aaf818e1cec18a830f0dce09b4b2d48f98c7623e4435929e946f031c00996e5309e147423e87cd286209b433d9627061e0a6c15282af06361d4cbbc8a2d13ca27044ba8a450be60d1c1f887170de628dc3a297f12db2240a547c865139e031c192807f2ad255ac8af9129155d273e192807f15aa50a4192807f002621945808143139e00e401d91c908f64f0452e8a8e96032b54192807f142e18245164ad5864a217c03f4aaf8cba06624dec9bd0c062722547c77b253a50c436986e70cbe5a3c19986b694bb50c413687e30739273e3e781430b265ccc3c793c092ab4ebc1f88f1c90cb0c9403f8865129d22ae3e780af06a2296244dc32b2d7d2196192807f25e6219452d860f142d2196979832500fe219452d860d225228b2432c32500fe28c44a7860710bf4bcc52d47a98f4e6052338c351076a1ea2270c41309c1192620e834707ea5f0229fc0af06a2598a270c2a50e22547a192d2f3064a297a232c049008e1e3c3c083a687db012402286e70db60c62192c049008a011c192838107aa0c3c1ce842904050f561ea89530c1225321eac60d0c1e286a1c0c04b0092011c3e785990f1e0e9a1bec37d0c0e183c50e437d929a180c4aa432580960124022873b2c020c6212ec0ed2e990966146849f0cde1ac20bfc18306c2546209ac02d007a53e208cd3df015e0e02058c6fd06f90276144839c809b0dac7ff400b9d021b7c3c586cf0eee002c02680b1013a0f54403862d0b9639ec08c84a925aa27f208cc7770f161dfc3f485951df2359204ec09d009a0464b0e80d3230e1b5c27086cf0eee201c06e4119a76a139c00540dda14a549a058c77f0016013405880dd0f1618b436f85cb07aa16543bf86d7104a049c10b953d1e7103769da84e68163381c00584e7013a0134b0e80d3230e0054aa6800b006a14fc4778e4d01b23bba026c00b013a034c6f784490dbe1e2c36784e527b250549da85d113f9002e04e80c10f161e3431f86450c923a1408183ed018219247428103026a027402a805900ae034c6f7878b0f1a002c00b801d0232029c8c384cb009a3a9406c8e4302fe3abc21c89cf1d4202c406e8ea30442513444d844a816303046f78449064a02c206ec4a9051a46a466040b18f161b7c2e8863f0bbe35b2026c01d1d0a0294455400b81823a1404e803501a618fc32280dd1c8603640428ea527ca3b64750804d0016012c783849b04ba53ba026c6450c7e4f946f784491db20c9474280dd1c8200d436b86430092382c014926703f62b541fd81791d522c2c16e84e12c39002e6f780c11d5e10e475c804d00ae00cc7518ecb0442002c414889d10ca119405882588c9302740608def089218fc32086450c923ac43388a5d01ba01240258e4301b23a949f28ed9064a3b2c547467181820274084885f1c8603643388ea490bf03043248eb10f1604d43bf86df02fe3abc75b85cb0b3215e42ef8d5a8ce33954c1b81bf1d5119260608648826b030409a8eb10c93036c0738e431cfa3a9209ac09d01a604d486793b5018237bc224878d0c7e1ddc32481091caa2c046c581bf1d520b8c1928c6b071a3e8c62146498182190452e80dd00d201240258a9f1c863b2c06c92bd1d4904d604e80c11bde112431f86cf0c8a1ddc324867101ba390c06c8ea527ca3b641928807026919c632480c11d0a02740698def08921b7c3c586e10f1a1b3c00e8119230e4ed42e88aaf16024f7c253885f064a4af43384b019d6653bc7838d670aea3aba557c0c1003a034c8c389cf85c622ae0d68ea890bf18fc6eb85c51d6d19260608e85020602743c5878d0c7e19141f6ceb101b6039c7218ea5010e0374aa693e502320ae41f680c11d423c0c751822100aa015c069836327ce513442f43eda836330209ace851c8218fc0fd8b1a81bb00d4322864323a1027671e80df0c92273c06e94ef1e0e22ac7728e7301be3ba42ba8def0872035472280c11d4a034c3bf86d70f161e343bb809d1dba0594746821d0206070c1f681351dd5027606f80d51c8a030475280d31bde396c0d1809d1d1a55240fa84f125f922ae6608e3d01aa) (ReplayFast.packedGroup 6 0x1c9400889090f5e1edc447936f1535003e4ba88fd001a19c40078035005600e411a84ac806b274c18e8966801f0034035800f00de0d0c01b80351ff601360de8f7c807301ac007806f06861ea401b803500722a444c089cd063a421c7fd8f7d06da0dac85890ab084a06bc834403b80560134204803b0e2226b201dc04d005623f439286710f6201bc00680710f521f4435b8409007601ac007834303e212c451e436d806e00d4161836d1e9d12c601a80390f2e1bb43439085293a3dec8578367146107c6006802b081219c40f8403b80560134204800d0ce20c6c43b803b03e3274c4c2802b0f5200344328a90807700ac18d8877009a1024037800d00e21ea43e886b70ce223f432e800f063a217c4b3863b0dda1a1c89885b9053605cc01d841f128229ec0c5897912f61b0c88c84b11202138201dc6870f2e1ec401c803b2caa422c1b39092809b01bc006807100561ea43e886b70f6219c447e865d006e00e40f8804d06360c7443b885f12d6259c3cb868708360044b29836706d23fda0f8c7b1001a23f44fa84e913a5013601587a90f6219c447e865d03e2104c02689cf139a13a61f98010809b01bc006807100561ea43e886b70f6223f439280370f2e1bb434391390e86527420d89051372225c026864c83e3003447e865d001e01ac037834309d2217c0f8896a89d301bc006807100561ea43e886b711fa197427489cf139a106cbbb44e980721a1c89c9085083608d44dc44d183464122030c0af229d0036006802b8cba294a006c00d00c223f432e8035305a00ac26882bf1f12102429f823509d2273a29fc8fd006a26e4274c41b1f1d1346030800d095b00ac01c908f081200e447e909508362792015c03500724b6a006c00d07de532c00683ef0cba00ac29f89d680571974006806106c62a02006c65d001a294a008c347281d0036338806100721ea4006908f005628f2006c8fd0e4a018414e86710f521974204800d139a273c20d9487068e223ca0791c10f621edc17f8a9311362a32006c7f511fa1c94030829d0ce2102401a803900761be40068987002208d447c8f7709a2425a008c8fd053a1c944dc88ff2d6500360078011001a018415c87f511fa1c9414e86710e06102415b87fb006a00ec43d972d095a26e44e489bd239912b637c8035007200ec11a88f9210e3b44256874d09d1261e47e829d0e4a26ec4ef929f11ff106c40a886a80c3197403094cb006a00e447f898a93071c0c47bc7a11011018632e898313161c1c47b8061156523de32e80350072261c47b89f8930f1ec41f788fd0cba503c1a3840f13ad260e209982d0e060fbc47e872512ce10244b5841b05420d1c484940f111e1ec43db91c1130e4aac4c148fd801e268243bc4132d7d01361b3804c8f0b1e849db465d801e268443b88fd0f0a197438b8993063a1bbc01a803b09de4ffc28e8747120620b4a579296932723f443b89c112e921de516887692c70fd44ab4877801e21dc338899290ef003c32e89972b8e24b446e88fd10ee258c3778717006a00ec4f7831b0e8e147427749ef8e2600d401c93ff05d921de00789a111fa1e1432e86ef0e2e00e401d8877063a19c44dc8c012c7a24b44f788dd0e16599c32d47858f261e6c3c28a3c938300d401c82a9080e536a47ec65d148223f401c8a05119652a44e08975226a24bcbe248fd801e23f2520c00f11fa28b632e86ef13ca26761fd89578836255a4cdc7b91b7119762f3865c92df1ee42f994c88cbb19743388a45140a25d44b7800f006a00e44d0841b11ee27924b7c96f001e266c37a89c1134228f46398a41243a24d44458cef295227924cdc9c1006a00e43ce899d133624d4416880507de5b04958499d90061ec44ce4a178e52483a4d6c2a92a3d26764b780611495255e15096c48cbb19c432e494f87f224c232ec99d1ba61bf4007894f135a32f44e98d970e4a21dc49283ff0f6257144fa9113099a2a944ab8a7d0cba48fc535494f9ba6003c01a803b138244d449291131496268450287b110ee1334b9689e5129e285c32e91fd1459374e3ca879d13a926764ce8a449b7317cc409499d900601843828a049337003c01a803b2e7a47c44cd87232e5a2672677c41b275132f600789ad007221dc89a89f51196274a639c0390076604a4b7c7050e0e25ba635c3c10fd92abe8b391130bf610749fe4a1382860e7249fc0af07921f9a42fc98b0f5226023c2c03900761c2c32f44e1806a00ec4b7898509de1474c0143258e2e1d0a036c7033069003e270800f0f0a01bc036806b00e20c9442f89c114a624fc4ba9135125a249441b911324da2904aef9431308628f249fc4e114a624fc007878513821e74037806d00d601c4192885f054a3c9452287170dde2014a64892d0f6e23749378a40927f003c3c289c107de0fd489189e489c3138449f800f0f0a270411a8aaf140a00d401c8a12955f52fc0074a13813e3dda49fc7a91479226e12892be801f226c42f806d00d601bc0388325001e24b44928837222649b45578a409137217c036806b00de01c4192800f124a444c936800f124a444c49f8a3d2e2a2902007c00f11361bf45258795100a0fbc891853f180124fe037806d00d601c4192885f14965e74522489b9496003c42f806d00d601bc03889751e4a226c52283ef0e2e1bbc19295c48027)))) (q (q (ReplayFast.packedGroup 6 0x166c2bd4ed38f7e1a548e1842325b13b4638e943e9d9b110c4b54ec79512548cb974ec5850e5bc2761c7fb0e521c0c3744ec1b08e45940618e66950b1eac73349f18a7a53b23c3c2650d3227c23a7d8471b7113163e687332dee486c23b93b104d60a347608e7b0f0e388426293490a3612a4077809100fe4434a248a850e161d3a73dd3b124360a3413584770f9a1cccb7b8e7b0b1e5f840a0816318e6003428d4ec182864f6c71085989d63084c107807e9d470c74b4d47f78fee60ba750c0a9015600749dc4e9d8d3e1d5274ccf5b1f3215d47c9421581120642108c211042a01fa74bc923240a47f2749c69f2a8d3a363e183c10fd21dec3f682171516611c71686369d1716a43e087a3183921f638085391da64a34350887d292a36e26a7c7c12971265e1fd8996801b00346a74e89801a3b02708c00d1c213a0e00697b89d030034a4f4e7f801a56b273ec00d296139ee006987e9cf300349b0475f801a1d7a73bc00d308139ce006982a9cdf00349c44e6b801a5eda226c00d0899399e00694129cbb00348b44e5b801a465a72cc00d2ed1395e00695309ca30034b884e4d801a5b8a725c00d2ce9391e00696c89c8b00349294545801a1512721c00d2525390600692889c7b0034af94e39801a57aa71ac00d2c3138ce006955e9c63003492c4e2d801a45d2714c00d29a52ade0068ab69c4f00347ef4e23801a4fba710c00d25a1387e00692f49c3b00349694e0b801a4b0a222c00d0889375e0068ee0954300345504dd3801a4a9a5a5c00d169523be00688ee9b7300349404cbd801a443a639c00d2441025e0068096944300345104c01801a463a014c00d005101fe006807e979b00348bd4b5190021ffc0ca4b4396860fec5b44095801a025258fc5650abe120239cd1e3252d1cc639c873104dd2ace97992c6953700342539274952b4b9c0f281d320492a4e0a6812a848701e403e812125ba0094121845493cb02bc4f249c18212270205dc4930175003e14f800e95230d4c54a46798c2a19e211bc797046d1c9e3fb8726951b1be494a4a818f0e046253ec80126a9255614f895494f7057c90b4a6b8bb23c4252dc80f260102f619880bc94a71e7458f47678e4a1d9a4dac723136914ce25c8532939f1e5c4e748a381de228a525c4851d8d0976183825c84e709ccada4a458e2e2f3205ac0d5016929061ae9718947b02bca524389815e0e221c7c0af071d0e2e057838a8f5b02bc3d64a31807e40d23a8c1f50ea128b6057941e940b0cbc130830e93f302bca6749f7815e48da4fac7f92d6d27be38496d693cb0d44a8a49df815e501225dc7050975275e3f996fa93ab1e7c79749d38f724d0a1a7c701069d273e3d89654939b00ccab049c9801a12ac14b8b4a9383059408f936d032126f621f95968ca702bc32949bb83ce05240808579115e541a05dc61d017526e64dc907720fe07ac7df49b9937243ac0e98fdc9373075c0ea8fd0935b44fca1146c1905a222c1a3946f0d820f5a4d0c00d031e1b6c261971e932f05d499f49939466175c52b498b8f420194025804700d21dcc3bc97ae930f3e5c26c90f0930b012c023855f0f8216524c0c15902ae1f624bdc04b008e157cafd497983a6073c7d64975a696535c25e9623267249f424d849d233a13bc318871322c525ae29792f90a32585ca204967a34e5cb24a0ce6913e614c438284b90e5a190c3208def2b2a112428a972d1f065484196954c922b003473489f3052e14c439684b915121444af480ed093e463c3bb878b0efe4cac2d78a990b2523fe0b4951b11fe1f042db48ff82d250da1c6c0af071923f65778aeb0b3a2bda47cc69921a1032e28380cf019615542a780910e5e57b22f5c4f126022b942f58b1091d70034ac148c39f023e743e98f9880e301c46f385dd1a3d01c62f38070915f210c45380b7000a118a11fc121004a01d403e8243047e5b42415c02d01aa20aa451c50b0195226eb0e80a705c2022a35ac07700ea1ad227fc665115e13fa43ec00d04324a0243dc39d272a0e8243bc0c70e763a0a437c7b10f6e3772432c7951ae5217e3ca879d188120c6304860f15f904660b481188fdf1bb43da859d29351ea638c88dd1162147c9a0474d811e1fba361c0e710711ade1d9957d026119c6379829d063a0b1232ecd8d046a1e7c37c8347053e0fc432e93af11d62394165c8ed22ce21cc1ee81a30595197632e8d8d0df20ae46d083d116a20dc61f8829f068e08d43cf86f9125a24ac492887110fa459c165837103460f7232ec67b07e20a7c1a38d8d046a1e7c1b182b9024e1fec32e89151c961c0c394875706360cfc94f824f10de21ac847887d22ce432c1b883dd03463dda32ec67b0f42231229fd001035e3e22270c021004a0662258c0ef284d12b604496a528290db60a7812c85d31c4417482ef044e092a0cbc00d00fe065c14b87e683e31c0434f960a817705542b981e70b42230c483400385fa517c00180ba80e3177c67f406f8d2e1d52035c03309aa1234451400da866003201dc31d2ca100e63438dfe801b003452d4037815e522a01ac7030eb500ae39685392941003e1fb82351062521a006c02b001e1e1401d867113aa104c388951f055227dc1f988fd0056003c3c2803b08261c44a8f82a913ee106c3d48a93001a365c37686dd05365afc18d867113aa) (q (ReplayFast.packedGroup 6 0x1f0c462867b05964cb46c342cb853e0d1c37c82ca96bb01b489e840919352d6e04f8f7309a63dc2485c29d0a4a242a4f7d6651ce50b062f482c1162a36dc3008dd08d7b1af47aa81a71ec51af60d581bd1fd10256c2c83c10f824b6433d89ef227a10443c287a1012a171c5b88c3b0d7a206e1a3881a812b178c04a49ef812a44f4204985913dd2c4690e8d7a93df178c64a479f8bc630ea04ad13d082201b43c287a1297e1e7c4f78b11297e616404a479fb0b22c44a5f913d08121e7c63c8adb083a530c6744095a27a102404a8c7896af03ac076843296a7011c024839c9683536410281ff01d601fa592c5d91aed2c4689e8411297e309a1e6d13d08221e141279491079a4b62584c049051a01fa583c7bf25b10b0e1618fa095ff4384a48908e95fb5baca0d92dd0f7e616a56cc80b0cb9296e30a8a5a957f156c5b64a8d81da10c2508c1f508611f9629d853500fd1bae36986cd008a012c28d42c38f82164437587e508ee4c62160c2c12e822c22160c60715fd0af67c382c1057a0b0c7bc42c185823dd204ac3470129282e03b807d068525c6824905b0e7e418a32ecc4516f6197465045e98bd217ec2fa85ef1b5d17a64b88b110bd22c1a4b8c5f30bda2bf2447c1e9203d1bae3e097350fc902563cf80950f42231499686ea90370a7c1f882ca8dd71e8440386eb0cf61f0c14f83f110360b2e11a9189275e0b2c546481b99f2176468247bd87fa423a04ac88f0f0a25c43d0939d118a12aca198b63083610745928abf0f7a031c04a91650b6d1ef63c2806d16be2d6c5a9854d0a4217dc87f479f8f0a01b43de89351116206ca438b5f12e224e441b87a10f860f04462867b265a2dcc376879f0c9a3b4c3d088c5273a12ac1e0878500da521c1a3836307de60245928a5d22e240141b590c4911f1e14447481b8f0a206c447d4b31681206e3de8939106e1e8446294b30cf64ebc9968c808f7b2d5c40d888f10161ef450587c5190d282e3c283630e6628443df87a1068e0fc4a43916718fa1f1468947bd911e206c50583470f79282e405924b190d1ef64478b5700da1e841f8948722ce282c68c8d150f7a1bcc987932d1a19282e447881b00da282c9258d1c94172d5c447881b24962d7433e8df2911f206c5ab806d0f0a223c1a383f1290e459c5058d090de62b6490e8d0695b30d8c3d087bf0e664c3c5088d049417521c8b383f1068e0d8c03687850f42282c56c8cfd0bda3b446c787bf0e6628446878c7d8df24c3a508c7bf14212b66a43916707e20d1c379987523e648742f687af19f64c3c1e08edf19f1282e0368ce33096487466c8f0719c1223e40d806d111e282ca598c83309631ec90e8f071931282e447806d2966320c63e85ed30e9223e3d0915318fd206e5ab881b199e282c56c93e119da1f044478e1d18fd223e40d8ccf16ae2b649f08ced0f8201b468486f30f42223a56cc06d1a121bcc3d0880b1a1631fc3de888f868e0fc4a439167261e4cb4682481b80da15345ab83630f42206c1a383f1290e459c4478cd30de62b6466b87bd261e4cb46684ad980da334c3c287a1309661d47fb8ccb0bda2b6466689efa3920f044628ff52b1227ba447cb5700da153440d87a1111e4fd42fb98751da217646788d8f19fa4e1c462933b0cf637cc687488f80da223c9c08d1c911f521c8b383f1068e1e84379888f0f824c3ca618b5da65a344a447c5210e321bcca43888f11ba23d48b383f1068e1e843e188c5261e19ec3a2831d16ba46145de87c512462efa5aec67b19ea344c491868f1a31284634797da903701b45ae881b1016320c6438521298631ec3de83c1263a1f1423f8c9908c2438a40dc06d27c21c8c2fb9875103628446418cf10f5e38725aec80b18ed2d5e3c28b5b0f0a01b45af8b5716a64e045b185f730e92d5e5ab924b16c52d5ec259875243a2d5c2f68b5d1e0e2d6284ac5f7266d17e62fc85f51a793f6e5708ae9162a17c45834ae19fb617ec2fb85f315c119e694d8678a127058c43d4a5b94b617b42fd8ae2a11755a4ab581989e3f01f403c85b68cf33c7c33c8dd0a10b2e9c20f8ac89283106c20e8ac4922b24544a097bca1071ee43068816a0671cb42c64fff926a222c4cb4ff78bf661d252ec39d14ba0a343584ff5a392050c12c839c9fbf5984afb4fc1841e084c7414fa3aa263dea7c9c2171f071044a634f7ba86a46947a8424986aa09227b7c21b04323dbc74185b10c5a1d7a7b7c21b043238a4741854929a93d7e150841b07b53d461a883bb07193cde33e93ae8adf1ed48ef88db273619942b787d49e5f06c47b6436186c2060c1f348978f2e225c46d864d0fae08bc1d483889da73b4c21643198e6a0abc136926716725a2404783189e530a4c14c838c9e4f596c3738c7304ce589a792c34716251d3e3a78a8a9dcb09b47724c058e3a1c5c6024f2181ea0b4c78ec08b2b653c4601680df24b51b061fa86c09e0f157c73d49a1855e499c1f689a09e0718fc3d187909c3b0d643d08e1d22612a462028a909df3234446a91d513e93bbe1a883889dd705a4a0b4ee9839e04c2773c4fb01713b9639993f708e6031c18c82b1055a399c014813d27813b8620d93cc9dbf1efc3478edd8f461f9a76dc49b0a1657c2444c17911113b4e3d092d90fd22724217498393061c0c769457b8f7e285c34a845b0fca) (ReplayFast.packedGroup 6 0x7c1158932a087456c9a683e89f6f3edc17c9042a2d703bc98f50799eda136483c5169879210d28afc2e5166543de57685df15f12cce59990f72f21438e3bd83a2a1a343448718ff2a1a306cc868515381b6039c7e250ed9fc2069c4b850319f8a42f40f590b29dbb037c07090b88a7f14fc83949e7a1da3e820e3d2a9038e40c47f5443f87763d444f3843f2a2e506476e514f8bce2b6a89ec4a709dd443e7d090f183663f82876cfed035e3f82871c1b9200143460df907293871ddc4e187e6a18f10bcc1b8432a15f06fc7c881a720711cfe39f90f0a0b7416c3b181a11fd5428e38982d50dd142360a4815320553a969c28ea4a0b706cc3b1c763207d40de0d181a51f1140c60d78f64a03740dc814873f2061406639f90eca01f2c241ce4ff7aa22382cb4f4ff581e6065a7f2cfe5207e40940ed90769fdb3df47ce873f1f2d3f967f29055039e407a7f2c1c926653f867fd90170e7e403a7efce0b082d3f5616e969e9f5b129c2ab4fab883241527d2c69d00fd3e868c690689f2306cc0dc81a11fc90dde183839c84530ddc1144b17832631cc58b4f6189de128c7b04f87ac620e1a7b0c4ef004212fc9ad4f5d83723d827a7c1ad03823d72667cccf036e06cc7a743878d9e1b7c2724249871609241c34f7986a20e2a7b9d4e304520e7a58ec4a32f2e0652547c2a71cf9285601f8b1c8e6301dc03985ba85bf089439842cf85be0b3a0dac1b5142a2a3cb938fe29ec306dc0d08f609ee309046f64f679d5206b47424ccf999e3fb27a6c01f04950bbe36786e105dd3d2e80880a69de73d3477981bf03823d2a7a6c1b90a7d3bce7b481bd1fdd0b9624e847e85a30b441724ed386a20e32667c1bd1ecd212666788489ce70a7ca824e51844e093270ec6ed0f2e51f4a5a4e038e2e380a700c2e72b7137b636996f49abf1bbc37998009807300c5b94d1d8dde52ec6784d19b0ba5aac7004cf18f3a4a5a58ec04319e12c666398510806300bc018802d1e992c5e047851695ab2c7458c8681162d07160e28ad4963b1a1c58e4d1580920a2403f4a959f8a41240ec9028839b2a547e89077039a40ba689c15302aa431a1d8c2850761342e6858d7e96c7012403f41c5838a2d8c0e981cf1f49343e639916a927f1f0c49f4d0d808a03a403f4d0b8d0237b2684c6ef0f2a3bca683c6d10dc613aa682c14d1fc133f639a96f68cab137c32a4cf98096126403f4cf1807a3eaa676c04326fd0ec624b83b098cb03d42ab4007800e3192669c705306123ce479833300a133463c4877d0741333e42695248d8b16641de8e7e8bdf17bc362484789f256ac4238a4a820f041ca284ccda14609d48554ccb850a5bfa643c149211a5492486c3591ca106d650a81b51219320e209963a9903442cb269339004e59da4eac34707e22554bc689d4951f06940d48f4a942b28545474b63a03640ec0e68fb2838f06740cd8f56838b2b540e381c503963eb24ddc4fd13752b565b181c715a92d8e7d8901903ce40f25aec48709ee26ea4c3c98709ae134c7c84b5b9f8a13e485b4b33af2213ec27b8fd4964f09f4140908689a313447be4b07920a5aba580c1f91c3e0c3a57ec5b116f50dd61ba91948ec7069c7f946778cee4f5a1ebc3f9053e1bf43b183d690b71a0442d4a7d9d1229f233bc46d04d601fc33b8299073d2b6605786410f9a5082475c16b01f223aa55fc6810add253e14f894e94bb00ec6bf49e7815e5d0a4bbc6fd2d9d0036022800c86d30534080836902390b4e16988ed844e091a446c4931e35206e26f80f509420594ad2961d2a2201fc010824129cd1e7e07a84a12b0d058608781608f0b05b42db46478fe64da20e3c1c716010f3603c97b485972ccc18e8ba8807700ec97b86cd306902563f2863480770b2c1e08095227a104420487850f4200ec60a89c5188a30dc59987170f722d7c3798acb079a106c5d4939d0f86231498e867b16f630ec2db85f3249e05b449c8a8b11ba0c6c19243cda27a104438b8409182a1e145998095186e2d7c56587a1100e1c3c613879f227a10443c2932d0f42201c3878c270bba30e43fd806d0d9e206c10b92fb290a47b201dd13d08221e145b1864715b200ec1e64873a6be44b4a68481ba7be2bf21e6c0950f0a2db43dc913d08122d1432383c107de01b43d0939d118a12ac1e685b702c6004452e8b26879b191c3e183cd0f42231404a878516da1ee489e8409168a0d1c4bb83c107de206c2ac8abf16de449c5ae8b6507b22b0240dc7850f424bc45aa86470f860f34462809516da1ee489e8409168a0d1c4bb87f507822c4c44685dd16de2d74560841d26bd00ee3c2913d08222d8c3238ad905960f0404a840907de1e8411a881b13ce324458388e511da21cc889803b273a1f0c462984b176612ac1e68c9525e216cc63c97251c3e10cc9ec862d16b52c1e9d78f370cf62c1c64c481b96c60b2c1e087c30dda1e8496c867b10352d8e89e840916c631fe9968c9696c71e145b1932d16e52d8e165913d082210243c28b6318fb4cb432e4b63812a2d8c9968d5e96c752fc38b8b5f0f4223149ce84ab0f860d1c1e08785265a0f3451f8cdf15e22d8c2f185dd18fa2d746bc4c7d9ad62f445bdc5b31c3e479a5b1c41b2cf92d7e3dc860d22dd2d7610b8e7d08663f7c31a42cba27a10441f7806d0f0a1e845ae8c3f16ea))) (q (ReplayFast.packedGroup 6 0x1f045ab852b023216b40518239081e264c7bd42398076028c57487c116ae14ac08c83ef082e08e48de85e5047358b438391c3007616bc6c08ce7193e295c6c5917f05da3a0c37b823922f22f74699841b0542425211cc6ab0e0e4934006927e81472d5c3e08ae9014602bc1e487e70e0a14ac01d8238814700ec2d783ef082e10fc05197d5147f4a7406e40a38e0a470c4f9869f014628ec50c8a3f14861c8c2fb86f50f362f5221fc705238627cc01d8d811886327c6998a571b260d1c2fb80a30f6e393c21f8bdc9e5b44b47704e9b868e0f62179c2f317f910fe20d8ee1225a602211cc43f0b5e22ac11c443f8a8e10fa4c9c52b0f461c044c9953322c1342e3ef8d0a9c2b4ba4545443f8eb61f0408c843f2d391d5e00f97a885db1c1c2d6875d0eae1cb492a95650ac1028e383869f1d06151c051966d28aa1b74a9c82ec9a171f04ae6858322912d5e5ab80fb0bca35f25abc03b01f63662574c03b1d91264e0f887a30cae08a49a2423993263a0a07dc23901f61cf42118427155a2ba431f86410e7a3aecbc98f2d1a16188479c4ae98e7a2ab425385bf108b058c6604197aa9a07ea07dc0fb0472109c20893df032e158230cc6ef12ad065ec1b905a81f73a6c11c84270846065c7ea80fb16ae186497f92c90b9e037230cc56102d2544ca0e81fe81f708e421380fb0c320c144dc8aee8c3308e421390f48b1307248754305860a41ec30d90fe860b1864313907e859f60dc4224197ac46037207dc73d0472129c4639445084e0c140cb82cf007610242df80790ff612e4bd680fb03290b3e11c873d094e3a6c46340fb81f6080c28680c7059e0d0a0cbc23902c6129c07d85bf02c6345402385890846065c4a4c77b073d0c1639e8239094e231c2139445097203ec85490810ff64cb4a5f8ae928f21c3c44993b10b7e4f7c1e6873b060a385410081c5129142a611c873d094e51140b19081297e16fa840c239094e1cf4463913701b93f0e0f08fba85f70dac84342f7a1520bdc17d8fc29f5f07a40f58fae990f42ac8148c871ff5407e8028f8f03464152268c4d11ff507660ec901f03b6077c7d7501f9f72079480f41d99fa240bc0ec9054a03310e424284669cb317442648e58a02f12e4964494995aa25248404f9daa9a433c10249499f3a06bc80b42f39bfa32e462f89491be908e69408239203212ac179501984724a0488796249fdb3a7c0f18f1284734a0411c9567250e4a247f692811f4240640b490f0a0333e84ab3901921e14a3e38596b89fdb4a24940956704724a1c7f681b71f414a2694084a70b7e05b4887c16f086543263ca933c9dd3043c9e84ae9a65a5b2a572c03b09cd296e73383a08bd717ac5728a5b15d11ce638b873893871dfc4e145f98bf617e24f8c72d13e13b9e06d8ee69d47052c774482b8de63a8a01ec03d105520c63018830813b0ef404e50a38292515a84ec16524813b0e3208ec284a71cb41294d4f8b52353a540c78115010b7e14382de91730a6445c4f0fa5e25eaa0f7c7cb03dd27e639798688ed310743b4471f8f6627e227fc71f09fd01ae070806a8c931e743244e578ffe395a726c0af1c9939ae3e58e6a9d7b42cc82481e321793a5674a8ebc9d3744a406e4e959d36072c0eb8e949d373c3c0e48e9aa0334f7c2078fd29d03406487445ef95ca296c2f74e158116428a11cc2391c2a08e4212823902de3a04b1285bf094e443a740c2391d0201142d687e3179a03a407789e69d0308e421290f49557080cb46810f005108e68648e070ff608e401d9567086605b42df8413094e128c9a6918727b25a7425f870f0dd108e655582392366175484e841127bd2aae740909d047246cc27784a315560372368c6d10dc613b2555c7fb02d216fc3e081192c622aaa84ed09d219308e486451618f461a9c3f350c9a366037284ece810e7a4cb401d96cb24053a0639e843301f23eb4253816d0b7e52fc2894993932628ea11cc23903ea10ca73bd015213a432211cce772c4608e4ac88432847339dc894873d2c46153494e86d30abe0614a9a82391d02201c422877303e605b4a8485989d03144c2b04239a53a1b9c36991832e8a157c2d685af12f61f04c1a8e5b1d02105c176823922c201fa73bd2812ace39dc8678ff99126037273bd2812ace3fe4422816d0b7e01a403e8e769ff31cf494080dd265a5b2ca9a8ff924052116a9a85608647036405c884506454a0601d84e7151549f62ec85e319b549d636f86d70a2d49ae3bd91e49f3f20041f08e110f213d067a081bd1f3d498e5e985d917a143d60a182028e7f43d439f90b4a4b34f4c11595bca4a750542b05237a0fe06dc7cd5223add24b242e7522189561f742dd509d86d64272851d0a3230d485e87f943b21791e263c4878d0231483e80281a720a9453e8a78af8a40b34cc2ef8d26a4073f840de8feca3c740540de8f9a8d17125434551d1a3e647dc19251cd8c86190436f86d730a946a6ab9970d2a991b3636686d5062146767339716a15f17942ec8bf29fc73f8c0d081b71ec53f8e81e81ab1ed53e467f790af1f2206b47f14fefa15e3e447f75197a32e40f40d38ff0a32f06840d98fe8a31f0e1c08c86d10dc613928c4d15b269a48b22bec7b91026488c2be4e91837206847485185ac0a3bca55bcab71d7145ee3dc8010a2ef1bb43798b72a2eb) (q (ReplayFast.packedGroup 6 0x45ec991d2d9197145ee96c8dfd22f6317a961c40f13c94996aae970b04d611cc72e51ab8f7e1e8ca4745d38dde255cbbd85d296032d4c912826d026e2c02882cbc90b8219e48829157225b1ce465c51058bbe37f2863c351074d424e3d892c28337066c2da45bd972205a42de500da0ee434c0d081b3036e41548028f8f2ab6431a797c1bb1e5d3cb67298ea8865b1cbc196966a9d6f1ee43db8db09ccb106c79689089b9702ac554d3df0ac11d8680690688e732aa46e587610f721ce4652841b17c5372e5548bfd0dde177c6e594c897fb1c5c9e34bfb84c651625e4cbfb17fa2f245f147dd8fba4f8271bcee1225a49925e4cbff17925e944d1419ba702066a6e6ceb71cca06bc71b47dda25a3d7a1afcf1f06bd0dde07982d90a510d7e8b685b71cfe60fa0cdd3232d1a4d0c0cd87dd09561f8c14b835f06661a548498db886bf066c3f193430fba0d7c991816303fe01cc21782972d1a0ddcbb78343080e3b04b23912709c10dde99181ff06ee080a1afc19b056712ac2db422d85660d7c116419ba646066c1e087c31b9a44140cd932323560804061934303fe04f41e087c31b9a048421780a50ac146ae0cd932307821f0c6e691ab268a57226e6d68d00f237328d5c7c30782066c99191ab09c2264c9a2d16d1e3e07e473f8518a357066c1e096e5098645b478f93450b6d066e1e0935f26864c8c100952f240207fc0b187c3007610bc3f39337127e46ac20b85cd05ba19e40cd535f80764d7c06e4377811e0dda9afc7c326465a343ff8e2702324d6e863856086ef03b40fc837701994d0e1e093428dc71b643718510a6ab058c2db5343a64610ca4c9d68d132537360b1976f26852aa66d98dfb155237329a2ce7f2dfa1464b85961324914d0e0b18ec110f611ccb854cb7894612f48084c5d9b6637ec6c78cb717f631743dd801091e723cc584834ca6830994aae51cf8da61b6c3aa4dcd996e37348e78bfaa67f27949545323a646144a99dc09f1ee94cde3bc87810fcd372e3cd8dcaa66737440bc8cba9d033a048595323807616d298ec7ff0da61b6c25e96a6a6332d4c52d531781aa0c5a987c27705024282113c22714592b4e19d97ba959b2c3c56983f515994c1624f954316114c06698859d1a4943f687e8cd8a5eb01ec0398554a5cf30dc2ce8c40a5b71a8c350807e8b13162483f52d38d2a3ab2964c5112c221462871c5310e5a55dca7350538f8645fa7e7c7c321c61fa20e9c4a5161107260e981c91f9d074e82981d31f6943f62ce8ce49a9743ac0e7903486ab41bc1aa92c9259657746a58d831aba39f430480231a525ba489387792c8e4eec09090fca59341bc1aa803b299645f49644355a0de0d5406e85cf097a4af2554caa91bf50d561aa80dca59735746c185ff1ad50d5683792cb1cfa4b4c1aa92d5283a4af425e96470b954b667648d0b19294b561da838aa5a753ec86852d1820253f2965d06f1a96437c0dc907e9a97360c577860d1ab92c565708db7162a182c6a552c99afe360c6be85c7259235e24fbc68713ed4b263cb86870e2e5e74a00893907522374a36842aa0730d44a89838a969340e420183fb169140e65c983f7197118661fd86189ed33da40d59038a58f19ec87f423b876a08ec77752c38f6a36da95ed1bd1b014ac61fa8618a55732545b8829f0b8e32546c08c3b25521e741a385d2a553360464a83f5187523b6c028d728a6f538c476962685db14dc17652658836499293cc77324f14a9ea188f26a53f0fcc64752958bca2f72949c5e51b314a2607a9414a50301dcc1452498f8621ea912c26d073945fe05794208bc317846d043b182b60ec28b0cbdb0b3a2f3a8a4cb7907ee327a89ec5e3223317946735111867645a2887c3f50021111e250849b088d2ede1df83bd00fd2cbe2018b2e87bf0f7c56b841f176d0f7e20e83dea1ff1ec4a3887d69e675f4c5db4ebb9e66189475d50fda90a3bca792c7f91e4943d66b490f18b3a367a7f4c7ff09862a3c7f44d0b8b8e342a838c88b105a0f5a30dc61b20e1151e2a3854100fd430e1538028a0f743f483e862320f542463ff9248a0df424483748cd919a5f72837d07f0c4a440a30dc6170c3641ba838d0710c4a436a854c4611bbd425631d86ed2231424630b861b20f942066c185c7192a342c6c05003a006430c1b59090a0473ef40f290229fe3303420d8cc29fd31c1c9124fd58da61b6c3ad4e118dc21e34708922c9ed75534054961d011a145a7aac7b1222138562f285d91bc5066e0cd8ff11ed6068c81e419b83363fa40ce8f54833706bc0cd8f6285d71b5c36782eb0ea937e62fd841d290e44b49e24d0b92ae2f4a065c0ef0195146e396851a97ab12ac253875c9723128c89e4ae9877a10ca51fcdf9172232dc4bb8bfa918f1e6462140a38076028c36f8a3e814716b42d780a315d2231c07d8d7c96af01140258518948f09ac01448c78b5a16bc05188c70f82291c6dc80472b99231e01d80a301ba16b42139129118e0c12523d4c3148e028c2d785ad15d3108c19ecb531b710cde19b833d00fd291e01d80a30b5e16b407d8d9b1b32326c5238e1f1c162f644bb8b74950b43ac83b862121d1264e54283a08def1e7461d453da26a30e221fc7f50f6e4c8c93642ed8a7a01fa11cc7052e7d028ea618b57014616bc11c875d0516385211ccd0b0147) (ReplayFast.packedGroup 6 0x105c8b8918703692ed62178fdf08652ebe391860929912dfe20083fb18252d2620083fb18312c1e3df821707824e845458b531dbe299c20b8339066a2a843f487ed0ef61a6c1cf98471a29299e1e0947325863e8a39cc3470e712996b9691a704a51ef618e8d08833750cc0cd47a98f061fa2133ce271a7d066e133819b0f7a299438291d30f51299613387bd305a066c3de8add0ba90fb6744817f07da48ea48cc935242617240b9920087db471c1f647bd83361ea420492ef07ca35e4b518b71187608d412687bc84cf066c3d495db1afa24643d4819b04ce00ec20492ef1afe35e48918c3b16e21a1c9318a6387fa37fa51fc687275d0fb626484c707d924660cd85b90f5124262328e308b73062c2dc43ed87da00a23d4c19b2d160372352d0dd205a15cc86f4267a952066e64a819b04ce00ec6bf8d83212635746b592cb02f2156c3528d7d0e0660b461d83f3068e1e64732873917a617742e4924d19ba12cc2988d288d4b05e401d8d831afe2464bce8bd3126a1774352888b19ba2dc4a3c83f7053e4d6461d44ff8e6a089e37887a88337099c0cd803b1afe360c8498a3b1aba28fc381822717a65f7c33d82ed1a521824bd6924d0a3a33743f584af1af6118427f4227807635fcc168c3b0f320d1c1f987f908363994484860923aa5eb46948cdd0e5a089c5b88f6b013e38bc7c5856d0ee1089e396983d276a104c569940b044e424251fc267007635fc6ae90931b061fe46be891917a61a945b883f7053e28fca3c8a6318765e741a38799126e24d444583dd02e6451cb7497070ab24e6c6bd4a3f84ce00ec6bf8d831aba35f4849891917a61a945b8829f07ee066c66e809f147e30ec1a38a632f3a24e449a8871111644ac1ee822f046a05cc6bc96e92e0e47bc6948d7b0cf63a5a531cd5d1476182473e91831a52008c7728f26947f360c20883b506a24b544f295131d421f341ce8f591f0a35ec12885750ae64c52352d2e12eaa34a43528d7a923300ec6c18d7f0836228449c88f509d230ec20883b506a24b544f295130f9a0e74b948d7a919f06842e447eb86664934885826d1db60c3a3cdc3470f321ce23a7c7cd1ee51ce63fc88ce8d8705e4b1f46a58d023a5a323c7c307821fa43f68b530ef61aa47e0874e8ba70cec93b426784ce3252267c7b925821bd4496892b299223d446d84ce84cf099c6c044699e2a5d8222fc7cd04da5de2133cd8308be0fec13385d31afe424c3ca846906a2191c51d8d7b1aba171c38e94c90c1234a4176c333018e5e04502916505d9191e3ca971504da59a4bf58919105a19e2234c5d31afe1e54849845f07f6099c3528c3b1af635742e3863d0e3a177c32394c91ad6156489384688d4b1e543e6971504da33f4bf58ee50cf224948898d5d23fa34a233cd2c1100a1bf45b945d388be099c27ac19b07823cd45a98fc10fd9133e33f84f5099d117e1fd8d0a86271a0468442f38faa09d40ad834708be0c4a133cd831afa0bcc1338d7f2126174c6528cb919321bbc340857707de2d2495494a706a249dc65a831b112e2c1a2bbc6ef0f2a1c5c94b94c9125a24ac47a88db0aed174e2e98d808c33106cbca8f5e8ba70bcc1338d7f21261e5437783fb100a24b449588f511ba236c2e98a6314ca36c434096ed2dde5abc2d298030faa09dc0ad84890d85174e1fd87950dde201449588db125a23d438b94c91af615de34085a509eb15c43ea42f39afa32546c082671afe0fec3ca92971256236c49686ef12ae1c5cae2857705e6299c5f18c4928623b94baa867b1a72105c5bf8d1d1e1213d4bfc45778f2a424c1a896691a150bce3e682f30e665bdc7728d0a85e71bbc38b84692b89099e1e087c3147e1f0c133819b26f5099e17986191afa36046c182670cf61bdc38b8eb70dde4a5ca64892d11ea2374192980306361474bc084691b6234e427b85a488d3182469442678e2e3adc3778b53033646ec3f58793134e53341e194c904c2099c09e85d300fe15dc06392a708d2343a2e9c213066210c420b92e10aef39f433c42f38f8618640cd82f329065de41a895c31d5a0894a89838c85e718640cd8c5d05e61bbc2bb8db719762ffc6308df705421e7431e87bb0ba6191c0b993330ab217322bbcc5d1d6e2ff42bb91bb0fd61e4c3d189a7252e094449688f5192a1bbc6bd8957240e2fda2bbcb530f8619ec39c86a50d4e21ec09b807f0aee329460d8c9919e2347474b892d0a3a322c47a97e92cc915de75b86ef12ae2f8c5fc8baf134618f43ce8647125a53242bb986a8e733adc3778739252e4cf4a64892d125623d446e83250f3632d45da8d8519311e6e75b895717c62fdc5fc8baf0b4a15dc79247398f3a1e6c62d461987822d4c6fd8619244a50c488581370d361a7460082131c89186639c8db31b6a36dc652861917c51ce61e087bf0e7228fe1f7933e8e73066c1e091ab22f628fc8bd8dfb03360f048d58b5329061faca3a8417134e0f0c1aa82650b9a084c39c807f179311b4b8547398cf21ce48968cba8e7319e45e4933302f21ce46e74bc98cf22f2488291571ba137ee1e08dfb28621a6c5804dfb9aba4d0c0cd83c123564aac51fc67b25b228fc6fd52d997a62d24991917725b237f45c987b908360c748e852d996924b62955c1730336520c955534387821efc96192a922f71efc1e092c317a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x177c29182231aed148e2ef822317a2106c1fd833d842e403211ec2170c8e0f0454585b30b620cf2111c4f3044636841118523191e32ac3048217036a0a8c64c823d2489148e6b38217036a0a8c11e8d330c121f74872852308c20fbc1f994c718d11f7620d8c0721f5148e304907521ca301c0d0823a844713cc1118217036a5f241518c99047a148c2f38c7a8df70efc72145239942179c63b86092489088e11184f38e5e085cb8283332fda5a3410b8ae9076a0efc20b8e432cd9088e11182172f92179c66c445d8f625cf2111c223036a2f7c10b97c9178a0a8c11e85e70c1249145df423b88361f72111c2172f92088c11d82f38bce33a2151c217054601cc09b973885471ca43e696f70f0e0a8a111c2172f92088c2f38cd685474cd4721863684af01fc6dc88f8836b2c1c0da423b87f61ee44ab897709d2182437d86f522ae05cca6b8cdf16aa5aec613422385420fec3dc87250836255cb9e88150df624d4492888b125205cc11140bda866066c05e823b05e6370c6e48cad14ea29e469e8dbf1c060fec12b81b51b8d095e31e87f30dde1e5434087b3252e3424496892b11ea237446d96ef0cca1d04b7687d504ea117429184f302b620d4474886705420a8c12b42f384760bcc6b346c39c8e007c9a58781042e591c12f85450c621cc465b85ba85e708ec05e819b036a32446b183fb1c0635846928d650dde1e543409297124a444c936892d11ba23d43db866509ee600a11dc23b1b42066c05e823b1b3632840da8d9507f60bcc3dd86c312591eee1fd92970f2a367a361c8f52fca367a179c6ef1c061fcc6a88a29144a355c3dd87950d023424402892d125623d446e88db0ade5bbc332874105e65bb211dc0bd04762c7c6a98723197e066c3618de30aa7154c2fe46c39aa6383c23086090d852c7e0cd80bd047606d46998d931d2e1a046ce49f587e60fbc10b94c71869111e3e193c302324c0a11dc0bd088e08ec1728e0313ea326458f8c8893eb1bbc3dc83fb0bbe27d43048865299127d63dc8d450aee350211dc447017a27d464d8c9904762c7e74b8681193908ee64c87b9191a15dc1f7840316fe2d0c4f1823b1cf927d64fa8d2f0c12460c24092451b1d27d61fd8e030dde27d430495c5230612049228d9093eb0fec3dc8d2d0aee34c2361c217047a43ea223c0bd036a066a172c5df1ae108f61728481221211fc58f84470c6d088ea6b8cc8836b1f0c10b83c127422a2cb468e8d0b6616c45bd823d1fbd02f60cd80bd0d8606d46e485df1b5d06d66b381b50bbe36a20dac1b50bbe328a0dacb070dde0fec4ab89f50e2e1f34a18826d0cf6177c6d587b10f2a3424402831b1256085cbbc97550d9a236c0da8223190127d62ef8be08d8735a46b38d6319220fec37789572e0e2f3a05ec0bd033517f62fe86c292374a0c62b855917e5243e62b84e917e5239e49a882d13451e6e2ad81790bfa1e6c36144ff94a6305205ecb07017a13fc4738d59198e2aec70c87cd2ef209ac1368c110542243c73e8dea921f1c643fc8179096617f436188d111aa4d3c8ea8e0d13ea529c5d248e7993e1ee410b890f123618248fe8939126a470490986c30c1236643e6977904da09ac128835125220ed41b182171cfa2fcc20d82a11eaa239c18d8b13afde10aa48dcd530f9a5de41da871704a209b45e5841b23e224e48e091dd11ce0c6c8ac8b68921f1ee410b8d971aaa1c5c30491fd0f9a570cbbc83b5127224d4128826d2382222c6068ff10542246c8ee80ad0636449410044ff817a368405e84ff193d1b1e6388c0d0ab30fcc73244ff817a2c1c699860923fa24d490986c31b3a35d46cc8c43118e47f449a888b127218243e687b90fea085c1f9834709d21b1c487855926962f7427f8ce68d8f1b1c75a81a107b92c0646d87990dda1a1cbc18b12817b2c1c05e8bb90bbe35dc10b968d0ffe1f34ae1977915b2544c135826d0aca3974580820097732ee464d8bc717ef177c6494bc7978e182410b968d0e2e1bbc3e69779076a279413583ef1c8e5714ba44bc7842e5a343e6977904d6391c2f38c7697732ee49b58d971a5e0fec3dc87230c122fdca6486fd294e2dd25dcc3fb0dde1c5c4ab85df17f218245dc845f178d2fe6ae2845f17b52ee610b968d0f9a5de4135826d1c8e179c5dc449f9712529c6ea40bd960e02f46508b07017a34d46cd8c4507f6217c94b892522ce24ac46d892d11ba1bbc10b8347093e1c6410b8d9f0f6a2fe4baa926f04461b546404bf997be5d640b981ff0402544c580d50f038d127e1fd92971256236c49688dd0dde1c646cf8d8d0f6a1a1c90540bd817a127c2008c14893f1ee442f8c890e461824a6486ef193502f63dc821707f6177c05e8be3178e5934baa802509c2105c0928fee817b085cb4683fb0f72127c05e8d971a5e1c8c30495c50dfa2dd461f975509d22f6205ec7cd042e5a341fd87b910be1bbc38b929712ae5324496860911ba2f14b26943122165d54a3b8021098e19ec34889751442600c0548b010a3a02f45db449f87f6127c6cb8d2f17ef0fec39186092b8a1bd46c3449f8f9a1ee442f86ef0e2e4a5c4ab94c9125a182446e8bc52c9a50c4885966f28ee0084263849f160228825f1c3fb09d2255c3778c52978f2fbc5e38bf10dde1c5c30495c4836b5934a1897552cde489401084e12502) (ReplayFast.packedGroup 6 0x30fc4e2866a8bfb02fc05e84ff00760d1c1f987b91906186436181790bfa1e6c46a8b77053e602a361cd71146619ae38197df2fda493414c86fa8c33085c6978a190a7f1c0c19997ed15d21bec92644ff817e00ec10b866b2fae5fb205ec0bd0d3a00ec19ecd69047731146cf8d771a6a0fcc29f40bd817e1a7401d823b042e320c05e87171ab630dc5b681790c0612cc1f983470de639cc77c876a817b182438b932d017a05e425985fd11a63be449d979d16ed02f66b98b6f187202f46b6423b817e00ec10b8c830e7a4cb46188b651a56617c4ea40bf817e0cf411d8bdf17b22f4401d982d17520fcc30c423b867a08ec69a8d691aee4fcc0bc85fd0e4e33a4a5f92f128f247ec6cf8793188a0fbc3da873884770cf405f86f1297e224ca3c91fb07de08ec20d84ff02f23d7c4488d2489ff34dc27f86c28de30cf405f932d083600ec44997bf0de208ec1f794cb167508ee20d9673047605e46ad8c3927ea2dba378cc311a562d940078cc88d87350cc168c328477106c7af823b23aa356c49e97dc867b00ec10b866b2c3652643b9877b308d02fe522869d017e0cf45ef8bd1297e1c3c9cc91fb07de18665e28bdb2ce62f3c3cd8ba8867b0cf430c82a10ff234d46b484b30bfa23449a7932d1b191866a5f870f1bd2224c9cc982511264e649968b8f18b200e46ec433d8c32106c19e461987de47ea05fc69d00761b0c30c80bf07de0fcc37883f707e61774c0346f18f4a30ba05fc2170e4e348467a8f83017d186630c83f307ee1bc41fb83f30bba30e420a8b6e8de3309c20a8b548c33106c15086190bba1bc43b28d268c33339466d81790c311c9e2ee8d768d872eec2ee8bd08d3b1cf4335c217007618ccbd696448a7f1ed43cd40bf8f6a335c681879b185d02f634389d480e302fc64f80bd0e6e01c2279d7d91e5e14fa038c0bd00e2066c111866a80e302f40cd869d0a5e13cc05f80710336085c36146ff9f1e06f480246c3833602f42799659224d1a760cd82170c6a066a33bd44109de469c97c457bad5a4be429982448aa7386c70b86811c31148e0f994cc88570fcc1fb8b3c84231ccc3df96f7059a08441edc46d0d365c2a16dce5d14410b363df869d268109162368bb70aa501c637f8523042e01c4180857b0d863d148a2841b02f20a8433b91f1076a24d4445888907b60fbc2ee842b1dde346c5b08245059a0b6c9d98d108af737ac6f18ddf10de34042bd841b0de21a041b183b523a20c6c18e8b128a47148c37fcbf30bba2f0a291c0710a4615ec33b86c38bba348a33bc7b109d21774616457b9bd636b462b84ff8f7213a2267ce191c2e348c31e86f10fed02fe05e8737017d127e34b8bc8817f02f405f830103350b9612993ab1512525caa68966836b103c7059168817f0b9465082e519360b940cd81b5017d04de3d887b9195102fe0cd80bd042e02fcb46866b026e2fda179c795193904de64c86c305e604dc64842f39932085c1f78401093e0bcc27f449f876a10ac7778f79051e544cb78839c85e724ac46d892d11ba1bbc42f911b184104de3db85772e9102fe0cd82170dde02f429181370bbe13fc5a4892d11ba02fa09bc19b017a148c42f82170dde4a5c49688dd17ee02fe39987cd2d1a130c09b92650cf6600c28e85110b1a11b42a980bf176d088e3e6822285cb02f40cd84f30af6085cb4682f3042e5a34335849f05ca1b0c267449f8cd60fec3778957179e0fec37789570cd6127c3d8857717ad19ae10b968d018e1cec37f8a0522ca1f942c6449f87f61bbc4ab82172d1a2f9c24f86c32e91199638a86812dde1994128845b146d15ee0cd80bd09e615ec10b85230cee366a2bdc7cd04460fec2bd8d630dde255c5e742f385e61b0c33544cf97b20fecb848956893f1bfc60283fb0f72177c3938d971bb62fbc3ca84cf12ee127c5f147278dde255c37c46ff842e5a34bf8976f09c2043c79346f98f722fb42bb8bf08cef31143dd892522ce1f3411183fb068e19dcbac8bde8cef05cc0bc8d77026f07fc09b94090aca19da2bdc5230f9a088c10b968d0f72177c2bd86f90bce2fbc3618bc08df313a461f457b8bbe1ee43e6822307f61bbc38b895717a2217c3e682231752130c1fd92971256236c3e682232d1a15ec2398ec10cee0624932867b0cde2f6c3eb83a9233919de39987cd2d1a5024100878f0ace030c05f8677005115fe3d884e88af71cccb8585110cf6147468e4553817e030c3e6847308da3b048ce826500fd148e3e682172d1a0d44bbc95c3308e09ac13287e5027a31cc73c44f3836a066a111ccfd1dc902f605e8823017a066c2798523193e148c0cd80bd0446154c6088dc91ab237ac10b857b07de0fcca638c748af705e42fe88d523aa08f470d87b5042e234447a8abb0f365d6463a876d076a174c3938433174a1bfc37c8d231c1a150cb7094971b72385c09b96a11a91154e05e819b250615ec0bc823d0aa634ec5f48dc50966106c3b387b11199154e94197cf0f72154c5e589f522a915ee941819b1b5a351c5f987b9123615ec4308de70f723b8449a888b126e22fc20d82a130121dbc3dc83b523ce0c6c7aa8251073a5de409487cd215215fa2bdcd470af60fbc1fb8b8d042e44422bdc7b91dc224d44458937117e24e447a80af083660243b7893f0af619ec4918dde8a47066c05e822317ee)) (q (ReplayFast.packedGroup 6 0xc7431e8681064a5274482890307560eb48ef88db10da23ec2d287d5067a12d424484630136569a04ccf4517ba5e6c2ee893911ba21c41358b7907fa1bcc18e882b067a1d1cb578d19013214749478d1684d72e8468f83fd0af60cf2108cdad1bc6379c62b8bf31bbe2e343cc868107fa20ac13589050ede15ba0ced1f7105504f63cc813c830b52a4b458dad1bc6379c62b8bf3171a1ee43cc8268814b02940bfcb3902fd02961808e1929522e9437986f1245e0844b458deb18ea085cb468c110e360c740c28553014a0ea421983cd14165aa428e852f0e8a348c481886d2f89029670c8c110de231d45d285531bfe383470d8799054610cc21783cd141602949288f7f20d606740d7904d023e3ff2151c553053a386438d8dc91c361ed41de83bf0fca18dc2cd96350fb6247c43884cf067a1c2c04c972a84d70c7438d86f30f321ed4a4e8743120a240c13596c6830b52a45d28359042e5a343e69847030619ec6ff8e0d0d261a440c2807e84d721b41b2867084d30d6410b968d0f9a04f4c23891f0306237437d421186020256a5482172d1a1d947468a8b012a1fc42d8828904ba09bc7198519004e11f20c3c19b00e2065c180968b04d652a410881871b2e4d8c3ca87b108da24ac46d813d02fe177c62982a30a79061e0cd8071032e0844a54830104d6061c134853f252e24ac46d85df295214fc134968b1b56311c3d8813d02fe0a8c5f04187833601c40cb830104d60844a54968b0f72061c2ef869d02fe0aec1ba8c5482ff085cb46817e85770a8c37c426b8b9201c40cd8197042e5a341ac94a90576088c3e69847030619ec1358beb1b86371c29f8b850e361ef2135c0712952066cb458197030e365c9b187950f6a09ac23642bb80e2066c10b968d08e605fe0bf80c723d61cec793832f22ca13043f28516830f065c038819b030e0aea2e4c19b00e2084610b968d245e52a47468a8b27be42b42b040958e661efcb7b835904220f0c166809486eb15dc62842a3980a21bc1ba892d11ba0a8c6b98d710d0215dc4158b7c85470dd449688711bb637745c386ef053a0c7416482a30af7026429786768a7b2fbc37c8be088e701c4b4585df0fe636bc6f28de91bc231645fa87950e2a1a042008a531a1224ac18e856f171e0d149d1446d8f2a20142ef86fd171109a63ca879d1899061e10b968d02fe031c43b967904d2061c55584731a1d0aee0cd819700e252a415d85df08d909ae49588db027b085cb46873306b21f34c2381830cf61f5c1d4839f07420994135866f027a12ce3f28b1888db5a2c34e86ef0f2a201449588db125a23743da968b042e5a3439983590f9a611c0c1867b0fae11b41d48bf5073e0e84c01826b0cde04f428e8b1888db085cb4683590f9a611c0c1867b0dde1e54402892d11ba20ac29e41838f9a48bcb85955d096611b41328183027a2d0229ed68b16dd12ce3e6970b2aba11cc52342bb8bbe5a2c10b968d0e662fc462a8a53125a21c4a548b8b2f8a15ec67f42a98e321a04b7c4197a866065a151c795252e3424496868110e233ec5c397c317d9065e038819b057614f46d0853d1ace0a8c29e807103361ce415485c12506085c259855b23fa24d490985c9119e05cc3b1846b22e2065a154c55b0b824a0c15487270e731704902453f8802100c59a453d8bbe0a8e03882a32d1635d2279c5430e0a13aa151c19b00e20a8c15dc21727490a8e03882a32d1635da151c07103361ce415187232d16085ca5484f3188e2df45f09135055e05fc496853d2fa20ccc39797ed0b2e33ac18893132a9a027ca718ccf1c763ddc15d89d68a7b5a2c15194a909e62f8453087650a7d13ce8fe8935105a13cc29e97d1175a44d4595453da3fa24d4416869d18720dd689a8cf117110a8e1ba82f52d16085ca54853d245e1d9c2a1823d0c6e1cc415180cd22bd1d9e6238b7d226a24b446e853f1b5258f44158da50cf658aa29ed4a923fa24d4416968b0a7a2dba1bad68b042e1c8c1ba84f3125a249488991fd16fa33ac14e809f13ae48bc0548e3a89e7179c615913516b10dd6203915b26a610c4217818706ea0ce405384f28ecb0f0457e8e8c8e7301c4b4592048e4f47f425989188df719ec41546f198ea0ff45d246c3986a0ff45b4453f8a7e1a745c683fd18ad1a762018401166d14fe6ad853f1aee481430491fd126a20b46ba866b8e2e1bbc52995c518a9186662783fd170517f639a83148a7f365c5c48de31bca350c3da87950dfa2eba038c0bd00e20c7e18f819a89ff13a45e8431f9f2600ec0c282172616224c6e58632830b1cc498d40bda86602f4650819b00e202f427f803b030a326c6488c89193a17fc2ad85fd265a325c99684bb0a86085c44986390b361cc418f9187269a326425f8ec2830b324464486091936324c97d97ad293206140578125042e224ca428a6889ff02f46508071017a14fc30c8c91026e32242598c9d18fe1c5c91f893911ba20dc49b855b0fea13fc5808b45082a305230cc0bd033601c434e8c928a7f328464494bf0a7e17f62ee8c788a7f32443048c93306a1c443698e07297e1e843fd92fb0b9652143c091e328c248da27fc6f30f2e1a1c4789094867b1bcc18e829d059102f6a19807103363e4c05e40bf8d0e387205ec4ff00760cf405f80bd0bfa085c6b18a2f0a7d17f605f80bd0bfa) (q (ReplayFast.packedGroup 6 0x130c4f8818504a62a241228a648307130c0c2968b17022d1c3d884e905da2ca20bfc0a52d16105c061813d0592026c30a90df0b6a185c86e413d8136030c09e817f03060f0c04d80c3014a04f40bf81830bc61764105932d2ce2336a105c09b0be6060c2ec8d730b3a082c11c8d70841717649778409299635b41058d7084731e642ce87b9309624dc46d87d50d020d941118d6e841b031cbef8333069a4934254828d13d223cc75883bf0865060e30a85b50be6060c9739102830718542da968b0be6178c97591270f16293c672834b1cfa1c3cbbf417f8186029409e817f0312026a0bfc09b0be65a2c20b8183041a16740bf82bb04230fec597417f813618540bf420d8bca31c20c1d68b082e026c2f982b321bd05fe2da90da827b0294061813d164a026a09ec09b2d160a9c87897ad0c2a16d40c1841721b902960bf87070e5a02943fd93b5067660f420980350f4e2b4cbcc940b1e420a4c17440a5814a05fc39680c301360cec970820d24ba08e433d8269027a10ac10885f30f720b6c3cc89ab122e444c4098725215d0b6e2f987b905ca175c65784e917e104f609e86150b6a17cc92e83ab0b3a3cc47f442699c2247d2106c09b14d6130cb7481851c4e3fa2052c89302fe026c0528127098606147f4417f841a05fc25c80c301360b6c134938d079a52a4215c42b087f1764623442b8bb20f6e6518be10afe36aa1e6c4b9271a52a41b2c3650787176461c43658f721764192c4ff19250a8e4768d73296a35b2134c2db041a030c04d94a925c20a8c1928268854738542f987b9309624d441683650bb2306415183fb0cd50eae2f987b90bca0b921b2d84b126a20b43dc8a530bb20a8a16dc17f06be05fc106809b22e60b6c970813c85b717cc1808f390e76464a106c17f0972030c04d82db295208349c683650bb236ba1b2c41327e20d942ec8c5886cb4fcc30a90f50b6a0d943fc83f3068e3c046cf87b50ee247546bb8bdf02f25d621b2c5d91965083610682db82fe0b6c1afc4132bb90b6e334809a82ff026c0bf927c84d3365c62587b106e905fe15380c30136130c16d8269271a0d7c61b836502fd0dd665384e917c90d963d884c3271a0d942748bce86cb0b6c648417f89864e349da87110c2a0b6c3ff8d97195233cc5368be707e61494274841b08261edc6dd817f21990d7e30a85b508260d7c2f18c2686bf17cc1a5859d21b60fcc2f18c7886971ee464e84e917b50b963638cc285b7062cb7442a7813609ae2f18ce882ff130c39986e905560a9ca3482da8187026c135817f0696030c1af87050a624974396803b082e27cc73489db05ca0d046dc92e31f822f3410882b3256605a4967435f90021c1492e872d097238444f986e906820ad48c3972e81871c14298925d09721ffc81982532ce2030c31f87a3264e5b6c34f82db2ac649621a5c26b2f3205fa19ec6151b450c962ec8c471b5a2f8437789632952328a0bfc17f064908462ec8210864b026c01d81888423179462b41898c2a03720bfc26b02fe0c9419e803b2d16062459a8c4f182e271c4bb834b1755062601d968b082e08445398cab03120d2e063873b309e5b941a4ca0522ca14cc24d807e831300ec5f48189228a13a219ec03b064a09ac0bf809b25c245cc09ec5e5189e2fa45398cab09d204f48a2432580760c9404d817f0be65a2c20b90df0bca0aea192c03b013605fc8b992e106030c0494a431f9e6610041fd8ba686031ee417dc5e5188613a464f42e58e023a72164c53f0c310aee159842b18450ace1fe83f308022d3a151c90f196109ae01d8269a27a026a108c5e501350836052809a82ff00ec04d817f0149060e378840308022cfa0bfc18302fd067629882e482ff05fc04d418987822d4c39983db059a14cc7588343086105fe01d968b1d9e105c0bf96e8830700ec04d81830149061e17d90aa830b0114025851a8307130ca5492e1013618540c18189030e1f0c1e08b53030a06743bd8e6706b623143f48ead22da3c7c1ce8a990f1e33dc03f419d87822d4c30a83c3299a148c0fc8bb506be14b483d41878e661efcb7b813d030b178404d41838986026c30a85d10ef21e041e088c52c8e0acc3f4417f87821f0c0c48615224e460c3c796472632148c0fc835f0c3504f638987ff151e4662052c5e50bb237aa04dc31f012a1cdc0cb409580e25d9c04a40998e5a55345448f6a812b065c038819b02fe066c0cb80712d16061ca5480a50602025410b81c3013645147a281830132365c6368aa3154e37046f18b9d18124d8c707829d0c7a17fc2ad8799247e10fc883907f127224dc49a834b06921a0c342887111b6484c4c088cf041a1afc25b84b510660b2204cc19b032e01c4180818729525a2c93980a5012a026c04c813c830722e42198a0b24a104f67a2821081370c0404a94a9245e0d6410b968d0e661f34c238183030a026c2e19281230e04f47028c6d1b822e7411a85ff1eea06dc832413da95204f46278c7117622cf463187b90f2e09a209ed4a922ee1c5c10b968d06b21f34c2381830cf606743d8813d123e245c41b88dd22261d0cbcd8c03147e2e0a0cecc0d1742298c704409b842e5a3434986910fca27bc3398636813302646278c71176231a459e979b0d02067204ccf45228a13c404c8a7114de37145f48619170636f43cc86f3053a) (ReplayFast.packedGroup 6 0xbac1598f9f0e021eb21a6c34904a6127401c804b0866479c2168eb1069a4d9a129c35f019a0d04199834928fe0d940fa982704a6494a1b2c51304050d7e01c83490866479c2168bd5041e0d342df4349844e00e216dc7c12bca1652066c03906920cec1a082db2a9a0d7c21381f7019a540ca65836486bf0d2416d833b2a9a11aa16dc34906820ccc19f803906be083c1ba81431a2a5f2c16d4375942600e21b2c211018d0d7e15d8038869300e41af834886c342dc7e290b5108e41221afd26b29310d2601c84330426085c1a480dc86ab1b5477d434d842e1f0405195e50b2a1fb40258fc086971cb44c7875a869352ac8ff91371faa5e84bea4187990e061c7fd433d86d642aa192c489091e43ba122c1430f9e0a2c122887b304e3c1c270422b84565c72180c66f1d590bee96e812500e65662176c439090a50b423341b7836e06cc79f42e98fa61ada151c0f51e3903361f3878307d20ad491e94d9040a0a8c06642e58fa65602164c8010592595a16dc7cf10f50b26a758e008577050c0fd42b390025b9a153c6df263906765bf929f03390a8e1f2836100523884238429f8b22012c71141838286060a13fc4ef2d3a46a4b56427d8ee61de42c9426b9eba3d3c7b442698bb235c2133c4f9240906160778184848b050c3e78992827f5a340a187cf027d090e982866f0d6904fe3d5813e84230aec1598210844f1f3c11341858a1606120c1c7cf23ca089c3c78182833309f413f8fc6827f60e4711813f033108ee32084c4847316bc2d6807e846f1a6c7d2422782864fac8f24223844a45d2106c4931071082e96e812527be518a0cecb7f1869061624d8554830716649b38e7e82ff2124851413da77a01c2063d051206e4002061c16f0b6d02f692d8853152502960c583ec8073030c01c80c70bb2356a01cc0a500725a2c05e40a5818e0294bd685e319b1031e0bf80a50076310405280c3018e00e409e817f104600ec2f88d970a42061401d8615303e208420991172f5a1e0436d854d0ba25214b2f8f9482ff029406180c70b3a00ec2f88615309904f6052803b018e030c01c817f027a061401d8183101608ec65041838f321ed401d8615163624dc46d89ab0bb235c433d8681054635bc9779431064904f6052803b018605fc063813d1b2e367c01d85f10f72493c5268a4911264cb42dc8b771b12193c64e413d814a04f4405889318f904f63cc87b501861674052803b0c2a16d40bf80c70be200e458d893711b626ac33d818306be04f20cbc7730ef64a4209ec5b9027a1e6458d893711b61f641d4893b105e065c28e862b034206dc0d98f532d2a3f9a0cbc13d097a1c3c58d8935111624e441b971b09ca5534224819719362cec5ba83470ab20a7c8908bd907ba361c502817323de451c3c08f72832f148446f81b32015060e3da859d163624dc46d87d9075226ac33d85e30be218542a68ce30a421fbc99488df19be33840dc81b3259a1c243d391ef229a402c20982430e9d05fe052880b014a00ec06180c70c2a05fc2da8183030b17646b941838be24baa0bfc0a50e06030c06385f1030605fc30a85e304d631e43dc87eb0309060e05280c303065eb42f18ce08307029401d80c3018e05fc0c1418599d215645dd41838bc64cb487e8ce5046e337a0bfd7ad0149031ea19803901861854063929b014a00ec2da93012205031e01c8d27014a5eb4063413da9f604942b39146818f00e466485e3018702944058070814b50cc05280c3188502960bf8039032e031c3dc80c3027a0294699818503061c1430a85b501ba0bec52b929509ce0d5425e872f082e099c72b4183a3fa24dc6ce879911b626ac33d8d99030650c41804185a3fa24dc46d893911ea1c8c2f987b9030a1e642ce89ab0bc61f6433d8c85075215645e194311a2e11846a496b10af906162f18d1e827b04f40bfc0c31acd04f601c8197031200e40cb80a5018e17942f987b90c2a04f464f855902fe13d45ee417f9b3200e40cb817f0307612c49c88dd11ea22c429087230be6364c1808461291a352428186bf04a202b4a60874682ff065c64f87bf309624e42f987d10602294452a8735044e339cbff8b792bbe193c6c5413d807204f2052c039014a06240cb40a5814a065c0c58a571c62178c8a38ce6827b029469940c7807219a40cb40c3807202962f28196813750c433d89aa80731cdc05280c3013604f40bf8039018e060c21f809a83072cd430a820b013216d497398191851031e01c80c7033a026c92b81830bb21c0c530820d07b5060e2f18cf4818f00e404d86150986082c0c2968b013216d40638d691aca1ec40c18f99013e31ec27482ed1779060e3d8968b0986061464884e905da4582063c183170900e661b809b1ad20914153870f04d200e416482390bb236a41ed979d018e24e441b8223140a28fc29b8da50f4e59ea01cc3fd0e1e12e49778a7d1aca17646d48da500722f82153c2451ad2026c15382c90bb21ec46d483db19d6088c6d38681291224148ef8664859317646d542a784d24bbc20491d907ca09342ec8ceb16163692134c5d916f909166b4809b16da5eb41fe968b0c2a0914c2796e5093657d4a22976f069a0e4c219424596da35943d88375179e13a44858c7a82ff026c09e817f067908e625c85ed14c20f6c063873b30220d2491c420b8132)))) (q (q (ReplayFast.packedGroup 6 0x3aec02080c31af634a47918439139a118406083991d6506ce0a58e071d764af20a5ce070296049c2a180f48297052c36b86cf0eaa049a0a5c00b0c661b5c31f86cf0c820dbc0a54167801618fc32094fe82b34a744fe40c381863b541408ed6824f002c093979282971d6c3564127801618fc3209501001618fc3208f1881eb1b7c3c580e38b9627f2051c5a90145030e13b82751dc501060ac8ef51d65002e0da851b001605b402092e900720f243bf877701c61f9c50f8fc08083010400581b50efe1b5c3c6863f0c8a1ddc06180f5040610a401c87e7155a0e24b3691d681eb1b3c36b875b01ea0eec071c0410a361dfc3c6863f0c821ddc29287e68187010428d800b02da06d43c680e301ee030a071c78d036a146c005804101c637bc22486cf0c8a0bbc07a838b071e1f8c1e5938281eb1b5c367875b0016146c0da863f0c821ddc01c9365173e2312071c16d01e2030e10e91410071010628d800b036a028c07186cf0016109c36b878d0eb6010463789a680831b5c00586cf084e1d6c164800b0a3606d43bf863f0c821ddc9b28425173e1f9a005c0410016146ca9a8e8f1ecd010628d800b02d2010425381b5014616da005c1b50dbe1e2c367800b11ee172c06e400b9c0e146c0da8041094e028c06183db01ea119496f846705725e1425c8ea51bde19043219853024e12142db816329ea002c0a38def0066270c39e8c0b04f60c9a093ceaf03663982020c04102ce24fc2914041808200e40b3893e808337bc22481671e2e146c0da87d100661dfc3c586e10d9e1904321812701465e2c2d685af07ba143c950800b0b3211ec93a952301d25534686832904e2467cab680410522052c8dc8e2a824f146c0da86d725ee14b409341678a3606d43f184ab071a05a42db81b50efe1e2c3c686cf0eee07ec0b3947b01b90e3628d87e30dae1e3431f86cf0c820e3428d86d725ee049c0da851307ba373405191cd15c1144e28d86d725ee049c25587e3036a1dfc3c5878d0eee14b4051978b0b5e143c1c58ff5011253ac289452da39a2b8479c452587120a4c5cf4523a7be146a1c6c0391e520e345cf8efd0eb50b261dd803884f709ec16444ed8be617dc50d415982b6056475342c9998a3b8a0dac1b51bde112436f86cf09da1e2c2e58777100e27f20dacdef08921b7c28d85b30592048400e81b501e218b47a541b58a3616cc164953509c24f7c2d885231f0e03d40da8fd28a471e343bb878b0efe51eca8995731d4207f40e293b521ed0b2628d85250a46119c9da85a90dbe1e2c2e585b10b6618543bf86d70eee4bdc31a809501ea4a2450685451fea0b245e687e68593065423386d70dbe1e343678f290591149636f878b0b96146c6f784490d9e18b4c1a838713f9148e8cb86df0f16172c2d486151bde112436b86cf25ee60d4093809513fa20c459692048593101c16445219cc63aca020c041007e39c228dc77f0eee3072289c6d70dc21b3c3ad8ab11265143e7968e531d0a069472a427b84f609d475f41678efe1ddca9a81670fd113fe03480630aad13d6087821489d33cf46bf44e1802e019409044cf9d223a1c0d68eaa898b46b4777839d0f9a4452260c3b51ddd12e61ed983708c912de03480672655052e0a58ea7029a39b20a5c14b02ae39d2236c351235a11b41ce44b5964e54fa239c41109cd11c69ea90a288db1f34b78838c88cf37bc22494852d2a0e1a232d26901b910fe9878ccc88570ff456744138f061e221f6c5e515f10fa607b834287bb54347128ea9037639521edd29925150f36361840108062cc21e1c40108062af20dbc1b71e810eae86e862321b10dd6612841f063d0d9661282eb85d60c7a1afc42503050d760af8110869b10041fd8ac88693007c12342eb88360f7c200908485bb1ca435942bb8cda1ab2159c84b06d10a7e03a807929e5080e07b82d6838f1f3c1d1414381e25eca09fc2fb20b504460a280230222528a076d567250d03363c795ca80730b7407680cd084a00e4a0d8182807303b407880cd0072109410b842902861f3c145950b0f1e157c2b18465244e5b4c1118205010e3882045d3b50e2257f404540ed8072033409f81c702de0a540a187cf051607fc10187ab01da39fc8e4983b0b31071e01c8143027e2aa41018045019a04fc0b780392a9a03a4ab980872c4607fc5089425274660e471087cf0d8904fe01c81c7027e023c14f41c7838e00e41598089053f050c3e7828b2e960a7a159d22b007104fe09f8038853f60e414f413f85160aecba5813e84f309e467641bf837e031a0e3c2b3038d0b761e080cc8567506c0664253a11a34120fdc7c10f4223dc05187e883831f3c52d4183830606fe0e081bf1ead049609281ad037e3faa0c1cf89037a4002092d051034e4002066c183019a00e412982b3084e104c0a191e5073a0d7412e812526b607ea0d7c1af20250ace129803923ca1dec89d42538072060c0a187cf051633048f28cd10ef6094c213841705ba5bac2b042538a2610ba0c1c0390866085c107821304a600ec0c142538a2610ca122cffb027306cc83440cd8072050c01c813906be0cfc1a080cd041e109c930827d1cfe61ea066c35f06660cfc0668245007104e606680390692094c02585850b0212741a6833f06660cec1a08db9169608e409c842f04061cb4285850f082e) (q (ReplayFast.packedGroup 6 0x30ec1a88d7f0f620f6c5779669083a2c42109c0111876084c6bd8695127d084e13a83fb0e3a1edc1098d5d03360af45778b71083a4c44a688d6b126a1b844458239932e2f4a109c27507f616bc3db852b002230ec0578a3b0f821f9c3f486ab0d3e028c08c823904920e2c8bc83451a520f642c9821315dd16be00883bb1875156605193c2857b35740cd8b5f15dd09d66c08011305a30ea074cd5d0b0235aa008c3630dae50cc6c183470ff210740748d5d0f7200446be87170ab247cc3248d7b126e360401d8d7f0f322afa008d4331b0603a46ae87b9083a0d1c1b18011057a3602008d4331b0603a46ae87b904ea00446bd427581d23574a198d830e3a0102074c2751af615646be80e90b5e3604008c0110dbf224c5b84011947650cc38183bf17a6360c1f880108b5f03a4a198d83083a0d1c1b182bd8dee0fd446040e984ea35ec2ac8d7d2f961ca4a198d8314761ec46bf83c12c5a1e1c01d8695257e4ab490f95d91b022b4c8d28bd31a52028c2d7823907ea2dc430780b31f9636e407482bc8ab350cc6c1841d0b8e1c5c2ac87b11afe00ec6c0896301822f4cbaa8b708ab350cc6c1841d2eda47ca13ac56b2866360c20e85c7146a28e438e87b70ab235f48f98649127224dc6c088f511ba236c01d8d7f0f321a04b7796af2dda600c3ea827501ce0eb41064559a866360c3db86df1ad61ba45e991291a52183c2ac46e98dbe35aca198d830f6e10740e186e116e2521c8ea893d136a44a469446e18ffe0cb236fd4331b061edc38e81c3068e05f4988860707ea0fc471b8d8116e22f4c3fd832c8daf00e457746cfa43a466c6bd8d291e0e420c6ae43db88ce066a189cd29124a444c49688f51afe5d9c01c8aef06260f6c6c143139afe0c4c3e28d5d2fca35ea189cd7f123a360451d87c725da2a446948c3b0e3252a45b883ff0f8a46046bd8bd3063a0c4a34ec69d01291b363ca87b12e751b1e3d889f711411b162cb924d0a0e15022a3c5fb083a0fd455786c1124a24d48974093a6a2024c06844a5a5e2150c48887a709765a743ae87292b2e129401086b300ea461a1dfc78706664934885968f04da1fac158830f0a8e228c10783bf17451b0e7218db90eb5001e0a6954105fa2204426883d000e2a4a262c3b5098910ae1da803886df10ac1b742f785ee42ca2ffc6fd100911962ff846516411ade20e83728d4308d405f469d80724f2c038469b9fc6047c53446938f6615da155c2ab21851a1606d84f9115d16262c490608d070ccc926826d0d9919de2c685190e66614a335d7a32c2a4be2332d0cf2311188e3118fe488cb199423245ff8cca17fc58146699c3e10ca2ffc60d0bfe2c32332c6070c1a36a2327d0eb20ee074481746458a5a47b2321cec50745190638095470d1a4a343508e34865b0cb429b850724fd18fe3999349296e11dca06856318e518ae1e380708127024c2744627afda189c92642cb859630fa313c54b0a922eda312d17d13be4f2a0bcc17702f22b42311d31f0399164e19d91588973157c29c85490f9e52e42c9847b027612e230dcadf0c122baa30cc0ef25f9180e30386018c062b9a151c17702f22b5a005c00b054517de00597208be3002c43c44478016111a2f6c00b20a5178600598728baf002c8bf45c9801651722e1c00b2e1d16e60058e0085a3002c16845ad8016226a2d2c00b2b35032e00580ca8b3b002c4d6459980162a022cac00b11fd160600588aa8233002c08c457d80165b722bdc00b219515be00595e68aa7002c52c454d801639ba2a0c00b247514fe00596d48a7b002c8c845378016593a299c00b11c114c6005913e8a5b002ca2d452580164f4a01bc00b006d148e00594668a43002ca32438580160e1228dc00b2855144e005910c8217002c085450f801646da274c00b0dd1134e005879089731e1c72142a98f660aa225bd7670071119e1e3803887bb002c1ee442b87f6100c5a643c3878610ac56143c380720f0a1e5c021004e131c51042c985920f2a232cde50c02370a230c10f266252e40a2444989865b321eec7592f110f6e3d89762879737243008dea871f2c142ff8b0e871b592458b4387883a003a1b7ccc307ee2e82194c35107450c9ea95975c85e355cc9a891cb2ebd0bbe3f883c124ce1fb48e392d28593181cbf942c38e2a5e7a115c22b04dd09fe36a938284fb183c95a41c984fa07240f181d703d63ec20e4c27d039240f40ef8fbc84fb09f413f8fc3207509fe0e581d51f6509f60e4907484f70ed47bc427780165e22129c77b0f5107065a981c0847f14bc13f42038be64baa0fdd0e30eb903d63c080f4836b0ea412941b38f2a231a0b3c27d0585052e03c823e824f129c78740f58ace392a061d1851f21030637e894e80831074439400b8082002c70384e6808301046f78449070e150c09340419c0e03d2005c00b0c820104024804b096e03047658a4281830104270804100ca01a40a5800b0b7e14843128a3a808337bc22480c1070e0104253814b001616fc0b788448183052c060800b0c7e190427485e302cd0306020814b00161ddc2da956726ce030475c80c31e5660847d6912929321752061cdef09a6189c66e40c18016397a020c14b0016190431f80411d7613a2020cab70296002c6f784490c7e190432186ad0366132c1c3854119a63b641788eed08f6) (ReplayFast.packedGroup 6 0x42f45ae90b712ea48149968442841b0834120d6331ff508362788009217203148a98fc5000a42d401f86151de200bc0a481bd1efa03c48b19591058e137427184cb0a2e42f4bd186dd03ce126421e8cf90a4a09c42b5805f041a110c24a8241217e421c162833c818b3bc40fa85a50ea2023c7be89c1016f06f47fd4005ac663fec77880050b4a0132002c00921720cdc062848d0c2a3f148a98527116e22d444f883f0896001405b81e721790cde27886c91f8a13ec85e40c5899613541a440098c2a18b485e90bb029e15cc19b90b5091e0d141f58ffb20920314a7e80090732132c26c8349ab223df219bc3371ff6069c824836900990cde19b834886d3137cac84349a17a18b485d8615216e12241a28ffb2c6642f430a862d217642dc24483451ff603142b98f1b209103160e181e703ba3f1482487510d9203144e043458ae63bc40d392d12092079c0de8fc50b4a3df219bd6332bf241240d58f7c8643544c8144313837241a2178d5351ff50b7e24890be848b15d498a41b9840e09140dc81a121624124aad843285b7069c7fd42c782d642ac0af902902da42ec0b28ffb00f203c47e290bd03ce15cc106890706d6213c843884b035b428c1b483632162462c171834883033f1410e9049152a06b48588425205242cc824810321562a4c4298843109e216442a8887010a42f42e28181058e42e431690bb2c1a42fc254900e858f184c20d8ee6858b0a6460042bd8bde17aa14dcf9b1eda187c7cc42958436086403f41718b521f040b889d10ef247e43f682bd0b5205c43f682950f8227443bc91f9079e390c14d42bd8eba15242a58bcc82e316a416282bd0d521aac34a8f6f26fa18e42a58e43179a04ec0b842c58a7218ba0b8c2db02e222b423d42bd83e216a44c2806d13f907c615e81f10d3e12ea15ec2c7057a0b1c02480170036011c16287c303e21a7c29585a92b260464a8b83a310220d64b6985430e0a5a747c8857b12210b1e0f88543058a1aac6eb80f315150b167b782c5122207c434f85430036565cb4e42bd87820af2162c7c303e21aa435582c51ba60b1c2d4959316a50b1e3e19493058b07c43ef87e11ede0af602380491f9d07c62a187052f9a473c27984e503e201a400d8455057a1e8cadd41f19ede07c215ec06500ce01a41bb41f1af9a150c8e784f30e0a139431c85b30b620af4033801b2a2e0ddc0f842bdaf9a150c31c85b30b620cdc8e784f30e0a13940798aa1051e582c22a802121590a6e3f684290c7104f609e869c84eb1cec39a91b4847307948a5955684272a642e4420d88e2241a0f6c6fd0bfe24bc16241b1815e24349a340e9808e4682049c0931b06004464a891d01d206c45b840e98126360c0088c9501d21abc6be40e981d22f4c18e8d81080607b461d8011192a024c6c1829d14a658f44968d7910e22374b59867110563374117867b0e161964b05877323b60c4a0f6c0112ece3252049c09307b62bba049c011192a024c0f68d7d24ae03720f6c0931ad6070c0088c9503da1014a2985df1b02105431241ed9876024c6b5860701d22f4c20f87250fea004464a8a351472206449c8937106e177c6c0803b25de35fc6bc87b1139e2c0489c932106e60eb4140855b06420832049c0931b02004464a81ed1afa03a45e9841f0d9e24d44168a532ece30ea049c0930022325420495dc83db004464a94a90022325404992091b0203a45e9841f0e4a171c5b88213080607b2109c0e917a6107c0e18011192a200448a8d290c1e57243f883c12ece45c4a719003187507b66bf87b12191024e0748bd3083e004464a809303da1cb429992bd19ba2dc404f80e9002232544008a3b0e0660b420485c3187632f41fe8f431f1907b60498fd91afa33740748bd3083e171c9d3893910e223748de8d81007606c46bf8b71053a027c18e882b058e44e433d822f23de35e20d8c0112c51024e66e80e917a61c94694860f016612bc0498d7d0a3e1404458987c8127024c61d982d2579024e66e8d29095e03a45e980b30c1e070c39287f5002232542e38363237a3604109893911621414280845b0a3a024c6bd863d0f6e5b7c8e2829b16e2103456382f1144e3f2c0d281b103d9024e3818d2901d22f4c0088c951002171c39480931c92471436f421381d22f4c20f93ad1da21ec46bd89831afd03a610992bd0472084c6c080e900722bbc9798d831876004464a82af0bc235f4529892d124a20dc889835906324e8c6bd8b710f6e3cdcbb18d791a521c2c29f423981ba084e0088c95081200448918c9481d300449b68c94802303a40088c3b06a20ed48f2819a81d3084c6be801118762bbc13a8d83083a03a4c3a893511160af433d82df16e2529c6bc86870cfa35fc6bd803b286208e46c042df95de09d46c1841d002230ec07482131afa167cc3a42bd95de09d46c1841d002230ec07482131afa61d449c88370e2e0b7c5b880c11b0200ec15e8d7e85bf171ca538a3d1af208bcb2e864d1b021e5c52e40e98c1a181c07442bd802230ec20882751b06084c6be8aef083a228449a888b126e1ec41a885c7112e35e4a53914316e109d63e48aef042635f40088c3b25e62f4c20c93810f8a445cbbc8d7f1af6094416f8681147a21d45b842138d76203c13a880307a2171c1fd82131afe42043ca88051256249446d91130022))) (q (ReplayFast.packedGroup 6 0x42f430b90bb017b161404183a904e2070c7788205085a3bdc08c8186808706e4834804d2052040c03c807501060ea4138807d038602f4021900f25ad02f60dc9069009a40a40818005010609c403e81c3287a01663e88043a0520534abf403d810e136c0c285370961001e0b98761010609c40e1804d2052053408181551525000e0b98001010601d403e81c3000a3bc4001804f1f8a001c01e80430ec100f683480d702ae05cc138807900ea01f485c803d0ec2029c02c801d09e24fec42085a3005e04847fd4059a17241a40ab80850156029c01084790ad601648148587217a42ec83d9559250a168202cc0d7020653dc429819f074a42c41719086800f000c7e2804f0002020c138807500fa070c0028ef1009a40a40a68103000e3df40538021008642e48a9805908f215ac09688532b62031202cd0b922a6020c0269029029a3f1427883168087319492a85090af9001e041804d2052053403a8005000209c403e81c3005a035402190b90a9e13c4ac49579216a210400382df0b45010e06a802d01060134814814d000209c40e180bd007b123406240038002020c138807903860014ab98edb1efa42e40168edd000641a40269029007e05340818a9310aa214c44395b124b60ecc85a84930fa25cdc85d4003aae64022000c003000241240dc9069009a00f47be9573027100f60009049005a020c85b81b920d201348148103007a214c453814d000601d403e80050086016476e854f09e242f42bc8463149610dc0944043808609c403a807d000a33b492d90bf0912121424390bb216a42e4b9286a30aad00f6026902903862a4a000c153000642dc03c8075000a50547be803d20d200042448485091642ec85a90bf2e6e1a9cb92403da052001401e80832052053413890b31d46055642a8039110e568a0a9c04d023b020c1d4977320d1000e08e800282a3137c85a411d809a0c4a001c003062500f62b585751e3e42ea001c0832052053485b8271038600f47e28151209242cc85e857909fa04c442a885310ce210c45395790006292c7be90a1216a0a341b4811d0d0a42e20a8c03d027305cc102403d810640a40a690b700f201d40e1800503ea42f482485790262215c464803d217204e47be84db0b9e069c7fd8ff91fa504e60d59048807b070c09c95b68003020c0269029029a09c40e181f51f8a42f406a803d09fa000209cd0b709ee42f208ed0bf000a1254248848b217242d485b879f26ee10f40fd4083877a42aa003c079000a4ba403c807d01f22c24850804d2052070c0418103020241247fd81f530663f148598363000d020e0e1804d205201e403e80f9161242841499087044200b40a68271007e04ac42a884f10ce221c1398eff075e0bd47fd83633066048c824801d010642cc41482fd08723f1425890b6809b041c02690b901f2001453d8138816f3fec24184a70942126c85d90b5216e055421c84fd0ae2118c452884b023a0d8c01c405b852642fa02ac0a30f0901360838ffb00aa10948558153009a4124017815f008e001402d821d038607dc85e804f1f8a454c27d93fb1082220c66590bf041a01fc8a88c0109560d8485b85712175016e083804d01e2134202ac04d209242c408381a51ff50136002815f03e649047be8107016d001602680052176055402a8ffa800b013402d906902ae42ac002902902a23fec77883970231016e10b8181209242f42e2862d2172013402d8147000a40a430a8ebd054a15ac8d98587216e13dc3088ae311ae25ac44c95852b165b0c85a42a583024124002902902ba0b6a0c0c04d000a40a40c081b920d258cc0f98ffb02aa42ec2c385830c5a0cdc3649031037241a40268005205258cc7fd8155217618b485c90bd0302161c85b84f703e6160c19b8ade8303001481492a5062501361898005205201340f9951302730b6c824404d827242ec31690b9217a001481482cd0b0e42dc27b84870086160c2d380470c2a06042e290492c660cdc7fd86c9005e454c152805f04e256740264181827242ec316800520520b342c385830ad606048248321066e1b248184337821e011c28c912701d6584c1c643218c5a42e485e90b709ee121c002902902c6185430888d711b2226434295852b163f1485a80eb2c1e4a8cb614181827242ec31690b9217a001481482cd0b0e42dc27b84870b4e15ac0b1817323660c84adb8ae311ae25ac44c958503010c860b98ebc859b001481492a52092015416d4139800a40a409c95131ff50b1e2548b088273166c0d390490272001481481f3254a043c31780f9037a12b47be42a58996135c1a4420d85263bfc8434181ab1604a622890b480ab0c84002c0050625002603881952d7a19dcaba4005801218bc1068ffb02ca001482480092172185485e81ab1efa03c416690b7093a39fc15280550ad604a41639572825341240948fc50c26203c34e8180858f12748d18e7f010e0b1c7a542a581e242e427884fb1f8a021cab9954d2a1e0a945fd91b50882404202ac1dd020656dc46b88d910a222a4421812d00b60154aa885271f8a132cab942cd83ba040c24384f70af256dc46b88d910a222a4342812d1f8a0154ad49572858f10f4251867308fa0b3499c420d800a069c82440c5ab1242d2002c0092172001485a80c51f8a454c10696331ff60cdc0de8f7d2b22) (q (ReplayFast.packedGroup 6 0x24a065c1d11f750316022804703fa011402381c512a1010639584e88033010400c8409032e498200cc0412952208c02280410b2e006402380c50072101426240c581962ad455d80450082165c4d98725131a012400c804700ce257420f80c506b20e9c5a98a9f0ee61f3c1d483b514e62764123860d29a21e6449c88372eba2a5c96395be81970104063c0490fe1010606980c7007626cc0258a17153e1c844118abb0f6e01044ae80cb0071010655d89fb019627641f98041262229cc4bd8a82818f034c0248017002a01140338069023a27ec55a89b3018e263419d8127032225740ba8823018a2a7c09489d9294e2a5c359867f1f6e411a094cab50afe2aea093c11d018e26340698019008e00e420784c4818f047406383b516a5031e03180150572461c4fd83f700ca005c091841700720644063411d81a601940318017002a006402287fb0e0660b409180390322224c8c382b71046031408e8127129626644ff812913c6183c0598a0e8253497439689e109d2130c2ee89ea824f00e41fb8127136226544a289b7068e1ec46fc83d91352267c29c8b56824f0fdc01c812713ba251c62087250f6245bc5af93110c1e271c4e59137137d049e1fb8039068e049c55c895b153a1c943db8b5f26220f645368a7f226e288a093c03900ca018c0338069024e15fc4af4127807201940318045008e049c10e81c4824f0fdc01c8a5f009601143d88e65255e4bec1be411d807201144b2894312da26244b4899107e60d1c39287b11cca4c441ec85fb12fa25cc314897e8237012c02380d7a2065c0c87d406d8c66018c03680d7100e1bac09340ff8092011c3e490c681af019403480d680db018c034806d306a52fc375855081c343a427c90e681af5ec42dd40d380920114bb840cb8092011c3e183bb0651031602580490e524fda05ec60f0c0a37aa05dd07720aa072c87540b9a762486c14687cb0e665bdc9eb8e7b0086158c2d584b2816f4ec490d828d01d204ec3f2863e816b02bc71e84d2815b103c42e935d26120f1488e40838e4a5342040c5e51afd017626186290e5a15bc946405b8e7647a202cc0eb05ad015e3fd87030a9901367a8937b0a560462021d233047500363e7926f04da442c39a9477056211d47358e6702824f02002c19b2139000eab380a322d9000600081b920d2013481490bd03d242ca000c1b920d2013481480032176053c01f8001000a00347fd8165213a0b5c9748f7d01a603ac85c802d1f8a124c02190b1084a42ac02b98330246412401280ff262e2a4c17284f116b6214c85f9609087e04d202bc363070612d2021c1b920d20014000800d1ff60b5c84e8f7d035258e4824400d801a42c402181bb1ef9010e00690b1000206e48348005009a40a40a190ab02022a4c159884e801b06e4834804d205204040178001000a4d9400190bb084a42ac1728a9316a642fc42a884f10a6221c4258eff210e003403981ad005e00040dc9069000a10940268b53000642ec814810121560b9485f8a9310a621544438eff210e00349b28f7d008642e402c80571f8901660dc9069009a40a408090ab21662a4c42988430236001404080d5047255e405a90a109e20bd411292f51d8a1d24336977508da537a02bc001037241a40028425009a48d49b2800321763bc4065850d0a0e142c2c882d10452533447e4043800206e48348425009a42ac814810121662a4c42a88871dfe421c4298843112a000c85d82e5217e00bc0a7803f1de2124c070925b087e08940218fc50346412436487510e760bd4186842107a20654261853f05a219448d240438102555405a90b705ea0c02006c843000206e48348005246a4d940269029000642ec0a7803f25d20874aa590b901a603ac7be84931f8a496c0409555016a10fc85b82f5044a0c02003ce7f0ce9000e0dc906902da0004002821d01e23df40d581bd05e24122000c313217a013481480010386000c85d816d000e412408180431f8a0114075800d1cfe01fc85c90b7094615e485a8961113a215c0994043800e01340568204800f09040fa8fc5000e42e427d9153000642ec02690290002070c0a4810116ba42dc025849d2b3a3df49fc9578800f42cc0fa8fc5000642ec0b6804d2052000407c84a71cfe2d8c03f90b721420c3c2bc82fd23c22692001c0050386013481480032092001c85c80f90ae6083c081836d10ae22ec0a780010c2e010a003c5730c3a2232001c04d205215cc2cd81c303ea3f14001805700ba001c03d816502d63fec855843f120e26ec1428b2710a642dc85f822510860c0433782f5044e11fc27880b8800f58cc0034003809a40a42b98003215605ac003983306fe556c26040438b36066c2d080e9090601fa003d0b303ea3f1402690290ae6166c0008ffb020202ec85c80f9016e01fc5b180e921420c3c17e89a480070134814814f038605540984001838609c404183a9000242ec0ad8003023a013481490bd0ae6061c174805a8007000c7859048800301e403e80050b7e000c82480832a6a3fec0009029020209c40e180588003000400285871e3d000e00180830386001400381b920d20134814814d0206010c0cd856b025a215c45d80bd217622342d090b9091e054205ec1b920d2013400280430336001c0b980bd0001010e0dc9069009a001c0b980010086) (ReplayFast.packedGroup 6 0x56407801515da00e48d8840b1aea0a2c2f28094802b0abc89881890126005411f8d70802b0abc89881c3063235bc3db871d29522dbc0c480931aea1bf49a38c390f3a499cb24912307de294ca64892d1256183ca9e883711ea237446d8d270f9e3cdc39d8d6d1d1635cc00a806710b5095e2f989ab27d249b2123d4a916dd06c620281b1076a09ec0ae94e0847335d411c8d710e2e1bbc1238c390f3a095c3b48aec84af00e4123c3d10c2a09043158aec84830f440e1841d02ea065482a4239847208febe889fc847335d45e8841b0e4a08e4576823f048230e467791d5127a1174a688d7302e2356a120cd75076a2f4411f823915da1c944bb8b6f0b26529c0c28d6d10ca1bd43b4423f85421c9420d8d7104771bbc1fd89308473085c1508725083608e46b886ef12c624c461c83ef298d08e620d823d1ae611744bb893516de1b042e98c38831711dc02580b70b21054e08e8d7481df3f542e540b98e521a64131937280ab1e643d896b4809711dc05c40278dba1b540778512800f57243f883c10f860d64a548801000e009c0258433051208e43f695e52bee025c3a98f0304da26ba025c0f902be0b1c63584a70c5a0152013c0070fe20f04a549123085a57dc144804a800f009c003821b15c903ce2308926800f054cae480270fe20f043e183591002001c93382610315001ea5487f1078257240a9802702be00ec1ac974f085a001c03e828d18d6028c95285b7245a462410b86e72bae03ca003c1532b92009c0af87f107821f0c1ac8801047648b48e386dd04de06a40038c6a84771f0c0c5ca7b254a018c48987ed0fd23c0c12c875882a7009c036c18515c9009eae487f107821f0c01d842f08660a2411d802718d6028c0368ba30682018c73f8a1704de04448e3818b01b901b631a806c81e7512c4fe406d878210bc0138c6b01461fc421982892b9200eca54916d0686499caa7968b214a066a013c23b0fe20f042198289085e57241ac880101e6028c25585210a460514036890902a61a3c13780270ad1054e1e0842f086608ec07984ab2b92200429180a3028a0d6429089090fe20a24a548b9b007626f427789fc81e70f0421987f1295208ec0a98289007618e407981d30686499c867907b09de4af2079c3c1086657249d2917101e615820a9c34102a508ee3f883c108660a2421795c90f8600ec1ac94a900f601ccc23816315321fb431c87a304760bbc5d195d90e960f8c53b853d20f64af211dc289068609b4358423982c6055a025cc6b0782129c025842e846f5a44aa78567281104ce766823e816b04cc9bd4011802202d2006c011001908a6008829480af004402b41b1802206c2113c0110c4d088600883be841f0044155420d802219020fec0110cd107ee00884b883a3004436141cb802239620dcc011079506b600888ea8353004411b41a380223ac20cfc01104ad065e00892da832700445db418780221f920c2c0111edd06060088fc082ef004443e415b80224dd20abc0111535055600889c882a70044741415180221ae209cc0110ebd04b600895ce8253004422641278022396a08dc0111c9903d600880f481ff00442a240e98022390a069c0111c71031e008954a818b00447194097802238b203fc0111c5101b60088e1e80d30044705406780221112032c0111bad018e0088aa0809700445a54049802223ba023c0111b7101160088cbc8053004404b401b802200a200cc01100fd005e0088bcc802b1c5434082c3297a1d02008c019008a012c0088519070200545998a1a802b011402580110a32005400d894d1456011402580110a320e0400b81392f0a046a00cc0150032254200dc0110259006607f803880230064032806300ce01a400d80490aaa13fc008821d2c465364023908a8023004400c804909fe1c3c00d898b002a5a34074895901f62022024c01100da006c31680e8803700544a88011003200e400d947909fd006e01c86152bb601c2008c01b0022005e10b968c8023295c00b89ed0bca004200bc017002a101401c80930bca257200bc01900c601a42aa8047002e4342023c06500c6012c022821d008e00e200bc0650096005c0228123008f58049a3401b92a2005600a801b0096011c2c88a2e8037006ca19804b008e00542c88a2f0c1a297a00dc11b002b006c03480650092588c2dd801703860054a6b80c703210126a19804b002a070c00d806300ca011c02280170326071410e866b0c5a01241be8a2b0c0a2a1a024c4e100c6070c0328045002a005c0c9804b00ce01a435e80490a52415c82c8fb51126099a024c04b008a05dc0d38a271439006e094806500c6070c10e862d00920054053801b00d211444c340498386011c02281cd00ca018c0258045043a18b428c8b3314010066093804903e200642f38a088093054c0a880c50092034c093804b008a4abc1ea815726ae267c0aa89a482af01240a981510096049c02292af07aa03144a9894d02ab046cab78b3282a7208c52f4151824e03140258045008e1644957862d16662862024c1270c2a208c00c8803009601248f08094826704641c540c5802a005c06281332d1a064a099c0190bca179c0a88093026628220a8c0190bce12f4504413989da024a099c06500d24a742a181f12d5104b60258045166504a602280470399049e00c811d8bca))))) (q (q (q (ReplayFast.packedGroup 6 0xec67396370076339c02a8bbb00961c5c04d936d26fa31e466c80b315b61074c2b80c1126a2d54416870d2726337a059c615101e025204dcc270136012c01d8ce70dde01545dd8717000e31e4324841d0f6e1ee405c8ce1001a336202ac0b30cf6015467280e52c56337a072c04b01ca339c3778105184e258c63c963d02e9041602580e519ce1bbcbb3899d18f1015602580e519ce02cc33d868719be015442e8b5512ee5d9c63c4055809603946738c2700aa100436640e58166012c38b803b19ca1ec43438cdf01ca4bbc08e8c7881cb02cc025803b19ca1a1c9cb8cde8167012c38b80b301ca31e420d81050822103c67380c116a90416059835101ca31e4150841b00961cf40828ce7007633943d888a1127224dc46e882b16aa529c66f9643112d0416025871704750396bb380b380aa309c02580b318f20394672803b2562339a072c04b00aa02cc63c87170f62047205cc04b12062404360911319ce228401d8ce48167012ca548b550de60c7443a91d104a21ec43f88ce480ab107c04d404b99c6012cc16809b006b338c07281c319c6012c3818035083e10745dd86c518f100d6025803b19ca338cc168c27006a338402a8c790172337c33f80b31be62eec4fc8b5481734cb402540b399c6012cc168c2700aa31e41a3803519c21c7401d8ce50f661e6431e8a03140e19fc6f98b55067602cc2fd82572c5e4fb49928e3704aa041421d817b02fa1572059cce3009660b46138347006a338401d8ce50f66024cbf197a7199101560258ce3305a309c97794a92262337c5aa8e510d95012e0258bbb02723394673811b19d200d467087b30166133449a882d083e1c843ca8ce300aa309c2e980b880ab192402a817518f102ce08d8ce900962eec56d80b3083612dc63c40b399c600d467080b300962eec08d8ce9027233946738adb0e42054c19d8b5512ee015463c9767184d054e21591e68097012c9798ce88097339c09c8ce50f2a00d467087b319c602cc38e815318f2012c10b92152fda089c1f783b50e021c1c33c8c2719be0dc45aa404b95b610740588f130095054e09c8ce519ce00d46708ce326da52a46138b55226a00e449686c5106e1c04bae8cde8273059c0598ce3027208f456d413999c606240598ce302e233640c28ce7006a338420e860d1da224d44458f35132e2eea08dc82319c502e65aa84030bfd02ceb1b8ce680970cb45aa403599c6046c04d813919d200d4be58c27033e024c0258bbb017208a4341854b03262e8a025c15319ca1ec4be5856b0f321ca4330817719be074433d8699045202cc664804b0a7218da059c41f0e4a183c05993ad127220dc45893af16aa59b428e88b30a061afc176864a83a3054c67287b1276207ba0bbc15319ca1ec40bb868d03dd067e0a98ce5027233a43d88035184e07445dd819f19be1a3441381ef83de33220e8c6150442070c3818ce70a8e0c6463c419f827233a42fd8615274e24e441b9119006a309c38198230cf64ebc4498b54827300d43e5881e806b00d4072c82319d1026e01c8ada806b054c672803519ce33643da8c2701ca024c04d8b5529525d5463c910f1775026e3cc86fd07fe44d44b7892b0e4a236c04d8bba81cb309c394819f199214e4b36949701ca2d5466f9135125a20dc9d7867b093e04e20cfc15319ca1e6439486090e4647f449c8935106e20b489a8b5506762b4cbba867b19be597487f83672581039610c814700f201ec30a815319ca309c3948a03140e59b4a4b8b5519be093c22c9135046a24b449290972132419c41b9113091a03949d791fd0d12017a01accd9184e054c39487030072080c4498b5503a200d4a4b87550636337c33d8955033d074656d853919921c8c5af819fa4ae31e2037c06f0e52067c03a81d080df1ca42a4806e8407336467280930b6a080a08dcce3023660b4673411b82360f1c08d8adb041e31e411f8ce90b0202dc1fd911e847f207408d420f82361f2c05783530aa60c2a08dc82319d208e4057811b15ba31e43e683b5069e5de466f826d0dea2eec4ab83ef13c9046e3e68cd9104633a456d860d02a6339411c87ff0f6a1e540578729069e337c37a8ad9076a06c42b3856518f2107440b8935111620b41eb880516aa0fbc51e833b041e5d7c08d85b88473177c05b415382a6062695c8ce882eb52a45aa415382a6059e0038c7882a7260c67387290d2a2b4c5aa83f9142e562432b8cdf0dea255c9568bba823b309c1a383f300725e1c56d40b7816e35d408e8153016e005411c8c92816f02dc0b38189002a324c1b1803915da06540ba92f31f562f420c4cd77002a324c0c4803904822bb20c4c411016d059e2088c38816f02dc0a9d4331aed02de05b8015192608e40a940b7802a324c01d917d299635cc6b68d710d0e5efc61c889316de0ae41b183f1046a2bfa033c355035a2e5a00ad767002a35dc033925e802b00e45768c39002a2f44392841f031200ec6ba84010f3a52a45b786fd2c964cf4307953d0f6e037469381710b5235bc74580b702cd062601c8aed002a2f4420f8725187235cc0c48d7500aa091a0c4c01517a21c9401c8aed083e35cc3d891f1127220dc61c92ef1ada06246b88a3f048d0626a658067880a30e42048d75002a2f44a198d770e4a101c5b7803915da107c02a80071ae5005600a92f31aed) (ReplayFast.packedGroup 6 0xbd434a80d9007a060454540d9879202bc29587c306a201341098642816b0d4405a404d8f86013202ec7ff00b9035601c83c281a71dec0bd40298052034a04ece930419025e01c834c804f1b9401340858f1e072a034c42d005e10ba029c7c314cd01265a8859c807b1f0cb168a67078200bc2178007067600ec20b402f8852109c017803d24f244ec273403d81ee00bc0af821d0072109c21490388067055404b862e805f00cc0298427007a00bc19d808527b100be2148427042e0864017803300a601a4024803d013a0364a1980f706860b8496e800501b6035493c40dba776309406d82eb1e2604042878214820341540d2900481b74eec60f95230efa1e043e6839b26f209bcb3d86ad042a48440ec9147159a2b541a682a320c5036696e839d01ab13d409240b98ee6252204ec05300660864213807d066a3fdc042d1fb00bd01a60178429030a05d43e183e92e9e0a5c95b940280a700bc10c8217084e10a4906835907ce014c1f4974f02720272029c42722661b541ac83e707ca00bc10c821708520cfc03780532eb60e7a01ec03d067600cc21394cb00bf08440024053a6621f34b40403d806600bc2138429007a44ec44987730ef65d3c1cf403d84324b7410b803c8093086401992dd005e085c2138429051e01247b982d92952014c01ed43300d2001401e805e80d300141ba805f9f1e06ec8024053a76e45f43bd8b94809300cc0178219042e109c21487cf0f9a3b141ce9331298a008cb1082d9037d00fe0f08fd0807b30941a683de806700bc10b8427085213044f2827b01721f34762402f884e00141958033084e00bc8d8803d07ee100c64f403da2920fec5a2402f80660cac1978219084e10a48be802e80670864213803325ba0cac8fd93d9030500ce19584270066448c1084033884e0012017c2490242008c43f81d080431f0405187e8802f12ac5844005800a005c86e861721bd001600b81070d4a005c86e8107205a00148008101004253f40178fcd03ca434a017c1c3000a3c3429681828043005c86e8107205a001480081010292124c2478497036e436486a90e121a206b4097884f1096008495990a2804319540c14017802e041c81680051e1a437c010973103ba41442d281828043008486f862d21b205b430a8107205a00148008149005e00fc7868125030603c42d2959122c63f3426582b901b62d7427d90d7093a39fc03482710002017c191849505f2438414690a6804300148008107205a00840e1803906c605fa010c01702da00149208182802f4344002c1890342041c816800503b6434a002c107205a040c0c4800521b203e400b8021094e051c0954021820e40b486e86a506d9005e42a8887004243740c4800521b203e40b284a7003209c4083902d028e0434ab787d1002e0ecc8604021909e00847e6803321aa123c01e8107205a18541f590de807b218c00290d91e1a06ac7c4954d2ae600f426581b121ad00ce00290d90352080a010c107205a040c0c4800521b203e40b280850066014c06a80d91f1242c404b804921aa128426f95a500324f6414f802110ba114a024c00521b206240b2809721c22154443884f020e40b409a90a70326435c24d80492c1a43020c9c663032504d60c4800521b203e40b28107205a00fc7868d150512126c86b8439032620a4330821f04de0c24181851b0b5900ce0428107205a053c4298843109e040c0c4800521b203e40b2803f1e920bd409a90b1012e43849e4908f051e0064250849b21aa435c0198439032609e44148661214e087c1374135820e40b40a788430312001486c80f902ca00fcaa990a7058e438424b8283279254b409a908f21aa206c7c4400583de414400281f321bd080e0d58f8883e717142cc85cd016d00160028f8903de06ac82840058a3a0eac0868189000a147431741efac6606220d0d63320a104360c48f0d28a2043404d9502831341cc78690df03121854310861f21b243742538594831306240b481a120e50626319809282e7129c9aa4107aa264344083817320a207ccb19810f03dd05ce08390df02e646cc0c44107a54a041c09241ef830603c42564147828e053400c83bd218106860d0941d20a107461ab8388836f122424790d7087a43520d8c439090a112a0d4c4df2ae5064eaa291bf0325067e45e8868832715d480c41898b8a02da0bec3072c0505ee3c183790be105de9b684050362232c13d8ec5017105d619c833500c618cc19c833500c631ac1e087c30fd20cac10b82190352300493c95e306b905c62b3801a82cf1bb44fb40c1883a03020a9d3df2a0618e209cd331073d0476473984a81a7063c069411b836e07ac534410585aa512a072d2a5074102ce2fd932e81630d44057815d2b1a172204dc7cf0bad01c605b819502f2413a02ac055286633a202ac0551776026c059936d01622b6c1e38cd900e2185487e85f3309902c602a8bbb01363394059936d18f2012c0e1841d114224e447a80b119ce104413d80b904a209b4b778ce081730ed4bbc839d0f9e0572058c09b19ca012c02a8bbb01664db463c841d114224dc46d83510f621c5c39e86ef0f2a02c4366966916aa0fbc05689f719bd02ce04d8ce50f6201545dd804b0e2e309c01c811d18f20abc899831922620fbc6708ce70bbe15dc3408cf1016e336433382768137)) (q (ReplayFast.packedGroup 6 0x460c09580332faa1eb40fd854b0b56065a069c3bb003d033e4009411019e4c349a8826b0ac201cc069922c828f0f0493c98488217054ca2880af0215011e0238feb037a3d920a1ce9f035638fa09fc00f21ed04e600781391bfa17d46e44139801e17ec3068db4826b003c273412f8c3e06ba096c5f9162900ce31a862f1faa473c0b68032825746cc083c115020d04a607a89a10b9502f609480bd1a8e180c6ac4129961e18045914123876a01a208ac78f06b6045409341218242352c83f412183d2075c8124111a30644a42af97c70b225784317410d87da024a083c7cf0aa5040e2c1809a8203007c03440efa0fe4f647cd40e7a112426c3e9909e81c300e41da8039207200e410b847281b700bc00040d9811e228c2c840c7876e0ee400c401f82d6007a044d62309861ffc38594d726962cb44b5852f09d6460c0448117089e149409495c1055a548a045cf5706d63dda043c35b2ed501c65b58cd6808f06ac0d38f5680771f3c9f583a0803f00e400f803b22c656441de80c72482011c38994a9163a18ba023c01f007200ec9209591077a03fa01dc01f30660d7a00fc03901b603c400f81ad02b600ec0439573202e3d2a01dc0db01e2007c0ad81ad084a00bc01d8047222e57f4b4e93d8808f00e40178071061e036c0788047084a410c04580d880e300ec06d80f1003e0b141de81ad008e1094821802f04462acc06c8039042257f4a17938f0a2a0d94038819c8077036c00f83bd018e109401782d301c2538c1c882250ca60b9c3489683062a1b6401d812481c3036c0788047084a410c0179433000a0c3c01c808b86ca0bdc18f401f808e036c00f83bd084a00e40a1802f01161094078904301c1039618796170621011e1de842522fa011a070c0052836307c7f081a512e1022e07880ff014e00740918124803f00e406d8143084a00bc00f875d2f9a03a49ec82912815007e06d802f01e2109414c81ad032e056c7ea801e808f036c078842523f6022c7a680a6803f03c47a58047003e4f64125940a8117109401787fb01b647ec9ec808b014d036ea0d8425037d0366212800481870654364808f224e045c0c840b5a60e485c6cb409980da4aea048caa508c9015e07c92c4808f5a74096404181320ccc1a080c30082580c06491cb003e00740488ec72dd2015c2ea40418186208c04c8041016a036419f8341005e036c0b48599008e39fc0ab84ab0a32473c2e582bd1fc61dd434d40db8082036a061c04101b20cfc1a0802f0c6a56bc2b04099805e01042b080d92a6a00bc01c982d0082036419f856102d21664023815709562e448e785d10c6a1752020c33b005e5814aa6820106820cec9a6969f230e12fc382804101b2030cb02802f0b9e02648cb97c9057901063fe8040818705a47e940b581b20cec19f802f018605a40238157094612ac8e780b511c65a7a05ac0d9005e0cec05a80c281b700bc2b040d9805e18cc066d06f012502d6a9a826a8157580c4dc407f85920e3c5914079a0c2069c80a407181c23f42037d6c308a21284317406d8bce0152026c0e701be3e5a022c219043600bc0cb875c80770e541c29312801f003c02a97ad001e015438788070ee620341f794bf2f7e00e4996880b016e06540bc88930076416c7f585d9005e10940de8093000201c47b284a52b1e007c126904106d6305456582cb223e4604622403baf7e202c4498039032a540c17d846a801f224c26597bf001e081c01d800f040e1584007820708d65efca7d403ba90a04fa007c5dd09965efc05b800f08120114a4294fb0305003e01d97bf007250cc036932d0cba01342cd806f001e2dcc5a28ac10d6e2dd2007c7b10072003c03c807f083a30543508c9a80ff2bd43508aca80f3325c20e8af0801f003c61e8c972eee361a007c373187e003c64d406f807232745bb8c4115ee0e1c6c4404d89964cb4bdf80390bba02dc9cf8457009a540c03784d9037a401a037c5e30126013410c821b2f7e132c9ec932d0bba02dc01d94330cba01b497d89210c5e0fbc212806f224e44a43c7878101c901bebdf80390aa2126c23085912ce63a6403c404daf7e00e499685dd016e4e7c2f180930996013431c406d8076177426597bf00724cb4381925700da02dc9cf845700de41e203cc0391922349461b8e9b15d501bebdf94cb24ae4cb4265803b0e0601b4a4c87790072178c04985dd016e01749cf845700f2109410c806f00fe578497d846124f101fe38185e32932024cbdf932d0076495c265806d0ef200e42ee80b700ba4e7c22b862f00f3177405b84cb20f200bcab280ee80eb03342e5406dac3a5a7c05597470eba01dc03a82dc809b5874a739078807b013401e8007078200ec0368417086a0614273406d80fe02d403c806d17a501fe0c2807e809b02d405794ad009902d6295962d000e0f043e1803b01b201a420b93c302323dea036c03b000e036c03c80b5082e01b2071c32521e6121487c40db80764a5202fc41700bd01361a8804d1d8a269a06cc52b1c9e3cd40c0832c80f301b41e0803d05ea1c1c8e1807900fe061406c864717aa068a06cd24902be1f0c088821d004203c411580b880ff00f45454079878200f401d807d00ea01e4355807f2faa4cdc05185b703e2038a036c3c1007a01b421a40b58a560f2406c87c30169036605788c50ab2) (q (ReplayFast.packedGroup 6 0x6aa042d503024901be3ae87ed0169017e0fc814280431f0c05c839d0042084a012d43300de017c0498085006617a4b74809300be01bc012802f01310216037805f004a024c01780850133553c837408582ba00bc8cb4025805e0484037805f08460e7404c902520da41fc012814d0066130c2788085306e05f47b68fbf2af22104428952502623fcc2b9953520f902162e880852b95026601784230126028482d839d051241bc0b48098814300bc04980a12a6a41ba050c02f012601bcc1b80a700be29a42f4842300be16d408a94cc80df01bc050802f059e07fa053c29b025e29a2050c05f012600bc8378173060901be0378092813341bc0ab830480bf024c02f804100de03ec134406f805e41ba02fc05f0abe108c03085d1037213240e0406180be108c93c810680bf024c3e7813b02824a7401784c9098e006c837830504be055a02bc04508ce002405180ec808f076c81a4045801216d402280e128e600e2022c00927b900ce0968fda802f43ac7ee81e52069002610b862d005e05b4004818500662f5402285bb0292056427989f311c6504410684431665002600b8217043618b430a804700ae017c9cf8061018619dc0048099282a01bc03689871666068204cd34b022e064410a8f60811b01b404c81ca80c3535c046405f832a50cc0538078808f005c10b821b0c5a00bc2d485a70452017c0638195040204fc08c806121da0494023807902b6041405080e5241e03240f1809b83d63ee2030c0610135031eb1191b302564a74a0a8f7102d5017e00b80c70b02017a063c5a70452005c10b821b0c5a01840ca82010232031c04dc09b0279031e00b805f0b4e08a410d862d005e031c1a88f28823302dc00ec5df02f5005e0c185a7045200bca548801043618b4030816d06b21f3c08c825f073e0e8400e80170b06049c3ae81d1018f031c90141d1802a05ea0c1d4a904360d64332806100ae00bca1983d1042e086c316816d008e4a941ce801723c61d74901809081a70a4c11640c7a19e43b2030c0d30436085c212801f078a031c0b885a70946015c0c194a9268e0f9413f8060830704940c182152b22065408b934a8353088c0d440f983d2485a069c16d078216fc91a846701a616d207bc0f901ee03ac1a5404b8bbe012a0e3c9a10a8101262af862900ba44dc3e7808f0e0205ac024404b8096132c107404b816e1cf40e3805d0e0a012a0e3c05515be150c382971b2822588cbcb9339166506c6034801f0861067e2e0813e82cb160409f41218242193a0a1c08f246100562ef8014826f185401c858101290476145809480a70f0403481a5278624fc02985b10b661a9c11481fc81831b0449a83f527fa49c48974081a9522ddca1980810c2a052c57b80c1063a000401780ab01750206a19811d010206ba08ec0c10e360c74a1982b90de60474112813712ae106c0a1886b12025f0c3a381f10a3a05946bf8001005e2a120b2c61502962bdc4e9911f1aca588c0f041378572047411280c10e3650cc37981ef010218540a58af7083e177c0b28caf1882160409b82f32679052e2338094823b0304bb38c4107fa00e457b841f02ca04746b290eb0c0e052a0b2c29d0e360c7437991350f3a58f449681ed2e76470446e823104661edc17f882b0e8e1a2c0cf825a82970ae40f089272c4652148ae81f0823b00e457b841f0c1a43aa060d43301822ecc0a589252226303c38b81b1023a05542ef8bf12c465d2208ec28b1aca266c04a40c1a866303c38b81b101822bdc2338095023a35920a5c9a30361050e150841b0e4a2052085c4330fda1fa4254927a81e343147e481e520550096160907e803b009400e81412631015e02b80f101f201dc0b2916d0b7616643e196330b9a042c6838200827b5144a81814b03a1015e02b8069076a007a02bd63300ae03841028057007216640fb81f5027a3bac0cd85cd081e49f47ce85bd0da217b209ec6150279029e11c807e80af58cc0ae85990b9a015c0ec813e80af4a1c2cc85cd00ae0594a2895030402007420790172ea23f4cae9896a8137540c2cc80a70286026a053c2272a06104c0579451004a05942d3801923660804a8980a71fa61c4c11595172432071a115d1b3040218b43e7918e844f119c16b40a786f6007a046c04720b603c4053808d0b9e08020c5d513008d032e0f380ca8087062c0214171895605bc00c40118ffe05c4008410d80aa2b7c9218af4801f003c08640bd801e02f203fc00f00fd056600781588133003c04c405f801e017a06ac00f01a90896007836e8447003c13e4095801e0252110c00f0799087e0079292843b003c1ef4211801e4a520d9c00f0365083e007914e841b003c9024207801e357a101c00f1d91037600780dc8403003c4fe41fb801e37c20f9c00f174107c60078d1e83df003c66141e1801e379a0e5c00f1b4106fe0078af8837b003c62f41bb801e37d20dbc00f1c2506c60078c0c835f003c70d41ad801e30420d5c00f1b9106a60078d58834f003c5d241a5801e105a0d1c00f167906860078cd4833b003c6164197801e345a0c9c00f16d106260078b928303003c5cc417f801e34420bdc00f1b3105e60078d6682eb003c5bc416b801e1eb205dc0bb0b12075c0f1903e82b705b400b415582a6268c4929113158a615c5e74153801e2f720a4c00f253a) (ReplayFast.packedGroup 6 0xacb749127010e159c002819108be1d32015c737026d0076082802b0186042cb748029026e017436a80cb003a18c43a880f7005e03042c59692803b00a40858137003a00ac061867302da18d2014d24b005204dc0054029806e02bc01488c4806f001c0024029808e16c42d9806d000a00dc01f9183005100de01b863480db011ca9a80370c6a011c06291270f1e3ca2023c0370c6500fe29d81871612034a01bc007000a492c2c0813700164a94a394033832a00ca016c1950015006607280e10031008e91686d50dba0abc2fb400b8046003400581e303ba00dc016852d205e544c80f402d8046003400581e3007d002e01680372a26002c29686bc8017008c005800c805b008c006804721d5009e0d482230131008e01b8033004600340048219043600bc03781d90a5a009c0028363076a0e7404d9045203a41745188f632096053c01680df07625d5c036905e8137223c82a406f80de003482a809b20c101be01b852d031500de79d8fed001900ce0068e95001a072401995131fca0032019c52d0ac1008e01180dc804f2004006920124ce1b5436e806f0bee0762011c00d026a3f9401181350ba2159c2af96910199008e09a800d1fca008c49380048047028c08995131482008c26184c90db61b9c0dc800d002200dc1cd80332d12034401381c88147544c49380050b020514a628073054e158204ec00727860012048c15f1e09009e006800b254a4182001d52302c64c7c9df930d021e45ac3a896030b0e009cc288163277e161c37181030b064cc48999171000644cc0518531008605ac04e811713cd009e36e86e726a2009c2884021804202447d481d5204102de101841f017102b68ca9833086500d60068633046e1cc401a408d881e023204bc97920450236203800480eb0ed4012406f9fca07fc006406d89062c22024cfe10181004e80d806f03d202fa002c049026a012404b8057034a00bc0029833003e00e43ab8195043602b405b811100264e3c36d8074802750cc0ca80c9097a0a9c03680130986023410e910081ab01b404680d702f1032603a8194817f3a0406040b7a54a043c2af8126812f0404024408593720032024c0490ac253ec0024079823647b2025c08f261a03b40644049807200145a8852d001a13d40e640218122075c0f58fa6800b00140108039001a012429681c522e2416a024ce9500190086002846a801743ac0ef8fdc800b04d400280090c5e03ac01c9223001a540c100852f2822083402486bc800b008400580570009002e025800b0269012e01c800d22e20762005c00b0072003431782010a5e083403c80498c0a02da005c0390ffe5ba42e691b30b9e535c3c081352a061b4c37386db104a18bc005808d0d79008601c800d00920fbc1358f91099e0082024c3ef0109008629691710389004e03681ca801f069c18e81ac801b50cc0258afb001a04fc09d800e801b008457b8049033e2b7c38b87b1037e1bbc3ca8acb016e02fc67886cd002624b430488f511ba2bac154962315e604340068ac512820c7404b40bf959606fc06a83f515a1025e56894a9158101260108af700922bea025c00f009606fa024c00f037e01241f7804b0f6206fc3ca800f02ca004c09f820f0112186a024c00f037e012c0bb8ad1098208bc1a881bf02ca2bac0248af1294e2b044bb83f9158a1a4c09e40498dde1ec43ca87f30c76059c34380bf0d8e493c44b965d0ada24ac472883b07a64a5a010c13f001e00f402487ff037e001c57d802107de111c04b4021801e06fc01e8021000e1bbc568895702a904f622f8af281ab52a406a413b8112083a053c781224d005639e801480431cf401040498e7a029a00ec0490039012e025801c814b029400e40f781ee0072086c73d021904ce0a4801c80cf019c00e40b58e7a02d201ec03d0039020e041801c80bb017400e4131a48e007204ec09d00390106020801c825f1cf415d412d8e7a090a095c597003904a62f0801c824b061400e402b8056007208cc7870039045e39e86b4822b1cf412e410b90460072083c73d29b90416314801c81d303a400e40f38e7a50e2076c9e90039039634c801c81c31a5c00e40cb8e020072063c73d0d59030e29c801c81831d7400e4055816e01542ed8174802b03040a983d1002a588c03640c18182055400e40c1a8662f7a05cc211012502b60fa80c2814b02940e3409183d2032a043d68b0251005600a8bf681070104be64065853205c2029d68b01e500d60e18622803b007402980b708ce2bd40bd96230bce00d2029c0b702f6019405c80531b2e50cc041808715ea358c6cd8bd91936107430693c5018224d461f907106a2117c5ba8d8f015a103c38f8d86810f020ca1980531b2e0f4405094a9012205ec6cd8bd9187e2dd418c84010dfa48a46c74083a86605ec0298d9715ea358c6cd841f0f6a1834b9e89351116020c64d80a1295230fcb258b748107265c0bd405382f6001c57a8d6319364e046cd841d00422f647ff80828043001c1e087c30ffe00840438009043600bc63587e9028e57940298a2d254a17441538dec8173087c049406580c6087c0cd40638c2a50cc04a4021878201a43e1843300420cbc198826d00ca018c0854089811204ca053c5a930921e8c1e0825318d6353c12c940281432b740bb402580d2009421940998c16)))) (q (q (ReplayFast.packedGroup 5 0x341ac815f254a4cc4008839f1afe163c12885fb18cd00060098029295250cc0e1800b001e580c000400f838650cc4dc802f00030004007841f0029004e3e880292952070c157936d0022002c0c7818d002626e400b804f003e00bc9b2923522c660cc9528a7b1c82057c8d7806923d217f4b4280fb022e02d40298f730036230c02480e703d609d421b8d1303323f5c035873e802750cc01487d10022070c005936d055e1ffc2968025003e00bc3648059012203ac94396930026036409c91e2802711240968012804b070c3ff852d0022002c9b682af004a04848ca8161072629a4779831900c244a40eb96930002186408b918c805300a4a198011040500a620f815300820abc09894a926da538c12881c30ffe04ac29682af02520c6405280cb002200c4014819d0bc606f2018c18903022dcc2fd8468805300c411a80290376065c2fd933a806305fc04f81fb041217ec0774029864e5d82013c08b1f01007602084328023009c0208011024a04cc008821700164a9400e86c90055009e0088029004e011404e402b801a005e00b8faf1fa2079c8174027804e00141b180110052018c00596bd254a0074364800d00565644ae183b50f9a0e742408a152c663b4c06d828701e208a414081b509060ebc4428f111f1e3d1c0f28f5a805700149a587812b85009e008802900c6002c9528359004e4d2c3c080a1003e0e82013c02900c605dc0148063001650cc00892a5003a086c02280272bfe126c06a4027802200a4031800b254a007436494a9005e0114a19801f29c200ac50a916330660e74a71803106b20e843d78e0324f2086c10c8207001a2ccc00080f10442013414081b50026074c09780e30cbe4b94a9f8051036639dc0458027002a01c420f933c80570044014800b254a003400e9443002500a600885810abe1f3cb11800504ee0d6401494a902d6002400f83dd073e5624a71812d0cb61b4c2e540298b0200da008c0110b020014b45800b031e588ca5480a9001a1f3c105801d010e033c03c4011a866018c0088029003a002c97e86190c6200f43984011826e0074014800b0c3218c497e8073011e4bfca08802b0eae5af4c2880050022042491089e6805704dc005801d0052021c9864029a86604dc00681cd00c6002caa78632803b0074053805c803b00ac00e9129007e00a401a821b2dd24a94017875101120034261858d131e4b24399806d020e031c023406d815e007c93c405da25200ac01f8029006a086426195d5030e449c3c79700807f1cec894802b001a0074b7484c3007e01dc03d807d0a6a5bf49648c01277e18c40178047a03603e4740403f8e76) (q (ReplayFast.packedGroup 4 0x2c006800104321d4401493bf002d00a60008027004a08640058029021e46bc202801f07c20e7c00c80112d0e3ab404182008053009c202801f001200ea013c04100d210c40d88067268d009630a94330239006630a9433004a006401c81510129006601280190002009c9b8821b1519009e042800d1002086400f81510162005a012c019002210142128039001a002c4dc800d084a017c090402180f2003200cc021008210cc10c821b0032030408c80e8804301a420280390016003400080130ea2005c034808d080a00e4005800100261d4410c83e100224a94998839f0086099406d822908de006c010805501fe2cca010c1930bbe2d9a00dc31d0029004e00680ab0865003e0c581d880030004043823880034db4a1994a924ce00e4000800f005e007cc1991630026017c0af9331140a016c7b980bd1a9a39dc0d14013a8664db401c835924ce007c1d087cf00fe52a48b1983323c5003e9b6926729f652a493380010ac24db401c800d2a9a3ba4010936d0072025c0064001a6da00e40068001001e50cc9b68007035e004401c800d016635fa007d36d0072003400080f50632448c93394a92866001c0d781f3036e001c62080572952458cc19801f0072003406d800f073a49e412894e304ee009c6b282bf0c1a426c1229026801f) (ReplayFast.packedGroup 3 0x70c001800700223ba2003d513000247b2001c00329520004a89969523d9000e0008a850125000625b800d00060004a1980b680070004a19801100320094006801700060864004800b2d0e1d44a548013080a0f84212811f0042043c8d78007073e3b1475680db0102006c98380e703d60054a72841f167d008600180250002002c3a8802a802700bcbb381b0800718cc012800b002e0064000800301e6004a001c00d137200348b580032c063e840e7901a802f009400c80010082002c013808d080a02b400b84330c6600a4060969522d60082014c16f00160034008829900ca511c074804b039a3ba407e4017804a))) (q (ReplayFast.packedGroup 2 0xb2004c4730007023401c80030349001e002803900070034000c00124020ad41ac94a90176070c40080232b1e003a000c003038605dc003801f232a070c00088010c8a0732003c00329520e74003801d039a04542194007838605dcc1994a922c6000437f4003838605dca5480010006458cc1986fe8007) (q (ReplayFast.packedGroup 1 0x1d401c40018012000ca19800d0016000400281950b02024c104907f0bca04e2004c00328661854008814b001a00040194003800610140048011042e) (ReplayFast.packedGroup 0 0xe048c00180090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34696 : (runProg 6 (evenMask 217) (s34696,get4 s34696 0) p34696).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h42 h46 h64 h78 h91 h95 h96 h106 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34696 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R u121 (R u117 Z3149 117) 121),(R (R Z7136 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R (R Z755 u95 95) u111 111),Z4472,(R (R Z755 u95 95) u111 111),(R (R Z755 u95 95) u111 111)⟩,⟨(R u14 Z1519 14),Z5298,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2414,Z5855,Z2414,Z2414⟩⟩,⟨⟨(R u1 Z176 1),Z3581,(R (R Z7488 u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R u4 Z987 4),Z4642,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1817,Z5526,Z1817,Z1817⟩,⟨Z2671,(R (R Z6230 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z389 1),Z3826,(R Z7846 u111 111),(R u1 Z389 1)⟩,⟨Z1155,Z5023,Z1155,Z1155⟩,⟨Z2001,Z5685,Z2001,Z2001⟩,⟨(R u117 Z2780 117),Z6549,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z625,Z4166,Z625,Z625⟩,⟨Z1329,Z5162,Z1329,Z1329⟩,⟨Z2217,(R (R Z5772 u42 42) u106 106),Z2217,Z2217⟩,⟨(R u121 Z2937 121),(R (R Z6838 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z3260 u95 95) u111 111) u128 128),(R Z7193 u95 95),(R u65 Z30 65)⟩,⟨(R u1 Z814 1),Z4534,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1574 u27 27) u32 32),Z5337,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2463,Z5962,Z2463,Z2463⟩⟩,⟨⟨Z264,Z3637,(R (R Z7577 u64 64) u128 128),Z264⟩,⟨(R u53 Z1038 53),Z4706,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1857 68),(R (R Z5550 u42 42) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2704,Z6294,Z2704,Z2704⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3866,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1192,Z5053,Z1192,Z1192⟩,⟨Z2038,Z5706,Z2038,Z2038⟩,⟨(R u53 Z2819 53),(R Z6642 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R (R Z4214 u42 42) u106 106),(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨(R (R u91 Z1390 91) u95 95),Z5190,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R Z2264 u42 42),(R (R Z5788 u42 42) u106 106),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2973 121),(R Z6898 u111 111),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3385,(R (R Z7319 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z903,(R (R Z4570 u42 42) u106 106),Z903,Z903⟩,⟨(R u65 Z1698 65),(R (R Z5379 u42 42) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6034,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z321,Z3721,(R (R Z7696 u64 64) u128 128),Z321⟩,⟨Z1090,(R (R Z4911 u42 42) u106 106),Z1090,Z1090⟩,⟨(R u117 Z1909 117),Z5583,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2725 53),Z6354,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u91 Z535 91),Z4050,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u96 Z1228 96),Z5103,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2068,Z5727,Z2068,Z2068⟩,⟨(R Z2880 u64 64),Z6716,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),(R (R Z4274 u42 42) u106 106),(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5254,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2295,Z5812,Z2295,Z2295⟩,⟨(R u121 Z3028 121),(R (R Z6958 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3489,(R (R (R Z7396 u64 64) u111 111) u128 128),(R u68 Z159 68)⟩,⟨(R u91 Z948 91),Z4592,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1782,Z5402,Z1782,Z1782⟩,⟨Z2613,Z6142,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z347 4),Z3762,(R (R Z7768 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1118,Z5003,Z1118,Z1118⟩,⟨Z1966,(R (R Z5667 u42 42) u106 106),Z1966,Z1966⟩,⟨(R u117 Z2748 117),(R (R Z6448 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4120,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u121 Z1280 121),Z5136,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),(R (R Z5756 u42 42) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2914 57),Z6769,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z720,Z4376,Z720,Z720⟩,⟨Z1479,Z5277,Z1479,Z1479⟩,⟨(R u46 Z2362 46),Z5831,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3093,(R (R Z7052 u64 64) u128 128),Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3206 u128 128),(R Z7155 u111 111),(R u1 Z16 1)⟩,⟨(R u14 Z762 14),(R (R Z4476 u42 42) u106 106),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u96 Z1530 96),Z5308,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2418,Z5860,Z2418,Z2418⟩⟩,⟨⟨(R u65 Z206 65),Z3589,(R (R Z7521 u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R u68 Z1002 68),Z4654,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),(R (R Z5532 u42 42) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2681,Z6238,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z418 65),Z3830,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1162,Z5029,Z1162,Z1162⟩,⟨Z2009,Z5689,Z2009,Z2009⟩,⟨(R u117 Z2784 117),(R (R Z6565 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z640,Z4180,Z640,Z640⟩,⟨Z1336,Z5168,Z1336,Z1336⟩,⟨Z2225,(R (R Z5776 u42 42) u106 106),Z2225,Z2225⟩,⟨(R u121 Z2941 121),(R (R Z6847 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3319,(R (R Z7237 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u65 Z845 65),Z4551,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1649 96),Z5354,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2472,Z5978,Z2472,Z2472⟩⟩,⟨⟨(R Z279 u78 78),Z3647,(R (R (R Z7604 u64 64) u95 95) u128 128),(R Z279 u78 78)⟩,⟨(R u117 Z1058 117),Z4716,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1863 68),Z5556,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2709,Z6310,Z2709,Z2709⟩⟩,⟨⟨Z493,Z3875,Z493,Z493⟩,⟨Z1209,Z5064,Z1209,Z1209⟩,⟨Z2055,(R (R Z5710 u42 42) u106 106),Z2055,Z2055⟩,⟨(R u117 Z2833 117),(R Z6662 u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u14 Z660 14),Z4228,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1394,(R (R Z5198 u42 42) u106 106),Z1394,Z1394⟩,⟨Z2274,Z5792,Z2274,Z2274⟩,⟨(R u121 Z2979 121),(R Z6908 u95 95),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3412,(R (R Z7342 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z913,(R (R Z4577 u42 42) u106 106),Z913,Z913⟩,⟨Z1712,Z5383,Z1712,Z1712⟩,⟨Z2576,(R Z6089 u111 111),Z2576,Z2576⟩⟩,⟨⟨Z328,Z3732,(R (R (R Z7731 u64 64) u111 111) u128 128),Z328⟩,⟨Z1100,Z4938,Z1100,Z1100⟩,⟨(R u117 Z1917 117),(R (R Z5653 u42 42) u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2735 53),Z6370,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4066,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u57 Z1244 57),Z5108,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2073,Z5731,Z2073,Z2073⟩,⟨Z2891,Z6732,Z2891,Z2891⟩⟩,⟨⟨Z708,Z4282,Z708,Z708⟩,⟨(R u96 Z1433 96),Z5261,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2321,Z5816,Z2321,Z2321⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6991 u64 64) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3506,(R (R Z7433 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z956,Z4600,Z956,Z956⟩,⟨Z1792,Z5410,Z1792,Z1792⟩,⟨Z2637,(R (R Z6168 u64 64) u128 128),Z2637,Z2637⟩⟩,⟨⟨(R u68 Z361 68),Z3778,(R (R (R Z7786 u64 64) u95 95) u128 128),(R u68 Z361 68)⟩,⟨Z1123,Z5011,Z1123,Z1123⟩,⟨Z1973,(R (R Z5671 u42 42) u106 106),Z1973,Z1973⟩,⟨(R u117 Z2752 117),Z6474,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4128,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1300,Z5146,Z1300,Z1300⟩,⟨(R Z2131 u106 106),(R (R Z5760 u42 42) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2922 57),Z6783,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z724,Z4390,Z724,Z724⟩,⟨(R Z1497 u95 95),Z5283,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2402,Z5836,Z2402,Z2402⟩,⟨(R Z3101 u128 128),(R Z7065 u111 111),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3231,(R Z7164 u111 111),(R u65 Z22 65)⟩,⟨Z791,Z4500,Z791,Z791⟩,⟨(R u96 Z1539 96),Z5312,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2423,Z5865,Z2423,Z2423⟩⟩,⟨⟨(R u65 Z213 65),Z3595,(R (R Z7536 u95 95) u111 111),(R u65 Z213 65)⟩,⟨(R u68 Z1010 68),Z4678,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1834 4),(R (R Z5542 u42 42) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2695,Z6256,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z427 65),Z3837,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1177 u95 95),Z5035,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z2024 u111 111),Z5696,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2788 117),(R Z6594 u95 95),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z646 u78 78),Z4188,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1340,Z5174,Z1340,Z1340⟩,⟨(R Z2237 u111 111),(R (R Z5780 u42 42) u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z2945 121),(R (R Z6862 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3341,(R (R Z7282 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z869,(R (R Z4558 u42 42) u106 106),Z869,Z869⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R Z5363 u42 42) u106 106),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z5994 u95 95),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩⟩,⟨⟨Z291,Z3684,(R (R Z7651 u64 64) u128 128),Z291⟩,⟨(R u117 Z1065 117),Z4720,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1879 53),Z5564,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2715,Z6326,Z2715,Z2715⟩⟩,⟨⟨(R Z518 u27 27),Z3880,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u96 Z1216 96),Z5077,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2059,(R (R Z5714 u42 42) u106 106),Z2059,Z2059⟩,⟨(R u117 Z2843 117),(R Z6678 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u14 Z664 14),Z4244,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R Z1418 u27 27),Z5206,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2285,Z5797,Z2285,Z2285⟩,⟨(R u57 Z3000 57),Z6917,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3425,(R (R Z7361 u64 64) u128 128),(R u4 Z146 4)⟩,⟨Z917,(R (R Z4581 u42 42) u106 106),Z917,Z917⟩,⟨(R Z1760 u106 106),Z5392,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2599,Z6102,Z2599,Z2599⟩⟩,⟨⟨Z333,Z3738,(R Z7739 u95 95),Z333⟩,⟨Z1107,(R (R Z4969 u42 42) u106 106),Z1107,Z1107⟩,⟨Z1931,Z5657,Z1931,Z1931⟩,⟨(R u117 Z2739 117),(R (R Z6398 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4084 u42 42) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5114,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2079,Z5746,Z2079,Z2079⟩,⟨Z2901,Z6738,Z2901,Z2901⟩⟩,⟨⟨Z712,Z4292,Z712,Z712⟩,⟨Z1447,(R (R Z5269 u42 42) u106 106),Z1447,Z1447⟩,⟨(R Z2346 u110 110),Z5822,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3052,(R (R (R Z7008 u64 64) u95 95) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3531,(R Z7450 u111 111),(R u68 Z167 68)⟩,⟨Z970,Z4615,Z970,Z970⟩,⟨Z1802,Z5415,Z1802,Z1802⟩,⟨Z2658,Z6182,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z371 68),Z3786,(R (R Z7807 u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1127,(R (R Z5015 u42 42) u106 106),Z1127,Z1127⟩,⟨Z1977,Z5676,Z1977,Z1977⟩,⟨(R u53 Z2756 53),(R (R Z6492 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z595,Z4144,Z595,Z595⟩,⟨Z1313,(R (R Z5150 u42 42) u106 106),Z1313,Z1313⟩,⟨Z2194,(R (R Z5764 u42 42) u106 106),Z2194,Z2194⟩,⟨(R u57 Z2929 57),Z6798,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z731,Z4400,Z731,Z731⟩,⟨Z1505,Z5289,Z1505,Z1505⟩,⟨Z2406,Z5841,Z2406,Z2406⟩,⟨Z3105,(R Z7079 u111 111),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3235 u64 64),Z7173,(R u65 Z26 65)⟩,⟨(R u96 Z803 96),(R (R Z4516 u42 42) u106 106),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1567,Z5332,Z1567,Z1567⟩,⟨(R u46 Z2456 46),Z5871,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨Z228,Z3620,(R (R Z7556 u64 64) u128 128),Z228⟩,⟨(R u68 Z1016 68),Z4690,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1848 68),(R (R Z5546 u42 42) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2699,(R Z6282 u111 111),Z2699,Z2699⟩⟩,⟨⟨Z436,Z3859,Z436,Z436⟩,⟨(R Z1181 u95 95),Z5044,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2028 u111 111),Z5701,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2809 53),Z6622,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z650 u78 78),Z4200,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u91 Z1381 91),Z5185,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2241 u111 111),(R (R Z5784 u42 42) u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z2950 57),(R (R Z6877 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3355,Z7297,(R u68 (R u65 Z64 65) 68)⟩,⟨Z891,(R (R Z4563 u42 42) u106 106),Z891,Z891⟩,⟨(R u1 Z1663 1),(R (R Z5374 u42 42) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6022,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨Z306,Z3692,(R (R Z7677 u64 64) u128 128),Z306⟩,⟨Z1076,Z4728,Z1076,Z1076⟩,⟨(R u117 Z1900 117),Z5570,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2721 53),Z6342,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z526,Z3884,Z526,Z526⟩,⟨(R u96 Z1222 96),Z5082,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2064,Z5718,Z2064,Z2064⟩,⟨(R u117 Z2847 117),(R (R (R Z6706 u64 64) u111 111) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),Z4258,(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,⟨(R u91 Z1423 91),Z5247,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2291 u106 106),Z5802,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z3011 57),(R (R Z6931 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3443,(R Z7385 u111 111),(R u4 Z154 4)⟩,⟨Z940,(R (R Z4585 u42 42) u106 106),Z940,Z940⟩,⟨(R Z1764 u106 106),Z5396,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2608,Z6118,Z2608,Z2608⟩⟩,⟨⟨(R u4 Z340 4),Z3754,(R (R Z7758 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1114,Z4991,Z1114,Z1114⟩,⟨(R u46 Z1942 46),(R (R Z5663 u42 42) u106 106),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2743 117),Z6410,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4108,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5130,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2083,Z5752,Z2083,Z2083⟩,⟨Z2908,Z6754,Z2908,Z2908⟩⟩,⟨⟨Z716,Z4308,Z716,Z716⟩,⟨Z1470,(R (R Z5273 u42 42) u106 106),Z1470,Z1470⟩,⟨(R u46 (R u14 Z2352 14) 46),Z5827,(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨(R Z3075 u64 64),(R Z7028 u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3550,(R (R Z7467 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u4 Z980 4),Z4619,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1813,(R (R Z5522 u42 42) u106 106),Z1813,Z1813⟩,⟨Z2665,Z6210,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z378 68),Z3801,(R (R Z7826 u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1135,(R (R Z5019 u42 42) u106 106),Z1135,Z1135⟩,⟨Z1984,Z5681,Z1984,Z1984⟩,⟨(R u53 Z2760 53),(R (R Z6530 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u14 Z609 14),Z4154,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1320,(R (R Z5155 u42 42) u106 106),Z1320,Z1320⟩,⟨Z2207,(R (R Z5768 u42 42) u106 106),Z2207,Z2207⟩,⟨(R u121 Z2933 121),(R Z6826 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z742,Z4414,Z742,Z742⟩,⟨Z1509,Z5293,Z1509,Z1509⟩,⟨Z2410,Z5848,Z2410,Z2410⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7094 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3158,(R (R Z7142 u95 95) u111 111),(R u1 Z13 1)⟩,⟨(R (R Z756 u95 95) u111 111),(R (R Z4473 u42 42) u106 106),(R (R Z756 u95 95) u111 111),(R (R Z756 u95 95) u111 111)⟩,⟨(R u14 Z1520 14),Z5301,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2415,Z5856,Z2415,Z2415⟩⟩,⟨⟨(R u1 Z180 1),Z3583,(R Z7509 u111 111),(R u1 Z180 1)⟩,⟨(R u4 Z989 4),Z4644,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1818,Z5528,Z1818,Z1818⟩,⟨Z2674,(R (R Z6232 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z398 1),Z3827,(R (R (R Z7847 u64 64) u111 111) u128 128),(R u1 Z398 1)⟩,⟨Z1156,Z5025,Z1156,Z1156⟩,⟨Z2002,Z5686,Z2002,Z2002⟩,⟨(R u117 Z2781 117),Z6550,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z637,Z4170,Z637,Z637⟩,⟨Z1331,Z5163,Z1331,Z1331⟩,⟨Z2219,(R (R Z5773 u42 42) u106 106),Z2219,Z2219⟩,⟨(R u121 Z2938 121),(R Z6839 u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3261 u95 95) u111 111) u128 128),(R Z7199 u111 111),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),Z4544,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u96 Z1643 96),Z5338,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u46 Z2465 46),Z5966,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨Z270,Z3641,(R (R Z7587 u64 64) u128 128),Z270⟩,⟨(R u53 Z1041 53),Z4713,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1859 68),Z5551,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2705,Z6298,Z2705,Z2705⟩⟩,⟨⟨(R Z490 u106 106),Z3868,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1203 u32 32),Z5056,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2040,Z5707,Z2040,Z2040⟩,⟨(R u53 Z2820 53),(R (R Z6650 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4216 u42 42) u106 106),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u91 Z1391 91),Z5191,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2267,Z5789,Z2267,Z2267⟩,⟨(R u121 Z2974 121),(R (R Z6900 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3386,Z7330,(R u4 (R u1 Z92 1) 4)⟩,⟨Z905,(R (R Z4572 u42 42) u106 106),Z905,Z905⟩,⟨(R u65 Z1700 65),(R (R Z5380 u42 42) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6042,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z322,Z3725,(R (R Z7702 u95 95) u111 111),Z322⟩,⟨Z1093,Z4919,Z1093,Z1093⟩,⟨(R u117 Z1911 117),Z5584,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2728 53),Z6358,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u91 Z538 91),Z4052,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1231,Z5104,Z1231,Z1231⟩,⟨Z2070,Z5728,Z2070,Z2070⟩,⟨(R Z2881 u64 64),Z6721,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z705,(R (R Z4275 u42 42) u106 106),Z705,Z705⟩,⟨(R u91 Z1430 91),Z5256,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u46 Z2297 46),Z5813,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6970 u64 64) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3498,(R (R Z7397 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z950,Z4593,Z950,Z950⟩,⟨Z1787,Z5406,Z1787,Z1787⟩,⟨Z2623,Z6150,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z351 4),Z3763,(R Z7776 u95 95),(R u4 Z351 4)⟩,⟨Z1119,Z5004,Z1119,Z1119⟩,⟨Z1969,(R (R Z5668 u42 42) u106 106),Z1969,Z1969⟩,⟨(R u117 Z2749 117),Z6450,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4122,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1288,Z5137,Z1288,Z1288⟩,⟨(R u121 Z2125 121),(R (R Z5757 u42 42) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2918 57),(R Z6776 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z721,Z4380,Z721,Z721⟩,⟨Z1481,Z5278,Z1481,Z1481⟩,⟨(R u46 (R u14 Z2363 14) 46),Z5833,(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,⟨Z3098,Z7053,Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3207 u110 110) u128 128),Z7158,(R u1 Z18 1)⟩,⟨Z767,Z4488,Z767,Z767⟩,⟨Z1533,Z5309,Z1533,Z1533⟩,⟨Z2419,Z5861,Z2419,Z2419⟩⟩,⟨⟨(R u65 Z207 65),Z3591,(R Z7522 u95 95),(R u65 Z207 65)⟩,⟨(R u68 Z1004 68),Z4668,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1828 4),Z5535,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2690,Z6242,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z421 65),Z3832,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1165,Z5030,Z1165,Z1165⟩,⟨Z2010,Z5692,Z2010,Z2010⟩,⟨(R u117 Z2785 117),(R (R Z6566 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z641,Z4182,Z641,Z641⟩,⟨Z1337,Z5169,Z1337,Z1337⟩,⟨Z2230,(R (R Z5777 u42 42) u106 106),Z2230,Z2230⟩,⟨(R u121 Z2942 121),(R Z6851 u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨Z35,Z3327,(R (R Z7247 u64 64) u128 128),Z35⟩,⟨(R u65 Z849 65),Z4552,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5355,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R Z2479 u64 64),Z5986,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R Z280 u78 78),Z3649,(R (R Z7642 u64 64) u128 128),(R Z280 u78 78)⟩,⟨(R u117 Z1059 117),Z4717,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1864 68),Z5557,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2710,Z6312,Z2710,Z2710⟩⟩,⟨⟨(R Z514 u27 27),Z3876,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u96 Z1210 96),Z5065,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2056,(R (R Z5711 u42 42) u106 106),Z2056,Z2056⟩,⟨(R u117 Z2834 117),Z6666,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z4230,(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨Z1409,Z5199,Z1409,Z1409⟩,⟨Z2275,Z5793,Z2275,Z2275⟩,⟨(R u121 Z2981 121),Z6910,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3413,(R Z7350 u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨Z914,(R (R Z4578 u42 42) u106 106),Z914,Z914⟩,⟨(R Z1734 u42 42),Z5386,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2581,Z6094,Z2581,Z2581⟩⟩,⟨⟨Z329,Z3733,(R Z7733 u95 95),Z329⟩,⟨Z1101,(R (R Z4942 u42 42) u106 106),Z1101,Z1101⟩,⟨Z1924,Z5654,Z1924,Z1924⟩,⟨(R u53 Z2736 53),Z6374,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4068,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u57 Z1245 57),Z5109,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2076,Z5737,Z2076,Z2076⟩,⟨Z2892,Z6733,Z2892,Z2892⟩⟩,⟨⟨Z709,Z4284,Z709,Z709⟩,⟨Z1435,Z5266,Z1435,Z1435⟩,⟨(R (R Z2342 u110 110) u111 111),Z5817,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u121 Z3039 121),(R Z6998 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3527,Z7442,(R u68 Z164 68)⟩,⟨(R u91 Z958 91),Z4606,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1796,Z5411,Z1796,Z1796⟩,⟨Z2639,Z6170,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z365 68),Z3780,(R (R (R (R Z7795 u64 64) u95 95) u111 111) u128 128),(R u68 Z365 68)⟩,⟨Z1124,(R (R Z5012 u42 42) u106 106),Z1124,Z1124⟩,⟨(R Z1974 u110 110),Z5672,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2753,(R Z6482 u111 111),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z589 68),Z4134,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1302,Z5147,Z1302,Z1302⟩,⟨Z2189,(R (R Z5761 u42 42) u106 106),Z2189,Z2189⟩,⟨(R u57 Z2926 57),(R Z6790 u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z725,Z4392,Z725,Z725⟩,⟨Z1498,Z5284,Z1498,Z1498⟩,⟨Z2403,Z5837,Z2403,Z2403⟩,⟨Z3102,(R (R Z7067 u64 64) u128 128),Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3232 u64 64),(R (R Z7166 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u96 Z792 96),Z4506,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u96 Z1541 96),Z5329,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2425,Z5866,Z2425,Z2425⟩⟩,⟨⟨(R u65 Z214 65),Z3596,(R Z7537 u95 95),(R u65 Z214 65)⟩,⟨(R u68 Z1012 68),Z4682,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1836 4),(R (R Z5543 u42 42) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2696,(R Z6258 u95 95),Z2696,Z2696⟩⟩,⟨⟨(R u65 Z428 65),Z3841,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1178,Z5036,Z1178,Z1178⟩,⟨(R Z2025 u111 111),Z5697,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2789 117),(R (R (R Z6600 u64 64) u95 95) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z647 u78 78),Z4190,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u91 Z1375 91),Z5176,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2238 u111 111),(R (R Z5781 u42 42) u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z2946,(R (R Z6868 u64 64) u128 128),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3351,(R (R Z7286 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z875,(R (R Z4560 u42 42) u106 106),Z875,Z875⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5365,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),Z6002,(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩⟩,⟨⟨Z301,Z3686,(R (R (R Z7659 u64 64) u95 95) u128 128),Z301⟩,⟨(R u117 Z1067 117),Z4722,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1885 53),Z5565,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2716,Z6330,Z2716,Z2716⟩⟩,⟨⟨(R Z519 u27 27),Z3881,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u96 Z1217 96),(R (R Z5078 u42 42) u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2060,(R (R Z5715 u42 42) u106 106),Z2060,Z2060⟩,⟨(R u117 Z2844 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),Z4248,(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5225 u42 42) u106 106),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2287,Z5798,Z2287,Z2287⟩,⟨(R u57 Z3001 57),(R Z6923 u95 95),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3427,(R (R Z7367 u95 95) u111 111),(R u4 Z148 4)⟩,⟨Z924,(R (R Z4582 u42 42) u106 106),Z924,Z924⟩,⟨Z1761,Z5393,Z1761,Z1761⟩,⟨Z2601,Z6106,Z2601,Z2601⟩⟩,⟨⟨Z334,Z3739,(R (R (R Z7740 u64 64) u95 95) u128 128),Z334⟩,⟨Z1108,Z4971,Z1108,Z1108⟩,⟨(R u46 Z1935 46),Z5659,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2740 117),(R (R Z6400 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4088,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u121 Z1268 121),Z5127,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2080,Z5748,Z2080,Z2080⟩,⟨Z2904,Z6743,Z2904,Z2904⟩⟩,⟨⟨Z713,Z4298,Z713,Z713⟩,⟨Z1448,(R (R Z5270 u42 42) u106 106),Z1448,Z1448⟩,⟨(R Z2347 u111 111),Z5823,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3072,(R (R Z7015 u64 64) u128 128),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3534,(R (R Z7452 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u4 Z973 4),Z4616,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1803,Z5416,Z1803,Z1803⟩,⟨Z2659,Z6186,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z372 68),Z3787,(R (R Z7811 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1128,(R (R Z5016 u42 42) u106 106),Z1128,Z1128⟩,⟨Z1978,Z5677,Z1978,Z1978⟩,⟨(R u53 Z2757 53),Z6494,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z599,Z4148,Z599,Z599⟩,⟨Z1316,(R (R Z5151 u42 42) u106 106),Z1316,Z1316⟩,⟨Z2196,(R (R Z5765 u42 42) u106 106),Z2196,Z2196⟩,⟨(R u121 Z2930 121),Z6800,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z732,Z4402,Z732,Z732⟩,⟨(R u14 Z1506 14),Z5290,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2407,Z5843,Z2407,Z2407⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7081 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3237,(R Z7179 u95 95),(R u65 Z27 65)⟩,⟨(R u96 Z804 96),Z4520,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1568,Z5333,Z1568,Z1568⟩,⟨(R u46 Z2458 46),Z5872,(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R u14 Z242 14),Z3632,(R (R Z7560 u64 64) u128 128),(R u14 Z242 14)⟩,⟨Z1023,Z4698,Z1023,Z1023⟩,⟨(R u68 Z1851 68),(R (R Z5547 u42 42) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2700,(R Z6284 u111 111),Z2700,Z2700⟩⟩,⟨⟨Z440,Z3860,Z440,Z440⟩,⟨Z1182,Z5045,Z1182,Z1182⟩,⟨(R Z2029 u111 111),Z5703,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2810 53),(R (R Z6626 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u14 Z653 14),Z4206,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u91 Z1387 91),Z5186,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2242,(R (R Z5785 u42 42) u106 106),Z2242,Z2242⟩,⟨(R u57 Z2951 57),(R (R (R Z6882 u64 64) u111 111) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3357,(R Z7298 u95 95),(R u68 (R u65 Z65 65) 68)⟩,⟨Z895,(R (R Z4564 u42 42) u106 106),Z895,Z895⟩,⟨(R u1 Z1674 1),(R (R Z5375 u42 42) u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6025 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z307,Z3696,(R (R Z7681 u64 64) u128 128),Z307⟩,⟨Z1077,Z4732,Z1077,Z1077⟩,⟨(R u117 Z1903 117),Z5571,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2722 53),(R (R Z6346 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u91 Z529 91),Z3885,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 Z1223 96),Z5084,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2065,Z5723,Z2065,Z2065⟩,⟨(R u117 Z2848 117),(R (R (R Z6708 u64 64) u111 111) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u14 Z669 14),Z4266,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u91 Z1424 91),(R (R Z5248 u42 42) u106 106),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2292 u106 106),Z5808,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z3013 57),(R Z6937 u95 95),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3465,(R (R Z7387 u64 64) u128 128),(R u4 Z156 4)⟩,⟨(R Z941 u27 27),(R (R Z4586 u42 42) u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1765,Z5397,Z1765,Z1765⟩,⟨Z2609,Z6122,Z2609,Z2609⟩⟩,⟨⟨(R u4 Z341 4),Z3756,(R Z7760 u111 111),(R u4 Z341 4)⟩,⟨Z1115,(R (R Z4992 u42 42) u106 106),Z1115,Z1115⟩,⟨Z1954,(R (R Z5664 u42 42) u106 106),Z1954,Z1954⟩,⟨(R u117 Z2744 117),(R Z6414 u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4112,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5131,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2095 57),(R (R Z5753 u42 42) u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2909 u128 128),(R (R Z6763 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z717,Z4310,Z717,Z717⟩,⟨Z1471,(R (R Z5274 u42 42) u106 106),Z1471,Z1471⟩,⟨(R u46 Z2356 46),Z5828,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3076,(R (R Z7030 u64 64) u128 128),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3563,(R (R Z7478 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u4 Z982 4),Z4622,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1814,Z5523,Z1814,Z1814⟩,⟨Z2666,Z6214,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z379 68),Z3803,(R (R (R Z7831 u64 64) u111 111) u128 128),(R u68 Z379 68)⟩,⟨Z1137,(R (R Z5020 u42 42) u106 106),Z1137,Z1137⟩,⟨Z1986,Z5682,Z1986,Z1986⟩,⟨(R u53 Z2761 53),(R (R Z6532 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z613,Z4158,Z613,Z613⟩,⟨Z1326,(R (R Z5156 u42 42) u106 106),Z1326,Z1326⟩,⟨Z2210,(R (R Z5769 u42 42) u106 106),Z2210,Z2210⟩,⟨(R u121 Z2934 121),Z6827,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z752 u95 95),Z4416,(R Z752 u95 95),(R Z752 u95 95)⟩,⟨(R u14 Z1510 14),Z5294,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2411,Z5849,Z2411,Z2411⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7117 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z3180 u64 64),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u1 Z14 1)⟩,⟨(R (R Z757 u95 95) u111 111),(R (R Z4474 u42 42) u106 106),(R (R Z757 u95 95) u111 111),(R (R Z757 u95 95) u111 111)⟩,⟨(R u96 Z1527 96),Z5303,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2416,Z5858,Z2416,Z2416⟩⟩,⟨⟨(R u1 Z186 1),Z3585,Z7510,(R u1 Z186 1)⟩,⟨(R u4 Z990 4),Z4646,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),Z5530,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2675,Z6234,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z405 1),Z3828,(R (R Z7848 u64 64) u128 128),(R u1 Z405 1)⟩,⟨Z1158,Z5027,Z1158,Z1158⟩,⟨Z2003,Z5687,Z2003,Z2003⟩,⟨(R u117 Z2782 117),(R Z6558 u111 111),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z638,Z4174,Z638,Z638⟩,⟨Z1334,Z5164,Z1334,Z1334⟩,⟨Z2223,(R (R Z5774 u42 42) u106 106),Z2223,Z2223⟩,⟨(R u121 Z2939 121),Z6843,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3263 u95 95) u111 111),(R (R Z7201 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),Z4549,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1644 96),Z5339,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u46 Z2467 46),Z5970,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R Z275 u78 78),Z3644,(R Z7594 u111 111),(R Z275 u78 78)⟩,⟨(R u117 Z1053 117),Z4714,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1860 68),Z5552,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2706,Z6302,Z2706,Z2706⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3873,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1207 u32 32),Z5061,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2044,(R (R Z5708 u42 42) u106 106),Z2044,Z2044⟩,⟨(R u53 Z2821 53),(R (R Z6652 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u14 Z658 14),Z4220,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R (R u91 Z1392 91) u95 95),Z5192,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R Z2268 u42 42),Z5790,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z2976 121),Z6901,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3388,(R Z7340 u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨Z908,(R (R Z4574 u42 42) u106 106),Z908,Z908⟩,⟨(R u65 Z1703 65),(R (R Z5381 u42 42) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6054,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z323,Z3727,(R (R (R Z7704 u64 64) u95 95) u128 128),Z323⟩,⟨Z1098,(R (R Z4927 u42 42) u106 106),Z1098,Z1098⟩,⟨(R u117 Z1913 117),Z5585,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2729 53),Z6362,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z541,Z4056,Z541,Z541⟩,⟨Z1235,(R (R Z5105 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2071,Z5729,Z2071,Z2071⟩,⟨Z2882,(R Z6728 u111 111),Z2882,Z2882⟩⟩,⟨⟨Z706,(R (R Z4276 u42 42) u106 106),Z706,Z706⟩,⟨(R u96 Z1431 96),(R (R Z5258 u42 42) u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u46 Z2299 46),Z5814,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u121 Z3036 121),(R (R Z6981 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3500,(R Z7408 u111 111),(R u68 Z161 68)⟩,⟨(R u91 Z952 91),Z4595,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1788,Z5407,Z1788,Z1788⟩,⟨Z2634,(R Z6158 u111 111),Z2634,Z2634⟩⟩,⟨⟨(R u4 Z352 4),Z3775,(R (R Z7779 u95 95) u111 111),(R u4 Z352 4)⟩,⟨Z1120,Z5005,Z1120,Z1120⟩,⟨(R Z1971 u110 110),(R (R Z5669 u42 42) u106 106),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2750 117),Z6466,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z583 68),Z4124,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1290,(R (R Z5138 u42 42) u106 106),Z1290,Z1290⟩,⟨(R u121 Z2126 121),(R (R Z5758 u42 42) u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2920 57),(R (R Z6778 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z722,(R (R Z4382 u42 42) u106 106),Z722,Z722⟩,⟨(R Z1495 u95 95),Z5281,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u46 (R u14 Z2364 14) 46),Z5834,(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,⟨(R Z3099 u128 128),Z7058,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3208 u110 110) u128 128),(R Z7160 u111 111),(R u65 Z20 65)⟩,⟨(R Z783 u32 32),Z4490,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1535,Z5310,Z1535,Z1535⟩,⟨Z2420,Z5862,Z2420,Z2420⟩⟩,⟨⟨(R u65 Z208 65),Z3593,(R Z7528 u111 111),(R u65 Z208 65)⟩,⟨(R u68 Z1006 68),Z4674,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1831 4),Z5539,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2693,Z6246,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z422 65),Z3833,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1167,Z5032,Z1167,Z1167⟩,⟨Z2013,Z5693,Z2013,Z2013⟩,⟨(R u117 Z2786 117),(R (R Z6568 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z644,Z4184,Z644,Z644⟩,⟨Z1338,Z5170,Z1338,Z1338⟩,⟨Z2235,(R (R Z5778 u42 42) u106 106),Z2235,Z2235⟩,⟨(R u121 Z2943 121),(R (R Z6853 u95 95) u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3331,(R (R Z7256 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨Z859,(R (R Z4554 u42 42) u106 106),Z859,Z859⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5361,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2498,Z5990,Z2498,Z2498⟩⟩,⟨⟨Z281,Z3651,(R Z7649 u111 111),Z281⟩,⟨(R u117 Z1062 117),Z4718,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1871,Z5558,Z1871,Z1871⟩,⟨Z2713,Z6318,Z2713,Z2713⟩⟩,⟨⟨Z515,Z3877,Z515,Z515⟩,⟨Z1212,Z5067,Z1212,Z1212⟩,⟨Z2057,(R (R Z5712 u42 42) u106 106),Z2057,Z2057⟩,⟨(R u117 Z2835 117),(R (R Z6670 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),Z4238,(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨Z1410,Z5200,Z1410,Z1410⟩,⟨Z2276,Z5794,Z2276,Z2276⟩,⟨(R Z2998 u106 106),(R Z6914 u111 111),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3422,Z7351,(R u4 Z144 4)⟩,⟨Z915,(R (R Z4579 u42 42) u106 106),Z915,Z915⟩,⟨Z1744,Z5387,Z1744,Z1744⟩,⟨Z2582,(R (R Z6098 u64 64) u128 128),Z2582,Z2582⟩⟩,⟨⟨Z330,Z3735,(R Z7735 u95 95),Z330⟩,⟨Z1103,Z4944,Z1103,Z1103⟩,⟨Z1925,Z5655,Z1925,Z1925⟩,⟨(R u117 Z2737 117),(R Z6390 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4080,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u57 Z1253 57),Z5112,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2077,Z5744,Z2077,Z2077⟩,⟨Z2895,Z6734,Z2895,Z2895⟩⟩,⟨⟨Z710,Z4290,Z710,Z710⟩,⟨(R u96 Z1438 96),Z5267,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R Z2344 u110 110) u111 111),Z5819,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7000 u64 64) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3528,(R (R Z7443 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R u91 Z961 91),Z4612,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1797,Z5413,Z1797,Z1797⟩,⟨Z2648,Z6174,Z2648,Z2648⟩⟩,⟨⟨(R u68 Z366 68),Z3783,(R (R (R Z7796 u64 64) u95 95) u128 128),(R u68 Z366 68)⟩,⟨Z1125,(R (R Z5013 u42 42) u106 106),Z1125,Z1125⟩,⟨(R Z1975 u110 110),Z5673,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2754 53),Z6486,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z590 68),Z4136,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1305,(R (R Z5148 u42 42) u106 106),Z1305,Z1305⟩,⟨Z2190,(R (R Z5762 u42 42) u106 106),Z2190,Z2190⟩,⟨(R u57 Z2927 57),(R (R Z6792 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z729,Z4396,Z729,Z729⟩,⟨(R Z1499 u95 95),Z5287,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2404,Z5838,Z2404,Z2404⟩,⟨(R Z3103 u128 128),Z7070,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3233 u64 64),(R (R (R Z7171 u64 64) u111 111) u128 128),(R u65 Z24 65)⟩,⟨Z793,Z4510,Z793,Z793⟩,⟨Z1544,(R (R Z5330 u42 42) u106 106),Z1544,Z1544⟩,⟨Z2454,Z5867,Z2454,Z2454⟩⟩,⟨⟨(R u65 Z218 65),Z3611,(R (R (R Z7538 u64 64) u95 95) u128 128),(R u65 Z218 65)⟩,⟨(R u68 Z1013 68),Z4686,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1837 4),(R (R Z5544 u42 42) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2697,(R Z6260 u95 95),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z430 65),Z3854,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1179 u95 95),Z5041,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2026,Z5698,Z2026,Z2026⟩,⟨(R u53 Z2807 53),Z6602,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z648 u78 78),Z4192,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R u91 Z1376 91),Z5182,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2239,(R (R Z5782 u42 42) u106 106),Z2239,Z2239⟩,⟨(R u57 Z2947 57),(R Z6871 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3352,(R (R (R Z7291 u64 64) u111 111) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z882,(R (R Z4561 u42 42) u106 106),Z882,Z882⟩,⟨(R (R u96 Z1658 96) u128 128),Z5371,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),Z6006,(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩⟩,⟨⟨Z302,Z3689,(R (R Z7666 u64 64) u128 128),Z302⟩,⟨(R u117 Z1069 117),Z4724,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1888 53),Z5566,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2717,(R Z6337 u111 111),Z2717,Z2717⟩⟩,⟨⟨Z523,Z3882,Z523,Z523⟩,⟨(R u96 Z1219 96),Z5079,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2061,(R (R Z5716 u42 42) u106 106),Z2061,Z2061⟩,⟨(R u117 Z2845 117),(R (R Z6688 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u14 Z666 14),Z4250,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5228,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R Z2289 u106 106),Z5800,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3002 57),(R Z6929 u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3428,(R (R (R Z7369 u64 64) u95 95) u128 128),(R u4 Z152 4)⟩,⟨Z930,(R (R Z4583 u42 42) u106 106),Z930,Z930⟩,⟨(R Z1762 u106 106),Z5394,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2602,Z6110,Z2602,Z2602⟩⟩,⟨⟨(R u4 Z335 4),Z3741,(R (R Z7747 u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1110,Z4973,Z1110,Z1110⟩,⟨Z1937,Z5661,Z1937,Z1937⟩,⟨(R u117 Z2741 117),Z6402,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4092,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u121 Z1270 121),(R (R Z5128 u42 42) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2081,Z5750,Z2081,Z2081⟩,⟨(R Z2906 u128 128),(R Z6745 u111 111),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z714,Z4302,Z714,Z714⟩,⟨Z1450,(R (R Z5271 u42 42) u106 106),Z1450,Z1450⟩,⟨(R u46 Z2350 46),Z5824,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R Z3073 u64 64),(R (R Z7021 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3536,(R (R Z7458 u95 95) u111 111),(R u68 Z169 68)⟩,⟨(R u4 Z976 4),Z4617,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1805,Z5417,Z1805,Z1805⟩,⟨Z2660,Z6190,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z373 68),Z3789,(R (R Z7817 u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1129,(R (R Z5017 u42 42) u106 106),Z1129,Z1129⟩,⟨Z1979,Z5679,Z1979,Z1979⟩,⟨(R u53 Z2758 53),Z6514,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u14 Z602 14),(R (R Z4150 u42 42) u106 106),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1317,(R (R Z5153 u42 42) u106 106),Z1317,Z1317⟩,⟨Z2198,(R (R Z5766 u42 42) u106 106),Z2198,Z2198⟩,⟨(R u121 Z2931 121),(R Z6803 u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z733,Z4406,Z733,Z733⟩,⟨Z1507,Z5291,Z1507,Z1507⟩,⟨Z2408,Z5845,Z2408,Z2408⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7085,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3258 u111 111) u128 128),(R Z7185 u111 111),(R u65 Z28 65)⟩,⟨(R Z806 u78 78),Z4524,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1569,Z5334,Z1569,Z1569⟩,⟨Z2459,Z5954,Z2459,Z2459⟩⟩,⟨⟨(R u14 Z243 14),Z3633,(R (R (R Z7565 u64 64) u111 111) u128 128),(R u14 Z243 14)⟩,⟨(R u53 Z1027 53),Z4700,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1853 68),(R (R Z5548 u42 42) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2701,Z6286,Z2701,Z2701⟩⟩,⟨⟨(R Z464 u42 42),Z3861,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1186,Z5048,Z1186,Z1186⟩,⟨Z2030,Z5704,Z2030,Z2030⟩,⟨(R u53 Z2817 53),(R (R Z6628 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u14 Z654 14),Z4210,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R u91 Z1388 91) u95 95),Z5188,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2248,(R (R Z5786 u42 42) u106 106),Z2248,Z2248⟩,⟨(R u57 Z2953 57),(R (R Z6883 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3359,(R Z7304 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨Z899,(R (R Z4566 u42 42) u106 106),Z899,Z899⟩,⟨(R u65 Z1689 65),(R (R Z5376 u42 42) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6026 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z315,Z3706,(R (R (R Z7686 u64 64) u111 111) u128 128),Z315⟩,⟨Z1087,Z4905,Z1087,Z1087⟩,⟨(R u117 Z1905 117),Z5572,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2723 53),(R (R Z6348 u64 64) u128 128),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u91 Z531 91),Z3886,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1224,Z5086,Z1224,Z1224⟩,⟨Z2066,Z5724,Z2066,Z2066⟩,⟨Z2859,(R (R Z6710 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),Z4270,(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5249,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2293,Z5809,Z2293,Z2293⟩,⟨(R u121 Z3026 121),(R Z6943 u111 111),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3471,(R Z7389 u111 111),(R u4 Z157 4)⟩,⟨(R Z942 u27 27),(R (R Z4587 u42 42) u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1771,Z5399,Z1771,Z1771⟩,⟨Z2610,Z6126,Z2610,Z2610⟩⟩,⟨⟨(R u4 Z345 4),Z3757,(R (R Z7762 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1116,Z4998,Z1116,Z1116⟩,⟨Z1957,(R (R Z5665 u42 42) u106 106),Z1957,Z1957⟩,⟨(R u117 Z2745 117),Z6418,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4116,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5133,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2105 u42 42),(R (R Z5754 u42 42) u106 106),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2910 u128 128),Z6764,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z718,Z4312,Z718,Z718⟩,⟨Z1472,(R (R Z5275 u42 42) u106 106),Z1472,Z1472⟩,⟨(R u46 (R u14 Z2357 14) 46),Z5829,(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,⟨Z3086,(R (R (R Z7035 u64 64) u111 111) u128 128),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3566,(R (R Z7482 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R u4 Z984 4),Z4634,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1815,Z5524,Z1815,Z1815⟩,⟨Z2667,(R Z6222 u111 111),Z2667,Z2667⟩⟩,⟨⟨Z384,Z3806,(R (R Z7836 u64 64) u128 128),Z384⟩,⟨Z1146,Z5021,Z1146,Z1146⟩,⟨Z1995,Z5683,Z1995,Z1995⟩,⟨(R u53 Z2762 53),Z6542,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z615,Z4160,Z615,Z615⟩,⟨Z1327,Z5157,Z1327,Z1327⟩,⟨Z2214,(R (R Z5770 u42 42) u106 106),Z2214,Z2214⟩,⟨(R u121 Z2935 121),(R (R Z6828 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z753 u111 111),Z4418,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u14 Z1517 14),Z5296,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2412,Z5852,Z2412,Z2412⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7126,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3205 u110 110) u128 128),(R (R Z7151 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z758,(R (R Z4475 u42 42) u106 106),Z758,Z758⟩,⟨(R u96 Z1528 96),Z5305,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2417,Z5859,Z2417,Z2417⟩⟩,⟨⟨(R u65 Z202 65),Z3586,(R (R Z7511 u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R u68 Z999 68),Z4648,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),Z5531,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2677,Z6236,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z415 65),Z3829,(R (R (R Z7852 u64 64) u111 111) u128 128),(R u65 Z415 65)⟩,⟨Z1161,Z5028,Z1161,Z1161⟩,⟨Z2007,Z5688,Z2007,Z2007⟩,⟨(R u117 Z2783 117),Z6562,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z639,Z4178,Z639,Z639⟩,⟨Z1335,Z5167,Z1335,Z1335⟩,⟨Z2224,(R (R Z5775 u42 42) u106 106),Z2224,Z2224⟩,⟨(R u121 Z2940 121),(R Z6845 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3317,(R (R Z7214 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),Z4550,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1646 96),(R (R Z5353 u42 42) u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u46 Z2469 46),Z5974,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R Z276 u78 78),Z3645,(R (R Z7596 u64 64) u128 128),(R Z276 u78 78)⟩,⟨(R u117 Z1056 117),Z4715,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1862 68),Z5555,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2707,Z6306,Z2707,Z2707⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3874,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1208 u32 32),(R (R Z5063 u42 42) u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2052,(R (R Z5709 u42 42) u106 106),Z2052,Z2052⟩,⟨(R u53 Z2822 53),Z6654,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z4226,(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨(R (R u91 Z1393 91) u95 95),Z5194,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2273,Z5791,Z2273,Z2273⟩,⟨(R u121 Z2977 121),Z6902,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3390,Z7341,(R u68 (R u65 Z116 65) 68)⟩,⟨Z911,(R (R Z4576 u42 42) u106 106),Z911,Z911⟩,⟨Z1706,Z5382,Z1706,Z1706⟩,⟨Z2560,Z6078,Z2560,Z2560⟩⟩,⟨⟨Z327,Z3729,(R (R Z7726 u64 64) u128 128),Z327⟩,⟨Z1099,Z4935,Z1099,Z1099⟩,⟨(R u117 Z1914 117),Z5586,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2732 53),(R Z6366 u95 95),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z546,Z4060,Z546,Z546⟩,⟨(R u57 Z1242 57),Z5106,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2072,Z5730,Z2072,Z2072⟩,⟨(R Z2883 u64 64),(R (R Z6730 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z707,Z4280,Z707,Z707⟩,⟨(R u96 Z1432 96),Z5260,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u46 Z2302 46),Z5815,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u121 Z3037 121),Z6990,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3505,(R (R Z7410 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u91 Z954 91),Z4596,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1789,Z5409,Z1789,Z1789⟩,⟨Z2635,Z6162,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z353 4),Z3776,(R (R (R Z7781 u64 64) u95 95) u128 128),(R u4 Z353 4)⟩,⟨Z1121,Z5010,Z1121,Z1121⟩,⟨(R Z1972 u110 110),(R (R Z5670 u42 42) u106 106),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2751 117),Z6470,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4126,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1299,Z5140,Z1299,Z1299⟩,⟨(R u121 Z2128 121),(R (R Z5759 u42 42) u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2921 57),Z6781,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z723,(R (R Z4384 u42 42) u106 106),Z723,Z723⟩,⟨(R Z1496 u95 95),Z5282,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u46 (R u14 Z2368 14) 46),Z5835,(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,⟨(R Z3100 u128 128),Z7063,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3211,(R (R Z7162 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u96 Z790 96),Z4494,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u96 Z1537 96),Z5311,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2421,Z5864,Z2421,Z2421⟩⟩,⟨⟨(R u65 Z212 65),Z3594,(R (R Z7530 u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R u68 Z1008 68),Z4676,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1833 4),Z5540,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2694,Z6254,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z424 65),Z3835,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1176 u95 95),Z5034,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2016,Z5694,Z2016,Z2016⟩,⟨(R u117 Z2787 117),(R (R Z6592 u95 95) u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z645,Z4186,Z645,Z645⟩,⟨Z1339,Z5171,Z1339,Z1339⟩,⟨(R Z2236 u111 111),(R (R Z5779 u42 42) u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z2944 121),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3337,(R (R (R Z7264 u64 64) u95 95) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z864,(R (R Z4556 u42 42) u106 106),Z864,Z864⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5362,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),(R Z5993 u95 95),(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩⟩,⟨⟨Z289,Z3683,Z7650,Z289⟩,⟨(R u117 Z1064 117),Z4719,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1874 53),Z5563,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2714,Z6322,Z2714,Z2714⟩⟩,⟨⟨(R Z517 u27 27),Z3879,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u96 Z1213 96),Z5074,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2058,(R (R Z5713 u42 42) u106 106),Z2058,Z2058⟩,⟨(R u117 Z2836 117),(R (R Z6672 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u14 Z663 14),Z4243,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5201,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2278,Z5795,Z2278,Z2278⟩,⟨Z2999,(R (R Z6916 u64 64) u128 128),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3424,(R (R Z7352 u64 64) u128 128),(R u4 Z145 4)⟩,⟨Z916,(R (R Z4580 u42 42) u106 106),Z916,Z916⟩,⟨Z1750,Z5388,Z1750,Z1750⟩,⟨Z2585,(R (R Z6100 u64 64) u128 128),Z2585,Z2585⟩⟩,⟨⟨Z332,Z3737,(R (R Z7738 u95 95) u111 111),Z332⟩,⟨Z1104,Z4950,Z1104,Z1104⟩,⟨(R u46 Z1929 46),Z5656,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u117 Z2738 117),Z6394,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4082 u42 42) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u57 Z1254 57),Z5113,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2078,Z5745,Z2078,Z2078⟩,⟨Z2897,Z6736,Z2897,Z2897⟩⟩,⟨⟨Z711,Z4291,Z711,Z711⟩,⟨(R u96 Z1439 96),(R (R Z5268 u42 42) u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2345 u110 110) u111 111),Z5821,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7006 u95 95) u111 111),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3530,Z7448,(R u68 Z166 68)⟩,⟨Z966,Z4613,Z966,Z966⟩,⟨Z1799,Z5414,Z1799,Z1799⟩,⟨Z2649,Z6178,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z367 68),Z3784,(R (R Z7802 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1126,(R (R Z5014 u42 42) u106 106),Z1126,Z1126⟩,⟨(R Z1976 u110 110),Z5675,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2755 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z592 68),Z4142,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1310,(R (R Z5149 u42 42) u106 106),Z1310,Z1310⟩,⟨Z2191,(R (R Z5763 u42 42) u106 106),Z2191,Z2191⟩,⟨(R u57 Z2928 57),Z6796,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z730,Z4398,Z730,Z730⟩,⟨Z1500,Z5288,Z1500,Z1500⟩,⟨Z2405,Z5839,Z2405,Z2405⟩,⟨(R Z3104 u128 128),Z7072,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3234 u64 64),(R (R Z7172 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u96 Z794 96),(R (R Z4514 u42 42) u106 106),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R Z1551 u78 78),Z5331,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u46 Z2455 46),Z5868,(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨(R u65 Z219 65),Z3613,(R (R Z7545 u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R u68 Z1015 68),Z4688,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1838 4),(R (R Z5545 u42 42) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2698,Z6266,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z431 65),Z3858,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1180 u95 95),Z5042,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R Z2027 u111 111),Z5700,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2808 53),Z6606,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z649 u78 78),Z4198,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u91 Z1377 91),Z5184,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2240 u111 111),(R (R Z5783 u42 42) u106 106),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z2948 57),(R (R Z6873 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3353,(R (R Z7292 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z885,(R (R Z4562 u42 42) u106 106),Z885,Z885⟩,⟨Z1659,(R (R Z5373 u42 42) u106 106),Z1659,Z1659⟩,⟨(R (R Z2505 u111 111) u128 128),(R Z6018 u111 111),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩⟩,⟨⟨Z303,Z3691,(R (R Z7672 u64 64) u128 128),Z303⟩,⟨Z1070,Z4727,Z1070,Z1070⟩,⟨(R u53 Z1891 53),Z5568,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2718,(R Z6338 u111 111),Z2718,Z2718⟩⟩,⟨⟨(R u91 Z525 91),Z3883,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1221,Z5080,Z1221,Z1221⟩,⟨Z2062,Z5717,Z2062,Z2062⟩,⟨(R u117 Z2846 117),(R Z6702 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),Z4252,(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨(R u91 Z1422 91),Z5233,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2290 u106 106),Z5801,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3010 57),Z6930,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3430,(R Z7380 u111 111),(R u4 Z153 4)⟩,⟨(R Z938 u27 27),(R (R Z4584 u42 42) u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1763 u106 106),Z5395,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2607,Z6114,Z2607,Z2607⟩⟩,⟨⟨(R u4 Z339 4),Z3753,(R (R Z7753 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1113,Z4977,Z1113,Z1113⟩,⟨(R u46 Z1939 46),Z5662,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2742 117),Z6406,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4106,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u121 Z1271 121),Z5129,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2082,Z5751,Z2082,Z2082⟩,⟨(R Z2907 u128 128),(R (R Z6747 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z715,Z4306,Z715,Z715⟩,⟨Z1469,(R (R Z5272 u42 42) u106 106),Z1469,Z1469⟩,⟨(R u46 Z2351 46),Z5826,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R Z3074 u64 64),(R (R Z7026 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3540,(R (R (R Z7460 u64 64) u95 95) u128 128),(R u68 Z170 68)⟩,⟨(R u4 Z978 4),Z4618,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1808,Z5521,Z1808,Z1808⟩,⟨Z2661,Z6206,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z377 68),Z3800,(R (R Z7822 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1134,(R (R Z5018 u42 42) u106 106),Z1134,Z1134⟩,⟨Z1982,Z5680,Z1982,Z1982⟩,⟨(R u53 Z2759 53),Z6526,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u14 Z603 14),(R (R Z4152 u42 42) u106 106),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1319,(R (R Z5154 u42 42) u106 106),Z1319,Z1319⟩,⟨Z2200,(R (R Z5767 u42 42) u106 106),Z2200,Z2200⟩,⟨(R u121 Z2932 121),(R (R Z6805 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z736,Z4410,Z736,Z736⟩,⟨(R u14 Z1508 14),Z5292,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2409,Z5846,Z2409,Z2409⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7093,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z3259 u95 95) u128 128),(R (R Z7187 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z811,Z4532,Z811,Z811⟩,⟨Z1573,Z5336,Z1573,Z1573⟩,⟨Z2461,Z5958,Z2461,Z2461⟩⟩,⟨⟨(R u14 Z248 14),Z3635,(R (R Z7566 u64 64) u128 128),(R u14 Z248 14)⟩,⟨(R u53 Z1032 53),Z4704,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1854 68),(R (R Z5549 u42 42) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2703,(R (R Z6292 u64 64) u128 128),Z2703,Z2703⟩⟩,⟨⟨(R Z487 u78 78),Z3862,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1189,Z5052,Z1189,Z1189⟩,⟨Z2033,Z5705,Z2033,Z2033⟩,⟨(R u53 Z2818 53),Z6634,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u14 Z655 14),Z4212,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R (R u91 Z1389 91) u95 95),Z5189,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2259,(R (R Z5787 u42 42) u106 106),Z2259,Z2259⟩,⟨(R u57 Z2955 57),Z6886,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3382,(R (R Z7306 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z901,(R (R Z4568 u42 42) u106 106),Z901,Z901⟩,⟨(R u65 Z1694 65),(R (R Z5378 u42 42) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6028 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z316,Z3719,(R (R Z7687 u64 64) u128 128),Z316⟩,⟨Z1088,Z4909,Z1088,Z1088⟩,⟨(R u117 Z1907 117),Z5582,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2724 53),Z6350,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z532,(R (R Z3935 u42 42) u106 106),Z532,Z532⟩,⟨(R u96 Z1226 96),Z5087,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2067,Z5725,Z2067,Z2067⟩,⟨Z2878,Z6713,Z2878,Z2878⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),Z4272,(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5253,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R Z2294 u106 106),Z5810,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z3027 121),(R (R Z6945 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3488,(R Z7395 u111 111),(R u4 Z158 4)⟩,⟨(R u91 Z945 91),(R (R Z4588 u42 42) u106 106),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1773,Z5401,Z1773,Z1773⟩,⟨Z2611,Z6130,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z346 4),Z3758,(R (R (R Z7767 u64 64) u111 111) u128 128),(R u4 Z346 4)⟩,⟨Z1117,(R (R Z5002 u42 42) u106 106),Z1117,Z1117⟩,⟨Z1963,(R (R Z5666 u42 42) u106 106),Z1963,Z1963⟩,⟨(R u117 Z2747 117),(R Z6438 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4118,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u121 Z1279 121),Z5134,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2121 121),(R (R Z5755 u42 42) u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2911 u128 128),Z6765,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z719,Z4374,Z719,Z719⟩,⟨Z1473,(R (R Z5276 u42 42) u106 106),Z1473,Z1473⟩,⟨(R u46 (R u14 Z2358 14) 46),Z5830,(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,⟨Z3092,(R (R Z7036 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3568,(R (R (R Z7487 u64 64) u111 111) u128 128),(R u68 Z174 68)⟩,⟨(R u4 Z986 4),Z4640,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1816,Z5525,Z1816,Z1816⟩,⟨Z2668,Z6226,Z2668,Z2668⟩⟩,⟨⟨Z387,Z3823,(R (R (R Z7841 u64 64) u111 111) u128 128),Z387⟩,⟨Z1151,Z5022,Z1151,Z1151⟩,⟨Z1998,Z5684,Z1998,Z1998⟩,⟨(R u53 Z2763 53),Z6546,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z619,Z4164,Z619,Z619⟩,⟨Z1328,Z5158,Z1328,Z1328⟩,⟨Z2215,(R (R Z5771 u42 42) u106 106),Z2215,Z2215⟩,⟨(R u121 Z2936 121),Z6837,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z754 u95 95) u111 111),Z4420,(R (R Z754 u95 95) u111 111),(R (R Z754 u95 95) u111 111)⟩,⟨Z1518,Z5297,Z1518,Z1518⟩,⟨Z2413,Z5854,Z2413,Z2413⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7135,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34696 ok34696)
