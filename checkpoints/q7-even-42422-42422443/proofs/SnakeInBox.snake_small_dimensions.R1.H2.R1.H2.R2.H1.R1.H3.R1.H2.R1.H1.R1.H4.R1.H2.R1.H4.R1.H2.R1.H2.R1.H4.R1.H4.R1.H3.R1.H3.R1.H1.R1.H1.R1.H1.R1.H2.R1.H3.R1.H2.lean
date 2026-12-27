import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s34132 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260709) (lf 855785088431357978) (lf 90117)) (node (lf 104464343359638) (lf 13690830876) (lf 104464343359638) (lf 104464343359638)) (node (lf 33539064438813) (lf 14362214486) (lf 33539064438813) (lf 33539064438813)) (node (lf 14564335777) (lf 1044959921408114758) (lf 14564335777) (lf 14564335777))) (node (node (lf 1253521) (lf 3293529) (lf 972865486751203360) (lf 1253521)) (node (lf 1035923583015338118) (lf 117658348077086) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127007486173379) (lf 127558583541864) (lf 127007486173379) (lf 127007486173379)) (node (lf 909421) (lf 990883186882166796) (lf 909421) (lf 909421))) (node (node (lf 2214731789) (lf 8926167068) (lf 7231979464182001549372) (lf 2214731789)) (node (lf 1433647) (lf 8412526041208705155118) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 1022425977131155478) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974947) (lf 882783598598979598) (lf 974947) (lf 974947))) (node (node (lf 3825475609) (lf 15436128358) (lf 3825475609) (lf 3825475609)) (node (lf 33538930286613) (lf 917558) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106488855) (lf 1022421580158320678) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056411) (lf 720658405899059222) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1138823) (lf 3260721) (lf 120959567183898) (lf 1138823)) (node (lf 2617548835) (lf 112158642372636) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705583) (lf 1032304) (lf 69823216705583) (lf 69823216705583)) (node (lf 64328208785445) (lf 7674485122781442850828) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 11476787339) (lf 3424615) (lf 990895283120865316) (lf 11476787339)) (node (lf 11879653541) (lf 927828392173748254) (lf 11879653541) (lf 11879653541)) (node (lf 7047094345) (lf 1022435872064864268) (lf 7047094345) (lf 7047094345)) (node (lf 1958091) (lf 990906276626694156) (lf 1958091) (lf 1958091))) (node (node (lf 7674638256168252850316) (lf 86870479323166) (lf 7674737355146901635140) (lf 7674638256168252850316)) (node (lf 105015240155279) (lf 11677859886) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912858300559) (lf 138001326243866) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023603) (lf 936830091722440724) (lf 2023603) (lf 2023603))) (node (node (lf 50029725442067) (lf 113257214492679) (lf 50029725442067) (lf 50029725442067)) (node (lf 103915996881045) (lf 125351842578486) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108004270018969750) (lf 124809335144496) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3195139) (lf 990879889018322966) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1351813) (lf 3473723) (lf 6494001599448057430048) (lf 1351813)) (node (lf 88253503491431971867082756) (lf 1026938369496236060) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624713411) (lf 981897975981359182) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 675616911664529420) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 774698310208405636) (lf 3457393) (lf 990896382766727206) (lf 774698310208405636)) (node (lf 12550791339) (lf 8486484145493424947230) (lf 12550791339) (lf 12550791339)) (node (lf 6107537483) (lf 1022435872199081998) (lf 6107537483) (lf 6107537483)) (node (lf 8389501005) (lf 720654007852548110) (lf 8389501005) (lf 8389501005))) (node (node (lf 83417800140907063963435012) (lf 12080685108) (lf 990910679236673616) (lf 83417800140907063963435012)) (node (lf 62125695688749) (lf 98964368441396) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396576851988690042896) (lf 1022418281220735008) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16443547829) (lf 6789140490831622602772) (lf 16443547829) (lf 16443547829))) (node (node (lf 18143888187405) (lf 86868935032860) (lf 18143888187405) (lf 18143888187405)) (node (lf 65425170161687) (lf 102263037788218) (lf 65425170161687) (lf 65425170161687)) (node (lf 52232909905947) (lf 1022424880169648188) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326221) (lf 7674701301061115166742) (lf 3326221) (lf 3326221)))) (node (node (node (lf 204805) (lf 3342663) (lf 7231970441589584003104) (lf 204805)) (node (lf 8412526040113757855876) (lf 810734797969588254) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 918844288368394372) (lf 8486529212276024311894) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454243941) (lf 76972122390540) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 113810124972175) (lf 3506557) (lf 7969849220534656024624) (lf 113810124972175)) (node (lf 103915728511141) (lf 102266124582956) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124497688531386436) (lf 1022431474555158548) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735087) (lf 8560009904213916385294) (lf 8523735087) (lf 8523735087))) (node (node (lf 118207768879251) (lf 102262098051079) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959857203) (lf 8412679166894570913844) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 1022413883442593828) (lf 14430134467) (lf 14430134467)) (node (lf 16577667257) (lf 7969840197942238478356) (lf 16577667257) (lf 16577667257))) (node (node (lf 52229017165839) (lf 113254932594716) (lf 52229017165839) (lf 52229017165839)) (node (lf 32439015923739) (lf 13825114190) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909938719) (lf 1022435875420307518) (lf 52232909938719) (lf 52232909938719)) (node (lf 3277079) (lf 846764694902669338) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 90119) (lf 3227943) (lf 936852081955274778) (lf 90119)) (node (lf 1318945) (lf 14630469660) (lf 1318945) (lf 1318945)) (node (lf 68723570810925) (lf 126458467762266) (lf 68723570810925) (lf 68723570810925)) (node (lf 1859683) (lf 1044959922079203408) (lf 1859683) (lf 1859683))) (node (node (lf 1646745) (lf 3440987) (lf 1044923081460269088) (lf 1646745)) (node (lf 3825541159) (lf 10604118046) (lf 3825541159) (lf 3825541159)) (node (lf 8486430125394151096454) (lf 124803965206540) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909411) (lf 792710506539778060) (lf 909411) (lf 909411))) (node (node (lf 5436088337) (lf 10604290078) (lf 7969876248729490063420) (lf 5436088337)) (node (lf 61026184060967) (lf 1035923578652377134) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854107422429315212) (lf 138003474464790) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 990910674807488526) (lf 811091) (lf 811091))) (node (node (lf 10805780631) (lf 917511) (lf 10805780631) (lf 10805780631)) (node (lf 93091568025198314593337364) (lf 963882476215304246) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232641372183) (lf 1022435873809694758) (lf 52232641372183) (lf 52232641372183)) (node (lf 1711436586065756220) (lf 855766396733440022) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1335435) (lf 3424565) (lf 120960775290906) (lf 1335435)) (node (lf 87650737709102135901454371) (lf 1026933971449659420) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 69823216672799) (lf 981896874993287244) (lf 69823216672799) (lf 69823216672799)) (node (lf 130307766132933) (lf 5903624713299868942348) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 24740957888523) (lf 3211625) (lf 990906278237306916) (lf 24740957888523)) (node (lf 15637815465) (lf 981871586225848350) (lf 15637815465) (lf 15637815465)) (node (lf 14564270279) (lf 1044959917515800588) (lf 14564270279) (lf 14564270279)) (node (lf 2056395) (lf 5903624714399380570126) (lf 2056395) (lf 2056395))) (node (node (lf 3422724115) (lf 918828887084204039) (lf 7969930296323065118788) (lf 3422724115)) (node (lf 105015105904783) (lf 927837188266770478) (lf 105015105904783) (lf 105015105904783)) (node (lf 113813078204559) (lf 124807857881114) (lf 113813078204559) (lf 113813078204559)) (node (lf 1859763) (lf 1044916484389945364) (lf 1859763) (lf 1859763))) (node (node (lf 50031738707979) (lf 8456634375) (lf 50031738707979) (lf 50031738707979)) (node (lf 9002857885867424759956) (lf 113262180548666) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691760790363645214744) (lf 846777891659677752) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3416479) (lf 990882088041611286) (lf 3416479) (lf 3416479)))) (node (node (node (lf 188423) (lf 3547567) (lf 990883188224344096) (lf 188423)) (node (lf 88255274414894044227608580) (lf 117656200593436) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8338874188302428700867) (lf 1026933972255146062) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777095) (lf 7010438364923710062604) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 918828891648401540) (lf 3391859) (lf 120957419896870) (lf 918828891648401540)) (node (lf 6862972516324592599178) (lf 1026907583976079390) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893214411) (lf 124804502077460) (lf 13893214411) (lf 13893214411)) (node (lf 15906676909) (lf 882783596853805070) (lf 15906676909) (lf 15906676909))) (node (node (lf 83572884127876) (lf 102263507337270) (lf 1044956073788506192) (lf 83572884127876)) (node (lf 11216124826914795094032) (lf 113261777895476) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14027448521) (lf 1022421579755667488) (lf 14027448521) (lf 14027448521)) (node (lf 8523800631) (lf 8560027921910960783380) (lf 8523800631) (lf 8523800631))) (node (node (lf 10478020867438799962132) (lf 918828887084204060) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 31339772813337) (lf 981886981670387770) (lf 31339772813337) (lf 31339772813337)) (node (lf 12765696388194831515674) (lf 1022431477239513148) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260687) (lf 990899680227917846) (lf 3260687) (lf 3260687)))) (node (node (node (lf 335897) (lf 3457359) (lf 846764697184600096) (lf 335897)) (node (lf 56628540203047) (lf 10603642910) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026932878649892996) (lf 117656200806486) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454227529) (lf 6789122472035066576908) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 113811198697611) (lf 3408255) (lf 990899681972748336) (lf 113811198697611)) (node (lf 130304812916909) (lf 119858310889516) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912724082829) (lf 124804502634516) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040714415) (lf 6936768483318561112078) (lf 16040714415) (lf 16040714415))) (node (node (lf 7895918115861830975622) (lf 13825064965) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3959840803) (lf 1035926878798266420) (lf 3959840803) (lf 3959840803)) (node (lf 981902380672499858) (lf 1022421580024102948) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443580633) (lf 990896381558767636) (lf 16443580633) (lf 16443580633))) (node (node (lf 52228882915351) (lf 126450682740764) (lf 52228882915351) (lf 52228882915351)) (node (lf 94905178115550791936065562) (lf 13825343566) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825364418639) (lf 138001460740158) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195163) (lf 120957016735770) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 155659) (lf 3391789) (lf 1044938474622779418) (lf 155659)) (node (lf 10625473221738958618640) (lf 1015836) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12685099188) (lf 126459138850916) (lf 12685099188) (lf 12685099188)) (node (lf 811043) (lf 1044959922616074328) (lf 811043) (lf 811043))) (node (node (lf 1006739467) (lf 3244383) (lf 6789194542823244169252) (lf 1006739467)) (node (lf 7046766629) (lf 918821191039942686) (lf 7046766629) (lf 7046766629)) (node (lf 4899528773) (lf 1022413881831981068) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 7010609501709550452748) (lf 614443) (lf 614443))) (node (node (lf 11879456911) (lf 86870478979102) (lf 936852082894962748) (lf 11879456911)) (node (lf 61026049777679) (lf 837765196658720814) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232238784583) (lf 124805307432986) (lf 52232238784583) (lf 52232238784583)) (node (lf 2023669) (lf 6936651393026784149524) (lf 2023669) (lf 2023669))) (node (node (lf 12416393365) (lf 1015815) (lf 12416393365) (lf 12416393365)) (node (lf 101716973740197) (lf 1026933971449659446) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 1044959919260631078) (lf 119311441649815) (lf 119311441649815)) (node (lf 69826975096895) (lf 82469680529430) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 1597603) (lf 3178809) (lf 127558113624090) (lf 1597603)) (node (lf 11476983971) (lf 113258154016796) (lf 11476983971) (lf 11476983971)) (node (lf 12819316894) (lf 1026932873548824652) (lf 12819316894) (lf 12819316894)) (node (lf 128108474179749) (lf 6936642381429482881036) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 42334217805837) (lf 3342697) (lf 6936768496512700645414) (lf 42334217805837)) (node (lf 3959791659) (lf 86869874999326) (lf 3959791659) (lf 3959791659)) (node (lf 15638012101) (lf 1022405085873045518) (lf 15638012101) (lf 15638012101)) (node (lf 1941613) (lf 990873291411587086) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 94566456066055) (lf 990910678431367236) (lf 14161191059)) (node (lf 131404458745999) (lf 981880384734838830) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781587041621250719886) (lf 16846127130) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389566565) (lf 6936696429023057936404) (lf 8389566565) (lf 8389566565))) (node (node (lf 85232590957989897477251082) (lf 10603446300) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 31339772796967) (lf 125356808634426) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384969) (lf 1022431476971077688) (lf 14564384969) (lf 14564384969)) (node (lf 3211529) (lf 747680007824130070) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1237127) (lf 3260741) (lf 7969786161343779700768) (lf 1237127)) (node (lf 99517413531813) (lf 125352647884828) (lf 99517413531813) (lf 99517413531813)) (node (lf 55530505183301) (lf 981902372551442516) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608413863) (lf 747674506507796492) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 43433863553039) (lf 3449251) (lf 7010609521500759752752) (lf 43433863553039)) (node (lf 90673421238059478307651620) (lf 1035914784170360862) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893198019) (lf 1022413882368851988) (lf 13893198019) (lf 13893198019)) (node (lf 7584211047) (lf 1044913185855062030) (lf 7584211047) (lf 7584211047))) (node (node (lf 1237015) (lf 8926167094) (lf 127558113624158) (lf 1237015)) (node (lf 797232803100295312) (lf 12080513076) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 941365585509941392) (lf 1022431475360464928) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023655) (lf 792714904586289172) (lf 2023655) (lf 2023655))) (node (node (lf 18144022454295) (lf 12080021532) (lf 18144022454295) (lf 18144022454295)) (node (lf 1405154423310975000) (lf 102262903799866) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 137453719216338) (lf 124809335242812) (lf 137453719216338) (lf 137453719216338)) (node (lf 3195157) (lf 936831192174034966) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1187975) (lf 3342673) (lf 990896382364074016) (lf 1187975)) (node (lf 88859811120685952419553286) (lf 963857187447685150) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217785703672605851654) (lf 119855224160346) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282160193960214593576) (lf 7969714092754625363980) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7600842263877932630150) (lf 3539327) (lf 7010609525898806263864) (lf 7600842263877932630150)) (node (lf 130303739076749) (lf 918828889500385324) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 1022405086409916438) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129454063665) (lf 7010609502809062080526) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1253401) (lf 1106004) (lf 1253401) (lf 1253401)) (node (lf 12148170915) (lf 981886979388424246) (lf 12148170915) (lf 12148170915)) (node (lf 12544308436063486623764) (lf 124809335046180) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1908921) (lf 7969930269934786052116) (lf 1908921) (lf 1908921))) (node (node (lf 52228882882575) (lf 12482723868) (lf 52228882882575) (lf 52228882882575)) (node (lf 9224227824150620029098) (lf 14630469716) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12913288357382577569822) (lf 1022435875822960708) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211553) (lf 120957285203994) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548899) (lf 3457327) (lf 120959030247450) (lf 548899)) (node (lf 10805829785) (lf 963882476215304220) (lf 10805829785) (lf 10805829785)) (node (lf 34638576148527) (lf 15435956326) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859747) (lf 127558583386206) (lf 1859747) (lf 1859747))) (node (node (lf 5033385995) (lf 3424613) (lf 792723700679311396) (lf 5033385995)) (node (lf 11342766245) (lf 918821193724297246) (lf 11342766245) (lf 11342766245)) (node (lf 5436416069) (lf 1022421578413490188) (lf 5436416069) (lf 5436416069)) (node (lf 1941707) (lf 7969849200743446724620) (lf 1941707) (lf 1941707))) (node (node (lf 14026940557) (lf 86868935032839) (lf 1044956072446328892) (lf 14026940557)) (node (lf 105015240155307) (lf 117659421818926) (lf 105015240155307) (lf 105015240155307)) (node (lf 52232104501263) (lf 124806381305882) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007219) (lf 792714901499101204) (lf 2007219) (lf 2007219))) (node (node (lf 14564139161) (lf 1106046) (lf 14564139161) (lf 14564139161)) (node (lf 103916265447573) (lf 1026938369496236086) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108004270019068102) (lf 846773495223779376) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 14093884496544902398014) (lf 6936696430122569564182) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 303109) (lf 3309881) (lf 6789140497428692369440) (lf 303109)) (node (lf 1351717) (lf 7516880924) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 8412679181188222074958) (lf 4765294659) (lf 4765294659)) (node (lf 8707908163813707907236) (lf 7969660049559096819724) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 81000834017453136398098436) (lf 3285391) (lf 8560118003799113007142) (lf 81000834017453136398098436)) (node (lf 11611234467) (lf 963857189192777758) (lf 11611234467) (lf 11611234467)) (node (lf 8560262142083443769540) (lf 1022420479036063758) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584194605) (lf 6936651389728249266190) (lf 7584194605) (lf 7584194605))) (node (node (lf 1220629) (lf 918829990421299246) (lf 990906280519008326) (lf 1220629)) (node (lf 8781505959783715651726) (lf 95665968349230) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712209) (lf 1022407286104293408) (lf 1712209) (lf 1712209)) (node (lf 7852564533) (lf 7969714097152671875092) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537319477275) (lf 963857187447488540) (lf 33537319477275) (lf 33537319477275)) (node (lf 65424767508519) (lf 12483280954) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564384921) (lf 1044959920468590648) (lf 14564384921) (lf 14564384921)) (node (lf 3326217) (lf 990893083158052886) (lf 3326217) (lf 3326217)))) (node (node (node (lf 139271) (lf 3211591) (lf 7010591498306157215776) (lf 139271)) (node (lf 6641602578041397330052) (lf 8322416668) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 125351842578516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394278) (lf 855760899175301132) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81605370723245044590043142) (lf 3391869) (lf 7969840213335401267248) (lf 81605370723245044590043142)) (node (lf 97318390292621) (lf 98967589650476) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698504331) (lf 1130506870495608852) (lf 14698504331) (lf 14698504331)) (node (lf 8523735143) (lf 7010483402019495477262) (lf 8523735143) (lf 8523735143))) (node (node (lf 84023517546404981246148614) (lf 7516635143) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 97318457376912) (lf 927840484922605620) (lf 97318457376912) (lf 97318457376912)) (node (lf 5704933443) (lf 124805307940896) (lf 5704933443) (lf 5704933443)) (node (lf 2023641) (lf 828743701605318676) (lf 2023641) (lf 2023641))) (node (node (lf 18144022421519) (lf 98964368424988) (lf 18144022421519) (lf 18144022421519)) (node (lf 1531963) (lf 119860458373196) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 1044938474623098940) (lf 14832853197) (lf 14832853197)) (node (lf 3326229) (lf 1044917583902130198) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1187973) (lf 3178841) (lf 7969930276531855818784) (lf 1187973)) (node (lf 783718705347707014) (lf 837756399626174494) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 118211393167559) (lf 126452293927014) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257833) (lf 7231862344203410636812) (lf 15638257833) (lf 15638257833))) (node (node (lf 1140973581) (lf 8925921308) (lf 990899682509619256) (lf 1140973581)) (node (lf 8707655931444491223180) (lf 7527082325669036064814) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 1022420479572934678) (lf 130306155323533) (lf 130306155323533)) (node (lf 974965) (lf 990896381156114446) (lf 974965) (lf 974965))) (node (node (lf 5972893719) (lf 14630821978) (lf 5972893719) (lf 5972893719)) (node (lf 837768498751226002) (lf 14362001462) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 52232775721043) (lf 1022413883576811558) (lf 52232775721043) (lf 52232775721043)) (node (lf 1024123) (lf 8560262109091584475156) (lf 1024123) (lf 1024123))) (node (node (lf 105014166282391) (lf 1026922976333217820) (lf 105014166282391) (lf 105014166282391)) (node (lf 1126004372998078634) (lf 1015892) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810641) (lf 1022431477910601798) (lf 1810641) (lf 1810641)) (node (lf 3522851) (lf 846773490995822618) (lf 3522851) (lf 3522851)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 120958627545114) (lf 155653)) (node (lf 104464343359630) (lf 13825064988) (lf 104464343359630) (lf 104464343359630)) (node (lf 68723570860077) (lf 14362312790) (lf 68723570860077) (lf 68723570860077)) (node (lf 1777825) (lf 1022435876628267088) (lf 1777825) (lf 1777825))) (node (node (lf 1384593) (lf 3342681) (lf 8560262115688654241824) (lf 1384593)) (node (lf 1384489) (lf 119857371365406) (lf 1384489) (lf 1384489)) (node (lf 127008023044291) (lf 1022395190134030348) (lf 127008023044291) (lf 127008023044291)) (node (lf 893027) (lf 6936768482219049484300) (lf 893027) (lf 893027))) (node (node (lf 3288473613) (lf 5637373959) (lf 7674701321951836094524) (lf 3288473613)) (node (lf 26941189349415) (lf 810743598760230958) (lf 26941189349415) (lf 26941189349415)) (node (lf 8117504253868195217548) (lf 1022431474689376278) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974931) (lf 7969885230639977381902) (lf 974931) (lf 974931))) (node (node (lf 5972959257) (lf 15435874311) (lf 5972959257) (lf 5972959257)) (node (lf 31339638464533) (lf 1015862) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254295) (lf 1022424878693253158) (lf 65426915254295) (lf 65426915254295)) (node (lf 2056379) (lf 747680004065935382) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1204359) (lf 3309873) (lf 972891874627551258) (lf 1204359)) (node (lf 3422855203) (lf 113255335444508) (lf 3422855203) (lf 3422855203)) (node (lf 69823216705567) (lf 1032316) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598678076773038304280644) (lf 7969633027961332547596) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 13624270987) (lf 3457383) (lf 990896382632509476) (lf 13624270987)) (node (lf 12416524453) (lf 927828392979054622) (lf 12416524453) (lf 12416524453)) (node (lf 7047159881) (lf 124809334849548) (lf 7047159881) (lf 7047159881)) (node (lf 1958059) (lf 990910674673270796) (lf 1958059) (lf 1958059))) (node (node (lf 1204243) (lf 11543085061) (lf 990900782826569796) (lf 1204243)) (node (lf 131404458762415) (lf 11677958190) (lf 131404458762415) (lf 131404458762415)) (node (lf 131405666967751) (lf 124807320944666) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056419) (lf 972858889278275604) (lf 2056419) (lf 2056419))) (node (node (lf 50029725442059) (lf 125353251864660) (lf 50029725442059) (lf 50029725442059)) (node (lf 134702322458773) (lf 8322416694) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108003719927611542) (lf 138003474677808) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3227907) (lf 720658410059857942) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1613957) (lf 3506491) (lf 6936723457217891975200) (lf 1613957)) (node (lf 88255274378863047984037892) (lf 1035945568885194780) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161584323) (lf 981897976786665550) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 5903633720499123699724) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 918813498284261508) (lf 3482023) (lf 990899681301659686) (lf 918813498284261508)) (node (lf 11745452171) (lf 981871587702292510) (lf 11745452171) (lf 11745452171)) (node (lf 5302214723) (lf 120955809325070) (lf 5302214723) (lf 5302214723)) (node (lf 8389500973) (lf 738668406630465550) (lf 8389500973) (lf 8389500973))) (node (node (lf 83418980732527781374738436) (lf 12080701492) (lf 972891875030270032) (lf 83418980732527781374738436)) (node (lf 62125695688745) (lf 102266661453876) (lf 62125695688745) (lf 62125695688745)) (node (lf 12396716465226540187664) (lf 846764697520144416) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023543) (lf 7231862348601457147924) (lf 2023543) (lf 2023543))) (node (node (lf 33537319477269) (lf 86869740339228) (lf 33537319477269) (lf 33537319477269)) (node (lf 93696104730988573316399126) (lf 8043744288718243676218) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765696389844703002698) (lf 891816086956720188) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162383) (lf 7969849206241004863510) (lf 3162383) (lf 3162383)))) (node (node (node (lf 204817) (lf 3457357) (lf 7674692299359418548256) (lf 204817)) (node (lf 1368103) (lf 98966650126366) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 1026938371241181270) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273498697) (lf 1044912086343434252) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 113811198713999) (lf 3539325) (lf 990896383437815856) (lf 113811198713999)) (node (lf 97318390243469) (lf 113261241024556) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124497688531386380) (lf 1022435872601735188) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449731119) (lf 6936723447322287325198) (lf 7449731119) (lf 7449731119))) (node (node (lf 118208171548823) (lf 13690830853) (lf 118208171548823) (lf 118208171548823)) (node (lf 3557187619) (lf 981883682330198068) (lf 3557187619) (lf 3557187619)) (node (lf 14430134419) (lf 1022418281489170468) (lf 14430134419) (lf 14430134419)) (node (lf 2007273) (lf 990895282047123476) (lf 2007273) (lf 2007273))) (node (node (lf 52231030448159) (lf 5637586972) (lf 52231030448159) (lf 52231030448159)) (node (lf 94905178124558541550665770) (lf 117661569302606) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825364451407) (lf 124809335259198) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293463) (lf 855771894291628058) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 155655) (lf 3260711) (lf 972880879511109658) (lf 155655)) (node (lf 18144022470681) (lf 15301640220) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570810909) (lf 14630649946) (lf 68723570810909) (lf 68723570810909)) (node (lf 827491) (lf 124809335472216) (lf 827491) (lf 827491))) (node (node (lf 1646761) (lf 3473755) (lf 6789149506826970382372) (lf 1646761)) (node (lf 7046766631) (lf 10604216350) (lf 7046766631) (lf 7046766631)) (node (lf 8486466154191170060422) (lf 1022405085738827788) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909387) (lf 6936804511016068513804) (lf 909387) (lf 909387))) (node (node (lf 5436219409) (lf 10603446279) (lf 990899682778054716) (lf 5436219409)) (node (lf 34637904994319) (lf 95665833558062) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854109071898083468) (lf 124804636852246) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811059) (lf 972855591146553358) (lf 811059) (lf 811059))) (node (node (lf 12416393367) (lf 1106032) (lf 12416393367) (lf 12416393367)) (node (lf 93091568025196665124454420) (lf 113255335444534) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441748167) (lf 124809335062566) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711436586065690684) (lf 936831191234068502) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 1597579) (lf 3506485) (lf 118753564753946) (lf 1597579)) (node (lf 11208532131) (lf 1035941170838618140) (lf 11208532131) (lf 11208532131)) (node (lf 69823216607263) (lf 112157702914124) (lf 69823216607263) (lf 69823216607263)) (node (lf 130307766132901) (lf 6124985642184786214924) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 42333143932939) (lf 3228009) (lf 990910676283883556) (lf 42333143932939)) (node (lf 15637881001) (lf 1026907583170641950) (lf 15637881001) (lf 15637881001)) (node (lf 15638012103) (lf 1022399588314824718) (lf 15638012103) (lf 15638012103)) (node (lf 2056363) (lf 6936642382528994508814) (lf 2056363) (lf 2056363))) (node (node (lf 1812127763) (lf 1026915279751708679) (lf 990906280384790596) (lf 1812127763)) (node (lf 105015105872015) (lf 927837189206294574) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405532684431) (lf 124808529051674) (lf 131405532684431) (lf 131405532684431)) (node (lf 1728691) (lf 6125039689778361270292) (lf 1728691) (lf 1728691))) (node (node (lf 85231410240267290920763402) (lf 810734797835190300) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9002839869819446395028) (lf 12482936890) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691760790363645214744) (lf 1022420481854636088) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3514795) (lf 738672808569372694) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 3178821) (lf 6789194540624220913696) (lf 319495)) (node (lf 99517413499043) (lf 1035947767908483100) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 1026933973194670158) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 990874390789013516) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1171471) (lf 3424627) (lf 6936804530807277813808) (lf 1171471)) (node (lf 1417261) (lf 1026907584781385758) (lf 1417261) (lf 1417261)) (node (lf 13758980291) (lf 1022405086275698708) (lf 13758980291) (lf 13758980291)) (node (lf 15906480301) (lf 972855590743392270) (lf 15906480301) (lf 15906480301))) (node (node (lf 810731505810817156) (lf 1089590) (lf 1044949469739335760) (lf 810731505810817156)) (node (lf 11216124826914660876304) (lf 12080283700) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14027448465) (lf 1130507970812559392) (lf 14027448465) (lf 14027448465)) (node (lf 7986798679) (lf 990883187419037716) (lf 7986798679) (lf 7986798679))) (node (node (lf 10478020867438799962124) (lf 94565516541980) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 11511025036863824265240) (lf 8486529196882861523002) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 104576584825607806998102042) (lf 972880880249536572) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293455) (lf 882787996645490710) (lf 3293455) (lf 3293455)))) (node (node (node (lf 598041) (lf 3178833) (lf 8560136014899087638560) (lf 598041)) (node (lf 88858040197222780681601030) (lf 918821190502891550) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 117656200904790) (lf 1630279) (lf 1630279)) (node (lf 62129454227497) (lf 6936696424625011425292) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 113811198828687) (lf 3441023) (lf 990906279042613296) (lf 113811198828687)) (node (lf 130304007577741) (lf 11543642156) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 1044959918052671508) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407076245678) (lf 7674638246268285353998) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 963853893275631750) (lf 13825515598) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3959840787) (lf 98964368916532) (lf 3959840787) (lf 3959840787)) (node (lf 46734814781461) (lf 1022424878559035428) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443580601) (lf 7969876226739257507860) (lf 16443580601) (lf 16443580601))) (node (node (lf 34636696870927) (lf 7516635164) (lf 34636696870927) (lf 34636696870927)) (node (lf 94905178124557991190806554) (lf 13825441870) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232641437727) (lf 1044959920871243838) (lf 52232641437727) (lf 52232641437727)) (node (lf 3277083) (lf 87967238717466) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 286731) (lf 3457325) (lf 882809985133166618) (lf 286731)) (node (lf 1297054836638056472) (lf 1032220) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 12685099180) (lf 15301738596) (lf 12685099180) (lf 12685099180)) (node (lf 1876195) (lf 15235514462) (lf 1876195) (lf 1876195))) (node (node (lf 1812045835) (lf 3318163) (lf 6936768495413189017636) (lf 1812045835)) (node (lf 3825606697) (lf 7896125284738862252062) (lf 3825606697) (lf 3825606697)) (node (lf 5436416071) (lf 1022418279878557708) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133264657432618) (lf 990895281510252556) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14026940559) (lf 963857187447488519) (lf 990910677894496316) (lf 14026940559)) (node (lf 91277957943850287122169894) (lf 112161863598126) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523106831) (lf 137999446966298) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056437) (lf 990874391325884436) (lf 2056437) (lf 2056437))) (node (node (lf 14563877013) (lf 1032197) (lf 14563877013) (lf 14563877013)) (node (lf 101716973740181) (lf 113257214492726) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415255) (lf 1022418282294476848) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826438225983) (lf 1044917583901573142) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 7158066364012550996100) (lf 3211577) (lf 127550328913946) (lf 7158066364012550996100)) (node (lf 12013854883) (lf 117653516222492) (lf 12013854883) (lf 12013854883)) (node (lf 105015844126878) (lf 963883575726997582) (lf 105015844126878) (lf 105015844126878)) (node (lf 134705543946405) (lf 7010429357724455305228) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 80999653353768227677749252) (lf 3359083) (lf 990888686185218086) (lf 80999653353768227677749252)) (node (lf 3154468899) (lf 8043744273325080887326) (lf 3154468899) (lf 3154468899)) (node (lf 14564335817) (lf 1022408384407977998) (lf 14564335817) (lf 14564335817)) (node (lf 7584194661) (lf 675618011176157198) (lf 7584194661) (lf 7584194661))) (node (node (lf 12013723795) (lf 95666437537838) (lf 8560262135479863541828) (lf 12013723795)) (node (lf 7010555477762724118670) (lf 1035923579323858990) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071971074416656526) (lf 15234482202) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8389566549) (lf 7010483405318030360596) (lf 8389566549) (lf 8389566549))) (node (node (lf 85232590957989897410068490) (lf 918821190502694940) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638441930791) (lf 126456320278586) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777879) (lf 1022435875017654328) (lf 1777879) (lf 1777879)) (node (lf 3227913) (lf 6936768487716607623190) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1368199) (lf 3293509) (lf 990888685782564896) (lf 1368199)) (node (lf 125905692598437) (lf 125352782102556) (lf 125905692598437) (lf 125905692598437)) (node (lf 55531042054213) (lf 1035945568885194836) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 792710503452590092) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81604190059559036492267526) (lf 3187075) (lf 7231970450385677025328) (lf 81604190059559036492267526)) (node (lf 90673421238059478307651596) (lf 86869741010974) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698537163) (lf 1022418280415428628) (lf 14698537163) (lf 14698537163)) (node (lf 8523751535) (lf 6125039686479826386958) (lf 8523751535) (lf 8523751535))) (node (node (lf 47832447049751) (lf 117653515976711) (lf 47832447049751) (lf 47832447049751)) (node (lf 97318457409704) (lf 12080611380) (lf 97318457409704) (lf 97318457409704)) (node (lf 1728595) (lf 1022435873407041568) (lf 1728595) (lf 1728595)) (node (lf 2023639) (lf 6936804515414115024916) (lf 2023639) (lf 2023639))) (node (node (lf 18144022454287) (lf 98961684070428) (lf 18144022454287) (lf 18144022454287)) (node (lf 12416622761) (lf 113263388508236) (lf 12416622761) (lf 12416622761)) (node (lf 137453719216330) (lf 138003474776124) (lf 137453719216330) (lf 137453719216330)) (node (lf 3227925) (lf 990910675344359446) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1253511) (lf 3424597) (lf 855771896439357472) (lf 1253511)) (node (lf 127004935774371) (lf 1026907583170396190) (lf 127004935774371) (lf 127004935774371)) (node (lf 98531217821732469624815622) (lf 1035953266943115364) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257893) (lf 990879888347234316) (lf 15638257893) (lf 15638257893))) (node (node (lf 7600842271574581174406) (lf 8926396423) (lf 990895284463042616) (lf 7600842271574581174406)) (node (lf 130304812884109) (lf 981879282807242796) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724033677) (lf 1022407285433204758) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510992464) (lf 7969840194643703595022) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1677910037) (lf 14362001413) (lf 1677910037) (lf 1677910037)) (node (lf 12148170899) (lf 13690830902) (lf 12148170899) (lf 12148170899)) (node (lf 12544308434414017740820) (lf 138003474579492) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1777849) (lf 990906277163565076) (lf 1777849) (lf 1777849))) (node (node (lf 52231030431767) (lf 918836583665713180) (lf 52231030431767) (lf 52231030431767)) (node (lf 1126004373065261234) (lf 15301640276) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14832836817) (lf 124809335308356) (lf 14832836817) (lf 14832836817)) (node (lf 3244321) (lf 90166262005786) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178801) (lf 104459913379866) (lf 77978150488493595035746308)) (node (lf 10805829777) (lf 1035940071326973980) (lf 10805829777) (lf 10805829777)) (node (lf 34638576148511) (lf 15436054630) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876069) (lf 5534662810227242549260) (lf 1876069) (lf 1876069))) (node (node (lf 9597722763) (lf 3457381) (lf 8560081973902582349860) (lf 9597722763)) (node (lf 11879653543) (lf 7896134291938117009438) (lf 11879653543) (lf 11879653543)) (node (lf 5973286981) (lf 1022424876948422668) (lf 5973286981) (lf 5973286981)) (node (lf 1941675) (lf 990896381021896716) (lf 1941675) (lf 1941675))) (node (node (lf 11879587985) (lf 86869740339205) (lf 990906279982137406) (lf 11879587985)) (node (lf 97318524510351) (lf 119858445107246) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644900102929465414) (lf 124806918242330) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056439) (lf 828743699054936084) (lf 2056439) (lf 2056439))) (node (node (lf 7969822190145161576596) (lf 112159112200268) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101716973625493) (lf 1035945568885194806) (lf 101716973625493) (lf 101716973625493)) (node (lf 972895731106496662) (lf 1130506872374657072) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 14093884496544365527102) (lf 7010483406417541988374) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 565253) (lf 3359035) (lf 6936714450018637217824) (lf 565253)) (node (lf 55528894275619) (lf 8322187292) (lf 55528894275619) (lf 55528894275619)) (node (lf 5033730115) (lf 963883577471844430) (lf 5033730115) (lf 5033730115)) (node (lf 9003056068993060733092) (lf 990873291277369356) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 95117487743115) (lf 3375473) (lf 7010609516003201613862) (lf 95117487743115)) (node (lf 12550774955) (lf 963857189998084126) (lf 12550774955) (lf 12550774955)) (node (lf 1663051) (lf 1130507969604599822) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 7305586271203111387150) (lf 8389501029) (lf 8389501029))) (node (node (lf 29139004497941) (lf 95666437783598) (lf 990910678565584966) (lf 29139004497941)) (node (lf 8781505959783715618958) (lf 837768490630168628) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843434573) (lf 1022408385615937568) (lf 62127843434573) (lf 62127843434573)) (node (lf 7852433461) (lf 990879888884105236) (lf 7852433461) (lf 7852433461))) (node (node (lf 15944730714125) (lf 981871586225405980) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638307680279) (lf 7896134307331279798330) (lf 34638307680279) (lf 34638307680279)) (node (lf 1777865) (lf 855787289937690684) (lf 1777865) (lf 1777865)) (node (lf 3195149) (lf 7010609507207108591638) (lf 3195149) (lf 3195149)))) (node (node (node (lf 204807) (lf 3227975) (lf 7969822190140798730272) (lf 204807)) (node (lf 8412490009117514285188) (lf 94568603549726) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115941660810297348) (lf 981902374027870294) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076843046387410583718) (lf 936825693675929612) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81605370723245044522893318) (lf 3416479) (lf 990895283926171696) (lf 81605370723245044522893318)) (node (lf 103915460059301) (lf 7896017206044386557996) (lf 103915460059301) (lf 103915460059301)) (node (lf 1679437) (lf 1022421578950361108) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 7674566188674247294990) (lf 7449927759) (lf 7449927759))) (node (node (lf 84023517546408279848181766) (lf 12482723845) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 97318323159184) (lf 963869282075836468) (lf 97318323159184) (lf 97318323159184)) (node (lf 5704933395) (lf 137999447474208) (lf 5704933395) (lf 5704933395)) (node (lf 2023609) (lf 8560117993903508357140) (lf 2023609) (lf 2023609))) (node (node (lf 34636831121431) (lf 102258474139676) (lf 34636831121431) (lf 34636831121431)) (node (lf 34638710399003) (lf 13691125836) (lf 34638710399003) (lf 34638710399003)) (node (lf 14832845004) (lf 1044959920737026108) (lf 14832845004) (lf 14832845004)) (node (lf 3162391) (lf 747685501624123418) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1253509) (lf 3211609) (lf 990906277968871456) (lf 1253509)) (node (lf 8486285992611741450374) (lf 112160789856286) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127007486189767) (lf 124805710831654) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638241481) (lf 990882087370522636) (lf 15638241481) (lf 15638241481))) (node (node (lf 2214731791) (lf 102263507337244) (lf 990906279579484216) (lf 2214731791)) (node (lf 8707709976289488486540) (lf 7600869301964008489006) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793800333) (lf 1130506870629826582) (lf 121509793800333) (lf 121509793800333)) (node (lf 958563) (lf 855762000834707470) (lf 958563) (lf 958563))) (node (node (lf 2214797333) (lf 15301910628) (lf 2214797333) (lf 2214797333)) (node (lf 1482805) (lf 14630469686) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 1022418281623388198) (lf 52232775721031) (lf 52232775721031)) (node (lf 1040507) (lf 120956211937300) (lf 1040507) (lf 1040507))) (node (node (lf 105014166282383) (lf 102262098051100) (lf 105014166282383) (lf 105014166282383)) (node (lf 1548349) (lf 1032276) (lf 1548349) (lf 1548349)) (node (lf 14832771233) (lf 1022435875957178438) (lf 14832771233) (lf 14832771233)) (node (lf 3178789) (lf 120958090608666) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 286725) (lf 3162407) (lf 101161378447386) (lf 286725)) (node (lf 855771900802154638) (lf 688156) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 68723570860061) (lf 14362329174) (lf 68723570860061) (lf 68723570860061)) (node (lf 1712289) (lf 124809335406672) (lf 1712289) (lf 1712289))) (node (node (lf 1646737) (lf 3359067) (lf 120957017243680) (lf 1646737)) (node (lf 2751782949) (lf 125354929586206) (lf 2751782949) (lf 2751782949)) (node (lf 127008023109831) (lf 1022398488668962828) (lf 127008023109831) (lf 127008023109831)) (node (lf 893003) (lf 7674638245168773726220) (lf 893003) (lf 893003))) (node (node (lf 5435957261) (lf 7516422151) (lf 7969849227131725791292) (lf 5435957261)) (node (lf 34637904994343) (lf 810743598894448686) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707800064226900869260) (lf 1022435872735952918) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974899) (lf 990900779202691086) (lf 974899) (lf 974899))) (node (node (lf 5973155865) (lf 917509) (lf 5973155865) (lf 5973155865)) (node (lf 33538661720085) (lf 1032246) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232641470535) (lf 1022425978204897318) (lf 52232641470535) (lf 52232641470535)) (node (lf 1711436586065756268) (lf 792716001010728982) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1335431) (lf 3195187) (lf 120960238354458) (lf 1335431)) (node (lf 2886000675) (lf 963883575726948380) (lf 2886000675) (lf 2886000675)) (node (lf 34638307647519) (lf 7896134317226884448332) (lf 34638307647519) (lf 34638307647519)) (node (lf 107598678076773038304280612) (lf 990869992742436876) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 909820592747806859) (lf 3539303) (lf 990899681167441956) (lf 909820592747806859)) (node (lf 15637749925) (lf 927828393113272350) (lf 15637749925) (lf 15637749925)) (node (lf 13490512069) (lf 138003474382860) (lf 13490512069) (lf 13490512069)) (node (lf 1859787) (lf 120955675066380) (lf 1859787) (lf 1859787))) (node (node (lf 1543675923) (lf 11543814188) (lf 891820484667686980) (lf 1543675923)) (node (lf 131403519221903) (lf 11677974574) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858267791) (lf 138001460477978) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056403) (lf 120956211380244) (lf 2056403) (lf 2056403))) (node (node (lf 50031738724379) (lf 125351842578439) (lf 50031738724379) (lf 50031738724379)) (node (lf 6936804533563976614036) (lf 8456732726) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 96763667791920) (lf 1777753) (lf 1777753)) (node (lf 3260675) (lf 8560009908611962896406) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1105927) (lf 3522875) (lf 7010510433512864399392) (lf 1105927)) (node (lf 88255274414891845003001860) (lf 117655261069340) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624729795) (lf 981897976920883278) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 6124994649384040972300) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7527046280383705464964) (lf 3539313) (lf 990906278371524646) (lf 7527046280383705464964)) (node (lf 12550758563) (lf 981871588641816606) (lf 12550758563) (lf 12550758563)) (node (lf 6107553867) (lf 124809334865934) (lf 6107553867) (lf 6107553867)) (node (lf 7315497005) (lf 846754799297970190) (lf 7315497005) (lf 7315497005))) (node (node (lf 83418980840614172431630340) (lf 98964972666932) (lf 8560262142076933308496) (lf 83418980840614172431630340)) (node (lf 11215841098488869093392) (lf 837768494254080052) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396716465226405969936) (lf 1022420480244023328) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8523800679) (lf 7969732111551181389844) (lf 8523800679) (lf 8523800679))) (node (node (lf 33537319477261) (lf 86869874556956) (lf 33537319477261) (lf 33537319477261)) (node (lf 1515577) (lf 963872582355566650) (lf 1515577) (lf 1515577)) (node (lf 12765696389844703002650) (lf 1022425979681292348) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211535) (lf 990896381692985366) (lf 3211535) (lf 3211535)))) (node (node (node (lf 335889) (lf 3490125) (lf 7969840204539308245024) (lf 335889)) (node (lf 56628540153895) (lf 8412526032412612132894) (lf 56628540153895) (lf 56628540153895)) (node (lf 1026930679425286276) (lf 1035945570361720918) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243913) (lf 6125039685380314759180) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 96217938911371) (lf 3359103) (lf 855780692532379696) (lf 96217938911371)) (node (lf 130304007577765) (lf 11543412780) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124496039062568972) (lf 124809334915092) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040911055) (lf 7305658328797149446158) (lf 16040911055) (lf 16040911055))) (node (node (lf 118208171532435) (lf 13691297868) (lf 118208171532435) (lf 118208171532435)) (node (lf 3959873587) (lf 8486529193584326639668) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 846766896543399972) (lf 14698569923) (lf 14698569923)) (node (lf 2007257) (lf 846758100114833428) (lf 2007257) (lf 2007257))) (node (node (lf 17044242358287) (lf 117653515976732) (lf 17044242358287) (lf 17044242358287)) (node (lf 94905178124558541550665754) (lf 119860592590926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232909873183) (lf 138003474792510) (lf 52232909873183) (lf 52232909873183)) (node (lf 3326231) (lf 936836688792256538) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 286727) (lf 3309863) (lf 120958896013338) (lf 286727)) (node (lf 18144022470673) (lf 15435874332) (lf 18144022470673) (lf 18144022470673)) (node (lf 68723570745373) (lf 14630748250) (lf 68723570745373) (lf 68723570745373)) (node (lf 843875) (lf 138003475005528) (lf 843875) (lf 843875))) (node (node (lf 7379454317793767374980) (lf 3490139) (lf 990883188492779556) (lf 7379454317793767374980)) (node (lf 3288670245) (lf 10604232734) (lf 3288670245) (lf 3288670245)) (node (lf 8486466157489704943750) (lf 1022407284762116108) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909355) (lf 7010591487311040937996) (lf 909355) (lf 909355))) (node (node (lf 9731956877) (lf 10604306462) (lf 882808887366418492) (lf 9731956877)) (node (lf 25841409253391) (lf 102266258800686) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695823) (lf 137998776385558) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 120955809284110) (lf 679987) (lf 679987))) (node (node (lf 14563877015) (lf 1015813) (lf 14563877015) (lf 14563877015)) (node (lf 93091568025198314593222676) (lf 963883575726948406) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441748119) (lf 138003474595878) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020088513050675347516) (lf 972859988789903382) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1335443) (lf 3424567) (lf 1044953867785797658) (lf 1335443)) (node (lf 11476967587) (lf 113257214492700) (lf 11476967587) (lf 11476967587)) (node (lf 105015911243935) (lf 8486466156383682871372) (lf 105015911243935) (lf 105015911243935)) (node (lf 134705812644037) (lf 6493920523659648335884) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 24740957921293) (lf 3260777) (lf 120957285679140) (lf 24740957921293)) (node (lf 8560118009301034123428) (lf 86868935475230) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027399365) (lf 124804099424270) (lf 14027399365) (lf 14027399365)) (node (lf 1663147) (lf 7305577264003856629774) (lf 1663147) (lf 1663147))) (node (node (lf 10134659219) (lf 1035922479140667399) (lf 936856480941473860) (lf 10134659219)) (node (lf 131404458746023) (lf 963865986091106350) (lf 131404458746023) (lf 131404458746023)) (node (lf 1071971074416656582) (lf 124809065988122) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9224480056518695862450) (lf 6493974571253223391252) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85232590831888008332066826) (lf 86865042718748) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9002857884217955877012) (lf 117660227125306) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549287205854838808) (lf 1022424879901212728) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3383707) (lf 7305658333195195957270) (lf 3383707) (lf 3383707)))) (node (node (node (lf 581639) (lf 3195205) (lf 6936768493214165762080) (lf 581639)) (node (lf 125905692565667) (lf 119855089664028) (lf 125905692565667) (lf 125905692565667)) (node (lf 46734412128323) (lf 1035941172449427534) (lf 46734412128323) (lf 46734412128323)) (node (lf 135805324288199) (lf 675616916227932172) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 25840603766799) (lf 3473779) (lf 990893084902883376) (lf 25840603766799)) (node (lf 26941055082509) (lf 1026907584915603486) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698520779) (lf 1022407285298987028) (lf 14698520779) (lf 14698520779)) (node (lf 130307430383788) (lf 120955808727054) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 98966046916740) (lf 442375) (lf 120960775340120) (lf 98966046916740)) (node (lf 97318524526761) (lf 117659824472116) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027432137) (lf 1022424878290599968) (lf 14027432137) (lf 14027432137)) (node (lf 7986798647) (lf 6936768486617095995412) (lf 7986798647) (lf 7986798647))) (node (node (lf 10478020865789331144716) (lf 11677319196) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11511025036863824265240) (lf 1026922977138868282) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 121510733439179) (lf 1022435875286089788) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326223) (lf 891795195900248086) (lf 3326223) (lf 3326223)))) (node (node (node (lf 598057) (lf 3211601) (lf 7674701306558673305632) (lf 598057)) (node (lf 88859811084653856798556166) (lf 927828389891850270) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687948871) (lf 8486529214475047567450) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282128667113555558440) (lf 7010483400919983849484) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 6420178585566483398790) (lf 3473791) (lf 990910677089189936) (lf 6420178585566483398790)) (node (lf 103915460010125) (lf 11543740460) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849485) (lf 124804636295190) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856913489) (lf 990888684574605326) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 963857191877664902) (lf 688133) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 92484965266054652776169490) (lf 12482723894) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 48933972254741) (lf 1022425978070679588) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443449529) (lf 990899680093700116) (lf 16443449529) (lf 16443449529))) (node (node (lf 52228882915343) (lf 8321941532) (lf 52228882915343) (lf 52228882915343)) (node (lf 105016045559987) (lf 13825458254) (lf 105016045559987) (lf 105016045559987)) (node (lf 69825364418591) (lf 1022425980218163268) (lf 69825364418591) (lf 69825364418591)) (node (lf 3490077) (lf 1044923081459761178) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 286739) (lf 3522861) (lf 936853181466918938) (lf 286739)) (node (lf 1297054836638023696) (lf 927853678659469340) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12685050028) (lf 15301836900) (lf 12685050028) (lf 12685050028)) (node (lf 1892579) (lf 16846127198) (lf 1892579) (lf 1892579))) (node (node (lf 1812062219) (lf 3514795) (lf 7969786163542802956324) (lf 1812062219)) (node (lf 7046832169) (lf 8412634118803669221406) (lf 7046832169) (lf 7046832169)) (node (lf 5973286983) (lf 846753702403866636) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 846753702068322316) (lf 1958125) (lf 1958125))) (node (node (lf 10805715085) (lf 963857190736281630) (lf 972880879913992252) (lf 10805715085)) (node (lf 91277957880799342247591950) (lf 113261375242286) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 52232238784527) (lf 124805575901210) (lf 52232238784527) (lf 52232238784527)) (node (lf 2007267) (lf 720657306387431444) (lf 2007267) (lf 2007267))) (node (node (lf 12416458905) (lf 1089662) (lf 12416458905) (lf 12416458905)) (node (lf 103915996995733) (lf 117653516222518) (lf 103915996995733) (lf 103915996995733)) (node (lf 118211661586583) (lf 846773493613166640) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093884496544902529118) (lf 6125039690877872898070) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 106501) (lf 3227961) (lf 6125057710773940551712) (lf 106501)) (node (lf 12013887651) (lf 125351037141020) (lf 12013887651) (lf 12013887651)) (node (lf 12819218590) (lf 981897974504915022) (lf 12819218590) (lf 12819218590)) (node (lf 9003074085041039229124) (lf 7231790286609372577804) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 81000833945388945089052676) (lf 3457387) (lf 8560081975002093977638) (lf 81000833945388945089052676)) (node (lf 3959808043) (lf 8412679154799943008286) (lf 3959808043) (lf 3959808043)) (node (lf 15638077641) (lf 1022413881966198798) (lf 15638077641) (lf 15638077641)) (node (lf 8389533805) (lf 5903633721598635327502) (lf 8389533805) (lf 8389533805))) (node (node (lf 14161207443) (lf 837765197128482862) (lf 120959433162820) (lf 14161207443)) (node (lf 8781505959783715651750) (lf 1035923580129165358) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071971074416623758) (lf 16845094938) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8389566517) (lf 7231844334202947633172) (lf 8389566517) (lf 8389566517))) (node (node (lf 18143888236565) (lf 927828389891653660) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638441930775) (lf 12483166266) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564384921) (lf 124809335210040) (lf 14564384921) (lf 14564384921)) (node (lf 3260681) (lf 990888685111476246) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1630343) (lf 3342661) (lf 792721501656055840) (lf 1630343)) (node (lf 125906229469349) (lf 126451354222620) (lf 125906229469349) (lf 125906229469349)) (node (lf 55531042086981) (lf 1026940568519524436) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 828739301008424972) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81605370651179753903570950) (lf 3219847) (lf 7305757426680649449520) (lf 81605370651179753903570950)) (node (lf 97318390292645) (lf 86869875228702) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893197963) (lf 846758100450377748) (lf 13893197963) (lf 13893197963)) (node (lf 7584211023) (lf 6493974567954688507918) (lf 7584211023) (lf 7584211023))) (node (node (lf 84022336846697872777953286) (lf 125353251864630) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 797232803100295312) (lf 12080627764) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5839167571) (lf 124809335013408) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 7969822183543728963604) (lf 16577781975) (lf 16577781975))) (node (node (lf 34636831121435) (lf 1026919677798285340) (lf 34636831121435) (lf 34636831121435)) (node (lf 12416622745) (lf 13690896460) (lf 12416622745) (lf 12416622745)) (node (lf 1126020867820241098) (lf 103360737558588) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3277077) (lf 120956346155030) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1384583) (lf 3473749) (lf 990899680899006496) (lf 1384583)) (node (lf 127005338443943) (lf 1035914782559354910) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821735768226848774) (lf 1035953267077333092) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608659625) (lf 720652912501719052) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7600842271574514024582) (lf 86863432089607) (lf 7969849224932702535736) (lf 7600842271574514024582)) (node (lf 6936768500368374268044) (lf 981879284283686956) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960662733) (lf 1022408384944848918) (lf 130306960662733) (lf 130306960662733)) (node (lf 13577312605488510992432) (lf 990895281644470286) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214797335) (lf 14362386518) (lf 2214797335) (lf 2214797335)) (node (lf 12550824099) (lf 13825065014) (lf 12550824099) (lf 12550824099)) (node (lf 12544308436063486509076) (lf 124805576376356) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 15638143161) (lf 936830092662407188) (lf 15638143161) (lf 15638143161))) (node (node (lf 52231030431759) (lf 927843783054671900) (lf 52231030431759) (lf 52231030431759)) (node (lf 1126004373065261226) (lf 15435874388) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1810649) (lf 124807723860036) (lf 1810649) (lf 1810649)) (node (lf 3277089) (lf 855775192826560538) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 120959432949786) (lf 1204357)) (node (lf 88521290481808) (lf 112157702848540) (lf 88521290481808) (lf 88521290481808)) (node (lf 69823216705591) (lf 15436071014) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139018789) (lf 5903597691702104670220) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11476770955) (lf 3506533) (lf 990893084097576996) (lf 11476770955)) (node (lf 12416524455) (lf 8412643126002923978782) (lf 12416524455) (lf 12416524455)) (node (lf 7047028805) (lf 1022425976460066828) (lf 7047028805) (lf 7047028805)) (node (lf 1958115) (lf 990899679556829196) (lf 1958115) (lf 1958115))) (node (node (lf 14027071633) (lf 86870479306782) (lf 990910678028714046) (lf 14027071633)) (node (lf 105015240155303) (lf 125356003328046) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364644899552838074382) (lf 103360737280026) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023651) (lf 846758097832853524) (lf 2023651) (lf 2023651))) (node (node (lf 32437673631771) (lf 112157702848519) (lf 32437673631771) (lf 32437673631771)) (node (lf 134702591025317) (lf 1035947767908483126) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108004270019068054) (lf 1022424879364341808) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 115457101795695841518534718) (lf 7674566193072293806102) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1155205) (lf 3391803) (lf 990882088712699936) (lf 1155205)) (node (lf 55528894308389) (lf 8456405020) (lf 55528894308389) (lf 55528894308389)) (node (lf 5570617411) (lf 963883578277150798) (lf 5570617411) (lf 5570617411)) (node (lf 9003074083391570215076) (lf 666609716973174796) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112711552835723) (lf 3408241) (lf 8560136018197622521894) (lf 112711552835723)) (node (lf 11611234443) (lf 963857190132301854) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 1022424877082640398) (lf 5302231115) (lf 5302231115)) (node (lf 7315693645) (lf 990874390923231246) (lf 7315693645) (lf 7315693645))) (node (node (lf 46731190542357) (lf 98964972421172) (lf 972886377472131142) (lf 46731190542357)) (node (lf 8781505959233624260750) (lf 12080037940) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418185) (lf 792721501991600160) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007269) (lf 720657310548230164) (lf 2007269) (lf 2007269))) (node (node (lf 33537051025429) (lf 1026907583170199580) (lf 33537051025429) (lf 33537051025429)) (node (lf 30239992635415) (lf 1026922976333430842) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777817) (lf 1022421581634715708) (lf 1777817) (lf 1777817)) (node (lf 3244301) (lf 990895282181341206) (lf 3244301) (lf 3244301)))) (node (node (node (lf 335879) (lf 3260743) (lf 990893083829141536) (lf 335879)) (node (lf 8412526037914533249156) (lf 774706005648179230) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115943860034904068) (lf 981902374833176662) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870067985174806694) (lf 972854491231764492) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 113809185431691) (lf 3441021) (lf 846773493277622320) (lf 113809185431691)) (node (lf 95119232770189) (lf 11543167020) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921869) (lf 1022424877485293588) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449927727) (lf 990879888481452046) (lf 7449927727) (lf 7449927727))) (node (node (lf 84023517546408279781031942) (lf 12483338298) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1466419) (lf 1026919677798547508) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 1044959918857977888) (lf 6107619411) (lf 6107619411)) (node (lf 16577798361) (lf 7010609506107596963860) (lf 16577798361) (lf 16577798361))) (node (node (lf 52229017165847) (lf 442396) (lf 52229017165847) (lf 52229017165847)) (node (lf 34638576115755) (lf 13691224140) (lf 34638576115755) (lf 34638576115755)) (node (lf 52232909938767) (lf 1022424880303865918) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211543) (lf 792721498568917018) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1384581) (lf 3227993) (lf 936836689732173856) (lf 1384581)) (node (lf 1035920284480454790) (lf 113260301500446) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127008023060679) (lf 138001326563388) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241449) (lf 8560027917512914272268) (lf 15638241449) (lf 15638241449))) (node (node (lf 3288473615) (lf 229381) (lf 990910677626060856) (lf 3288473615)) (node (lf 8707709974640019669132) (lf 810743596075876398) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 1130507970141470742) (lf 130305886822541) (lf 130305886822541)) (node (lf 958547) (lf 7305793436785970806798) (lf 958547) (lf 958547))) (node (node (lf 3825410069) (lf 15301640199) (lf 3825410069) (lf 3825410069)) (node (lf 29140480991253) (lf 15301640246) (lf 29140480991253) (lf 29140480991253)) (node (lf 65427317923927) (lf 846767996055027750) (lf 65427317923927) (lf 65427317923927)) (node (lf 1007707) (lf 1044956069761974292) (lf 1007707) (lf 1007707))) (node (node (lf 105014031999119) (lf 102262903357468) (lf 105014031999119) (lf 105014031999119)) (node (lf 33539064504349) (lf 119861129461846) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810593) (lf 124809335324742) (lf 1810593) (lf 1810593)) (node (lf 3195173) (lf 96763331870746) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 548869) (lf 3211559) (lf 855787287454646298) (lf 548869)) (node (lf 104464276177038) (lf 14362001436) (lf 104464276177038) (lf 104464276177038)) (node (lf 33538661785629) (lf 125358956118106) (lf 33538661785629) (lf 33538661785629)) (node (lf 120960776274080) (lf 124808529166416) (lf 120960776274080) (lf 120960776274080))) (node (node (lf 1384601) (lf 3391835) (lf 1044956070567280672) (lf 1384601)) (node (lf 3288670247) (lf 126454441230366) (lf 3288670247) (lf 3288670247)) (node (lf 7896134315035445444742) (lf 1022399588180606988) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 892971) (lf 990888684440387596) (lf 892971) (lf 892971))) (node (node (lf 3288604689) (lf 10603446277) (lf 990896384243122236) (lf 3288604689)) (node (lf 26941189316623) (lf 11677384750) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132620) (lf 124809334931478) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1007667) (lf 990906276760911886) (lf 1007667) (lf 1007667))) (node (node (lf 10268893333) (lf 1089648) (lf 10268893333) (lf 10268893333)) (node (lf 64325524299813) (lf 927853678659469366) (lf 64325524299813) (lf 64325524299813)) (node (lf 47834326425623) (lf 1022431475763118118) (lf 47834326425623) (lf 47834326425623)) (node (lf 14020088513050675347516) (lf 846759197344481302) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1204363) (lf 3375413) (lf 114355518177306) (lf 1204363)) (node (lf 3422871587) (lf 981897974504865820) (lf 3422871587) (lf 3422871587)) (node (lf 69823216672815) (lf 927853680941187148) (lf 69823216672815) (lf 69823216672815)) (node (lf 107598678076771388835266596) (lf 666609712409772044) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1155085) (lf 3178857) (lf 7969930278730879074340) (lf 1155085)) (node (lf 12416589993) (lf 963857187447930910) (lf 12416589993) (lf 12416589993)) (node (lf 14027399367) (lf 124803965763596) (lf 14027399367) (lf 14027399367)) (node (lf 1859755) (lf 1044956069225103372) (lf 1859755) (lf 1859755))) (node (node (lf 1812111379) (lf 11543830572) (lf 8560181070686570725444) (lf 1812111379)) (node (lf 96218744414351) (lf 918829989817319470) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405666967695) (lf 124807723647002) (lf 131405666967695) (lf 131405666967695)) (node (lf 1859795) (lf 81370168901652) (lf 1859795) (lf 1859795))) (node (node (lf 50031738740763) (lf 126451354222599) (lf 50031738740763) (lf 50031738740763)) (node (lf 9002857885867424759972) (lf 112162668904506) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106603545) (lf 1044959919931719728) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326211) (lf 6936714444521079078934) (lf 3326211) (lf 3326211)))) (node (node (node (lf 122887) (lf 3350935) (lf 7305658338692754096160) (lf 122887)) (node (lf 88255274414894044026257412) (lf 117656066375708) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14161600707) (lf 8486529207877977800782) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563297027211302) (lf 6936651388628737638412) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 918828891447050372) (lf 3359091) (lf 990910676418101286) (lf 918828891447050372)) (node (lf 12550758539) (lf 8486529181489698734110) (lf 12550758539) (lf 12550758539)) (node (lf 5302214667) (lf 1044959917650018318) (lf 5302214667) (lf 5302214667)) (node (lf 15906676941) (lf 855761998686928910) (lf 15906676941) (lf 15906676941))) (node (node (lf 99516071190675) (lf 98964502642693) (lf 120960238469200) (lf 99516071190675)) (node (lf 91882494582086001678942224) (lf 112162266251316) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14027448525) (lf 1130506871300915232) (lf 14027448525) (lf 14027448525)) (node (lf 8523800663) (lf 990882087907393556) (lf 8523800663) (lf 8523800663))) (node (node (lf 33537050976269) (lf 11543085084) (lf 33537050976269) (lf 33537050976269)) (node (lf 31339772813353) (lf 981886980865081402) (lf 31339772813353) (lf 31339772813353)) (node (lf 12765696389844702937114) (lf 936852083230507068) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3244303) (lf 855766398881218582) (lf 3244303) (lf 3244303)))) (node (node (node (lf 598033) (lf 3440975) (lf 990895282852429856) (lf 598033)) (node (lf 56628003266595) (lf 810734801861902366) (lf 56628003266595) (lf 56628003266595)) (node (lf 1026932878448541828) (lf 117656066588758) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454243881) (lf 6493974566855176880140) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 113810124955787) (lf 3383707) (lf 7969876242132420296752) (lf 113810124955787)) (node (lf 103915728511117) (lf 117659287601196) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124497688531337228) (lf 138003474448404) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16040911023) (lf 990883187016384526) (lf 16040911023) (lf 16040911023))) (node (node (lf 711652314142883974) (lf 13690830855) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3691405347) (lf 1026919679543509044) (lf 3691405347) (lf 3691405347)) (node (lf 14698569875) (lf 1022420480512458788) (lf 14698569875) (lf 14698569875)) (node (lf 2007225) (lf 8560136008302017871892) (lf 2007225) (lf 2007225))) (node (node (lf 34636696870935) (lf 125351036895260) (lf 34636696870935) (lf 34636696870935)) (node (lf 94905178124558541550600218) (lf 125358150811726) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825364451359) (lf 124807321206846) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162395) (lf 972865486348091418) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548871) (lf 3326247) (lf 103360401735706) (lf 548871)) (node (lf 10625473221738958618640) (lf 917532) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 103916399665325) (lf 14630764634) (lf 103916399665325) (lf 103916399665325)) (node (lf 811075) (lf 124809066037336) (lf 811075) (lf 811075))) (node (node (lf 1138699) (lf 3539291) (lf 8560036937906308562980) (lf 1138699)) (node (lf 3825541157) (lf 7600977379558972555294) (lf 3825541157) (lf 3825541157)) (node (lf 1646665) (lf 1022408384273760268) (lf 1646665) (lf 1646665)) (node (lf 811051) (lf 990893082486964236) (lf 811051) (lf 811051))) (node (node (lf 10805715087) (lf 927828393717252126) (lf 990906279847919676) (lf 10805715087)) (node (lf 34637770711055) (lf 837765193840148526) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523139599) (lf 1044959918186889238) (lf 44535523139599) (lf 44535523139599)) (node (lf 111830139851395718072385586) (lf 6789077440436839301140) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780629) (lf 1089660) (lf 10805780629) (lf 10805780629)) (node (lf 103916265447603) (lf 981897974504865846) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804250415303) (lf 124805710594086) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711436585663037500) (lf 120956345597974) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1597587) (lf 3522871) (lf 14764720154) (lf 1597587)) (node (lf 12013838499) (lf 113258019799068) (lf 12013838499) (lf 12013838499)) (node (lf 12819316910) (lf 963882478765523020) (lf 12819316910) (lf 12819316910)) (node (lf 134705812644005) (lf 6789068428839538032652) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 42333143965709) (lf 3309929) (lf 6789194543922755797030) (lf 42333143965709)) (node (lf 3154485291) (lf 86869740781598) (lf 3154485291) (lf 3154485291)) (node (lf 14564270277) (lf 137998238957582) (lf 14564270277) (lf 14564270277)) (node (lf 9224444023323630321834) (lf 7969660050658608447502) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12013707411) (lf 94565516541959) (lf 8560226106682844512324) (lf 12013707411)) (node (lf 131403384938639) (lf 981880384600621102) (lf 131403384938639) (lf 131403384938639)) (node (lf 936862535504150670) (lf 15235514394) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2007157) (lf 6789122476433113088020) (lf 2007157) (lf 2007157))) (node (node (lf 85232590957989897477251090) (lf 837756396002066460) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 9002857885867424645268) (lf 119859250413626) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1549287205720621080) (lf 1022425979412856888) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3178761) (lf 990883187553255446) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1171591) (lf 3227973) (lf 7674638256163890004000) (lf 1171591)) (node (lf 125906229436579) (lf 119855223881756) (lf 125906229436579) (lf 125906229436579)) (node (lf 46734412161093) (lf 113258154393678) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805324288167) (lf 720652908340920332) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 43432789811215) (lf 3252619) (lf 8560118009296671146032) (lf 43432789811215)) (node (lf 33538393350157) (lf 1035914784036143134) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980235) (lf 1022408384810631188) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 78071634018318) (lf 1957999) (lf 1957999))) (node (node (lf 98966248267908) (lf 112159112134710) (lf 1044956074325377112) (lf 98966248267908)) (node (lf 97318524526737) (lf 119858847760436) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027432081) (lf 1022425977802244128) (lf 14027432081) (lf 14027432081)) (node (lf 7986667575) (lf 990888684977258516) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302559) (lf 98959670804508) (lf 1302559) (lf 1302559)) (node (lf 1405154423445192728) (lf 1026922978078392378) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1126020867820241098) (lf 120958896332860) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3178773) (lf 990906277297782806) (lf 3178773) (lf 3178773)))) (node (node (node (lf 79791760605869320014184452) (lf 3244369) (lf 7969849211738563002400) (lf 79791760605869320014184452)) (node (lf 88859811120682653817520134) (lf 86867056181278) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98530627489893313900199942) (lf 119855224062042) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282160193960348811304) (lf 7674566187574735667212) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 7600770206283894702214) (lf 3506559) (lf 120958090985520) (lf 7600770206283894702214)) (node (lf 130304812884133) (lf 11543756844) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510062301381) (lf 137998775828502) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856716849) (lf 990893082621181966) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 963857191810515078) (lf 1089620) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12550840499) (lf 963872580610506806) (lf 12550840499) (lf 12550840499)) (node (lf 12544308436063486623812) (lf 1022431475628900388) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1908953) (lf 990900779605344276) (lf 1908953) (lf 1908953))) (node (node (lf 52231030431771) (lf 8456159260) (lf 52231030431771) (lf 52231030431771)) (node (lf 105016045559979) (lf 14362001492) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825364353055) (lf 1022431477776384068) (lf 69825364353055) (lf 69825364353055)) (node (lf 3178785) (lf 828752495148040218) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548883) (lf 3408175) (lf 972881979022753818) (lf 548883)) (node (lf 1297054836503805968) (lf 112155823800348) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1564735) (lf 15301853284) (lf 1564735) (lf 1564735)) (node (lf 1859779) (lf 127558584336488) (lf 1859779) (lf 1859779))) (node (node (lf 2885902347) (lf 3391845) (lf 990888686051000356) (lf 2885902347)) (node (lf 7046897705) (lf 918821192918990878) (lf 7046897705) (lf 7046897705)) (node (lf 7047028807) (lf 1022420478901846028) (lf 7047028807) (lf 7047028807)) (node (lf 1941731) (lf 7674701295563557027852) (lf 1941731) (lf 1941731))) (node (node (lf 11879456909) (lf 1026907583170199557) (lf 120958896291900) (lf 11879456909)) (node (lf 91277957943849737030778894) (lf 11677630510) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232104534087) (lf 124805710135322) (lf 52232104534087) (lf 52232104534087)) (node (lf 2007251) (lf 747678904554307604) (lf 2007251) (lf 2007251))) (node (node (lf 14563942553) (lf 1032199) (lf 14563942553) (lf 14563942553)) (node (lf 103916265447589) (lf 981902372551442486) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116066455) (lf 1022420481317765168) (lf 135804116066455) (lf 135804116066455)) (node (lf 14093884496544902529086) (lf 6493974572352735019030) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 172037) (lf 3277113) (lf 6493992592248802672672) (lf 172037)) (node (lf 8338730055520019054755) (lf 126450682986524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1597507) (lf 113258019848270) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229092) (lf 7674512144379207122956) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 81000834017446539126980612) (lf 3539307) (lf 990893084231794726) (lf 81000834017446539126980612)) (node (lf 11745468587) (lf 8486466131094915432478) (lf 11745468587) (lf 11745468587)) (node (lf 15638143177) (lf 846754801915494414) (lf 15638143177) (lf 15638143177)) (node (lf 7584194637) (lf 6124994650483552600078) (lf 7584194637) (lf 7584194637))) (node (node (lf 945853788350218387) (lf 11678031918) (lf 1044956072983199812) (lf 945853788350218387)) (node (lf 8781442908838841073806) (lf 95665834033198) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071970524325265550) (lf 127558583386138) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7852564565) (lf 7674566191972782178324) (lf 7852564565) (lf 7852564565))) (node (node (lf 18143888236557) (lf 86867055984668) (lf 18143888236557) (lf 18143888236557)) (node (lf 31339772698647) (lf 12483264570) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384969) (lf 138003474743352) (lf 14564384969) (lf 14564384969)) (node (lf 3293449) (lf 792716004097916950) (lf 3293449) (lf 3293449)))) (node (node (node (lf 57349) (lf 3162439) (lf 6936804522011184791584) (lf 57349)) (node (lf 125906229502117) (lf 126452159528988) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 119854284357716) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266394310) (lf 846753699786342412) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81605370723237347941498886) (lf 3375485) (lf 7674692308155511570480) (lf 81605370723237347941498886)) (node (lf 103915728511147) (lf 95669054717996) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698504387) (lf 1022420479438716948) (lf 14698504387) (lf 14698504387)) (node (lf 7584210991) (lf 6936696425724523053070) (lf 7584210991) (lf 7584210991))) (node (node (lf 84023517438318590189256710) (lf 126452763508790) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97318457409680) (lf 8043699249423435006004) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107603027) (lf 138003474546720) (lf 6107603027) (lf 6107603027)) (node (lf 2023657) (lf 990893083023835156) (lf 2023657) (lf 2023657))) (node (node (lf 52229017165851) (lf 98963563118620) (lf 52229017165851) (lf 52229017165851)) (node (lf 101716906541208) (lf 117661435084876) (lf 101716906541208) (lf 101716906541208)) (node (lf 137453652033738) (lf 124807186989116) (lf 137453652033738) (lf 137453652033738)) (node (lf 3293461) (lf 1044956069896192022) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1646727) (lf 3490133) (lf 990900780410650656) (lf 1646727)) (node (lf 127005338427555) (lf 102265185058846) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821735768159698950) (lf 125352782299236) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257865) (lf 8560009903114404757516) (lf 15638257865) (lf 15638257865))) (node (node (lf 1187857) (lf 98959536390151) (lf 990896383974686776) (lf 1187857)) (node (lf 8707709976289488486564) (lf 98967723868206) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301325) (lf 846759199962005526) (lf 121510062301325) (lf 121510062301325)) (node (lf 13577312605488510795824) (lf 7969849201842958352398) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3825410071) (lf 14630469637) (lf 3825410071) (lf 3825410071)) (node (lf 12550824083) (lf 688182) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 1044959919126413348) (lf 1761367) (lf 1761367)) (node (lf 1108019664322756792) (lf 990910675210141716) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 88521357582479) (lf 102260219002908) (lf 88521357582479) (lf 88521357582479)) (node (lf 1126003273486450858) (lf 917588) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 14832836769) (lf 1044959921273897028) (lf 14832836769) (lf 14832836769)) (node (lf 3326241) (lf 120957419438106) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 107758448312346) (lf 1335429)) (node (lf 1335331) (lf 112158508154908) (lf 1335331) (lf 1335331)) (node (lf 34638576082975) (lf 1015920) (lf 34638576082975) (lf 34638576082975)) (node (lf 59930162274341) (lf 7305550241306580729868) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 13624254603) (lf 3359079) (lf 8560118002699601379364) (lf 13624254603)) (node (lf 15637749927) (lf 8486430102297896402974) (lf 15637749927) (lf 15637749927)) (node (lf 5973352521) (lf 1022431474018287628) (lf 5973352521) (lf 5973352521)) (node (lf 2056431) (lf 990900779068473356) (lf 2056431) (lf 2056431))) (node (node (lf 14027202705) (lf 86870345105438) (lf 120959030509630) (lf 14027202705)) (node (lf 97318524477583) (lf 126455514972206) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300615) (lf 124807186710554) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023635) (lf 855765297221812244) (lf 2023635) (lf 2023635))) (node (node (lf 50029859676187) (lf 963883575726948359) (lf 50029859676187) (lf 50029859676187)) (node (lf 134702591025301) (lf 1035953265466703926) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076770979996205891734) (lf 1022431476434206768) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162371) (lf 7969714098252183502870) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1220741) (lf 3440955) (lf 8560027928508030550048) (lf 1220741)) (node (lf 55528894341157) (lf 981902372551442460) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356277955) (lf 963883578411368526) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 8559955859918876213260) (lf 1892455) (lf 1892455))) (node (node (lf 112711552868493) (lf 3441009) (lf 7969849215037097885734) (lf 112711552868493)) (node (lf 11745452195) (lf 8412697169198452523038) (lf 11745452195) (lf 11745452195)) (node (lf 5167996995) (lf 1022431474152505358) (lf 5167996995) (lf 5167996995)) (node (lf 7315693613) (lf 675618015739559950) (lf 7315693613) (lf 7315693613))) (node (node (lf 46732801187861) (lf 12080021509) (lf 120959567380550) (lf 46732801187861)) (node (lf 1450033) (lf 927840484519755828) (lf 1450033) (lf 1450033)) (node (lf 62127843418129) (lf 1022413883174158368) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007221) (lf 8560009907512451268628) (lf 2007221) (lf 2007221))) (node (node (lf 33537051025421) (lf 1035914782559158300) (lf 33537051025421) (lf 33537051025421)) (node (lf 34638307581975) (lf 102262098264122) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 882808887701962812) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 846759199626461206) (lf 3260685) (lf 3260685)))) (node (node (node (lf 598023) (lf 3293511) (lf 7010609512704666730528) (lf 598023)) (node (lf 8412526040113556504708) (lf 95668115193886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 981902374967394390) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 120955674509324) (lf 1908841) (lf 1908841))) (node (node (lf 96217938927759) (lf 3473789) (lf 8560136023695180660784) (lf 96217938927759)) (node (lf 103915460059277) (lf 963864884029079596) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388872717) (lf 1022425976996937748) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735119) (lf 720654012013346830) (lf 8523735119) (lf 8523735119))) (node (node (lf 87421443301523) (lf 102263507550266) (lf 87421443301523) (lf 87421443301523)) (node (lf 3691421747) (lf 98963563380788) (lf 3691421747) (lf 3691421747)) (node (lf 14698602707) (lf 1022408385884373028) (lf 14698602707) (lf 14698602707)) (node (lf 16577798329) (lf 7674692292762348781588) (lf 16577798329) (lf 16577798329))) (node (node (lf 34636831121423) (lf 112155286749212) (lf 34636831121423) (lf 34636831121423)) (node (lf 34638576115739) (lf 13691240524) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825364451415) (lf 1022431477373730878) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227927) (lf 828750296124751898) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1646725) (lf 3277145) (lf 990910676015448096) (lf 1646725)) (node (lf 1035923583082487942) (lf 10603888670) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 118211393151171) (lf 124807724097604) (lf 118211393151171) (lf 118211393151171)) (node (lf 1049465172316979368) (lf 7010510422517748121612) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5435957263) (lf 1105948) (lf 120958627856440) (lf 5435957263)) (node (lf 8707709976289488437388) (lf 8043591159733843034158) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629901) (lf 1022424877619511318) (lf 130306960629901) (lf 130306960629901)) (node (lf 958515) (lf 7674728318260832927758) (lf 958515) (lf 958515))) (node (node (lf 5972893717) (lf 15435874309) (lf 5972893717) (lf 5972893717)) (node (lf 33538930286629) (lf 15435874358) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232775720983) (lf 1022420480646676518) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007675) (lf 1044916484390502420) (lf 1007675) (lf 1007675))) (node (node (lf 87971601760398) (lf 102263037575196) (lf 87971601760398) (lf 87971601760398)) (node (lf 68723570860085) (lf 125358687682646) (lf 68723570860085) (lf 68723570860085)) (node (lf 1777873) (lf 124807858077766) (lf 1777873) (lf 1777873)) (node (lf 3227941) (lf 846777889042399258) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p34132 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x233c3d9806e8fef21c410888470fed49c62a1927100dd49de03792770481226644c88d111b94a8e0c5808ca4cf085493385aca54321e43edc8d30fb54a7e2de808ca503065494048c991b62324387529d80de1ecc467881f06914a6e1088c5d98ba1f7a94bd29702864a6643d87d191aa1f4294bc49b0b5d4a5603780b325271eec3d852919046224c3e5527d824a055a5d2c18d02cd2ce693e8ba516714a3e93f8c22a51b23ac416c8d110594a2e39c88cb91a2232c38752898b5e1f1c43ec8cf10f94a1e3f7928591a61f0a933c87d18bb233c3f94c439886499c62e4c438bbe17a4621527fa4fe2eda5d2c419174921b643687bb91aa1eea941c1972503046c046527f883a2e0a93ec41d08422c2a93dc11d011930e62ef85e3187149e6037824324ef1ff43d852758b5e1ed603787b510fd49c693887b2a4e721f4938c8cf10dd49be1bd83d68fff233c3ff526d82260232935c199011949a6392871b0b661672933c5e3187949961738412a4c7457439986850f0921161f388450b9549862af8447090d497e1468240908b2114424888ea4bb047c04651938efe06948c9525b90922112451c8c3114547ce3bf841d23e5496634c86950a5a17fc2cd48e591ca20ec3cbc77b0f2e1c141f15257a30e235a8fcc60d23f149563a286d90f29494e08880eea4a311b4321524f89921402926c4b10119492e1ba8377244d1f9e46987e6a4931fd4923c7b500dd20d646788349073224c41c48858da622128fac7ad0f2923663698794916b22d434947a98f5223623d6c77d11ca23a43d687a911ae221c8fa86850f15482e3be84c10d82482a90ec0eb0a6522163be86fd243a22143ca87ad0df2235c3c2524591ce221290ec77d0b8e1714345921ca3071e0c26c918324891e6e3bd879aa48b1e0c16383f6a4871b7c3cd524182a63f1a91fc7490f311bf63bc88e511d21eb43d488d7110e171c2e286850dfa1e121abc78322ad0d4e1ab808306a516863c191608b37168438f859aa47b1b843bd8749084e1e5a268c4d509a200ca91dc77b0f0a47fc91cc77b0e8a1b643cb46478c1a191a91bc6150dca12143aa865ca46b132490652338d821e3e399878ea4630a7c14c86369167185430c827a911b1a4c46b88e711651eae3d5888ca45f1b04916c5e30ef648ac3c288d70f5a22144729178a457178c26286df0ef61be437e8795230a170a914c8db110d489e26c84d70065132e26784cb006548963ca9185a30a221a911c31d06b148863308644a43f47f4475521d8e061e5290dc6170c3200ca90cc7470bd21e5290bc8df10c7230c43152158d7214ec25e80b109c5484e37a921191b2236c45e520fa2b222ea906c6cb238d482e47487a9110e23943d688d70f0a1bf42e152098da6481e3bd8796a40b08cc140520381d60b042168338a403184c36491c6a3ff47b447251fd91a222828fdc2af06820c4a8fcc46d0c8d47de08b8358a3eb1df42e186fd0f1147ce1b283e2a3e30ad41b283ea8f2b1dec3ca51ef910a47b647388d69033230c40c51eb84f21b9c13e51e980a609e4373919e8f6b22e43da51e7887e12221d7c041053208ac12e43a5874a1c641d751e580a60a6c18e8278818300f417380c0a3c705ec0938141042647863e888d50fe106c62af85d0835f06c400881aea3bf040410751dd826204bc39651db86de0fc28ecc03f0e7e053a291c4a70a4615428ebc7210e5616628eac03f032202328ddc651095646ea329c6150ca61aba8e9c74107514746115825aa39f1cfc1d451cd80aa11142648486a3970a6c14c82f6a39312942538500a38f1e0c15d86aea38b13243575035850e0a3481a51c3807a0bc427c80c4a377014c8dd51c180a60a74046503ba0760b8c82651bf85260f2a8dec2b70d96133435751a1a3420d128ddc27d0062122a8dcc195043946de02a84ab011946d6339825ca3670b9c1ad51b18f0610c28d7c39d0e7a09728d6c3d723571cfc1d651a9872e0f5a8d3d1a301861b2c17b51a5822a08728d1c03d0181468640e87fd91aa1ff28ccc0532331467e14c919e8003004c00082410d7e09128cfc053045609f28cec31d232d466e029829d233309f400f808ca32f014c14d827e90af234c42b454d8a9a02323c6c7ad11ae1e328cac7791076210c3d687ab11ae22342e285c70dfa1a143c6519387d21c342e45191896a02328c7d18f0f1a235c3d6883b118e0f8c347870ea31f1a0c343883f8e1e0f8c46588d1107d4636096814c8b9f1e042e7518b8dd214da8c4c7530b6e16628b1c55f0f02458c2eb84d70911461e473883aa30b1ea447451838e56175a8abd1570bad460623f8032a2ff03ac19c516b8c161ce435f916aa2fb0dbc1d6517b84020c840ff46358c2618d28bcc77b0dbe13143ca87030b8545de3c5868707c545d63c0855f0b9f134c2e7516f8f02458a8b4c7350d8610243c3483d8ef645bc3d688d722d220f43d488e90f321e6c37c86810f0d45a61f286ff22d145ce474917191b620f28b7c77b107623941f287050f3145b61b083e2a2d708fc313516987ce1a1c3c351678ef6221444387ad0f52235c47487850d021e528b2c7c311a621aa8b1c4d322c3157c2eb515f86ea09f28aec77d0aae170a8adc43f094a1cf4232515991ce23928abc5650ace00ca8aac4450919311e36886d5188d454e040808706b5) (ReplayFast.packedGroup 6 0x48fe26285c2a44315bc42a888886971ec4406834aa3f7166c2cc856302cd47c622a8622a3c7044407951b5855e220a297c6a10a5d46ce21f848aa35f1e7c3d3515d89824572450c035114121163bf8844a3530a8c8da518f8ef2463a8bbc77922ed469e02792e28b7301cc2dc51938982464a8bcc77924c5458e0da91e2a2af1e048ab4f2b807a469a473c74b24a1236e15191ae91ab01548b148d38bc645e2468c60d259d233e3c192a89077070c41d48cd8efe3caa463c04924f9230e30692a491830a9c94048b98ef64aba45bc03924bd22d60c583d691631b5c8fd48af883247c2456c77b247d22ae15191a8913f045c8d943e78efe0f9a311c60b0c45050601b81408c87183432142478072091a121c0390485091601c8244848300e412044598076116222bc03b08ad116e01d845a816f00d405b40b3806a02ca05ac035016902e601a80b882b301240ac41578092055a0aec04902b9056e024815a82ab01240aa4145806e0512069c04701a5035e02380d681ab011c06a40db808e036a06cc04701b109b6025826c84df012c137426b809609aa22ec03b08b9092601c824884e3012c1384143806e050a238c04d08e111ce026847288df01342374477809a11da23ac04d08e91e663bd87988c8b1834322481191b6204244bc8db112d1ede47387b6912b239c44f47a591721e92428c8b910a1202e45c880a900322e440047bf91721efa449c8b91159208645c88208f9322e43e4485d917221723d1c8cf0f45216e46788aa909f233c4274809919e20223efc8cf0fbd1f4e46787d29093233c42d4229909208a2417c849105d2056424881490ef225443b4865912a21923f6c8950fd9220e46188b490e7230c460482991a220a242ac8d110e5211e423885490e3211c4584861908e220a426c84710e1209642388609047224c457480d9126208a402c8931019200e449880286db23541b647a191aa1e823fcc8d510991fa646a87e88f3f234c3cf47b991a62012387c8cd0e1d1ede463870e8d2722dc349436d904a0db2114c7f9045101be3dc806e8f631edc03747af8f6201ba3d3c7af00dd006e3d3801a8f4b1e9400d47a38f46006a3d0c7a10035221e368860d24411c362f38423034e0f94386877b07ce1a44382868d0f3a23a446d88870b95490e3bd924287c71dfc1f143eb8efe0faa1f2c77f07c90fa63bf83e88f0b1de43c2478b8ef21e2a3cec77b0f39171e3be85c68b971df42e545c38efa170a2e2c77d0b8917263be85c88c4b182c31246278c16189a964c05525914b2e02a92caa58f013c9634ba580a22e92929c04f24a5498602a9260a40b014c90251e9853247a28f5c05323d5030608b80c0a463184c91851e780aa479a901c6e92405486636f9218a2c31e048b041b18f0206c28edc78323b5474614c91d0a3770a7c8dd51c38232470a13cc05304f109ee029827a84fb014c13e428180a60a02245c0550915123602a848c89130154244448780aa121a8aac05522a909fe029827e84b7010412d515f80a6457a2e9c7810ba517463c085d087f31e0c1fc45d78f02175a2eac7810ba9031e01e80c6818700f406142378c3208da224c6170891053601f814c829300fc0a440f1809e03c207ac04f01e9197630a865ca31b00fc8c6416980a205a20b5c05102d505be028816e82db01440b640f3809e03ca076c04f01d903be02780ee818b00f406240c9807a03220a5c03f0295059e0288166829f00fc0a746378c2618da31dc6130c75196e30a865a8cb3185432c46578c2a195a12cc04104b10986020826084bb010412e425f8082097a231c04308c51186021846088cf010c233446580861192234c04308d10fc63c183f087e71e0c1f943f58f060fd21fbc78307ed45a63bc91688c73184c31c463d8c2618f2966c04f25992f263bc8bc898e31de4638402580820092459c0531165456e021915a8f3f1e7c00d52e381da0284970c0a30d5d4b7e03781410fa21ec296ecc1f16460d0457652db8916185c223872ca5b31cb409b92d2a5af1a9c16382c50e5a4b562b0856300654b4e35392d2a52f05fc01d9296a5a71a94052921aa5a342c486583b71f654b3e36c8644a59b044c29092c6a597147c964c44509114b1e05180eea58b013c029833697931df43bf8bc8a58717b461e46bf8d7e08fc1684c718efa1dec63852bda57a4b0602a859a98e7182c3068c7298cb1d143a38c64a57f4544856861d226916e60b185b9257d2cd637086d916694af63a9859b257a167295fc7530b36167425392bd888e122295dc4d501ce029294fc5bb253d4ae60da81c11cbd4ade2dc859a804b01d4012825c9d533b0470e81bb1d513a767b6901d03763a723c6c7790f1946668cc8334a56b183436e874d04d219128f6c77923d94ace39886bb0f0f1de43c348139186204a958c4c522b945f60dd8d10a2db00fc020873f22f93f6e7ee8f2d0376399a3c4c7790f113cae15a916c9ccb3f6c73281bb1e550b5e16b86aea55f15742ef85c4a3db1e1c472d1ed11c921a646188689cd7177c3ca4e57907639ac0dd8fe0907706d40e08e568f1b1e3441d52978ada4a5a2c5c58b0e594ab61bc872ca5570a146c85293a52601ba954c31b06420fe2450c06f252602e2433c8a111a2219a44dc8c311351f0e02388d30f860352953c42916d94a9636c86428f67)) (q (ReplayFast.packedGroup 6 0x95c36482f6a8b7516c12b8b1ca8b7516c58e4897912e22f2a46d159240d231640a88c4a9171b1c28085090c6a046433e867b011952263308622a90f1c7c3bb5485880a2732a41c73507fe1e1a9b6c6c926d94e363c1938c914b1ccc3c2482fa56a09a4452882f07854c0e33c93030cb9520609981350eb950a6a1484608ebb1da43ae872ca8ff00b4013816127c551f68ee9460a39b122c24391cd277d51ee0b59479826a04cc3965477813604348d180c3108203b4a3ac4c90dd24e4aa39c46f28e320943e6546f805a07dc9a4546da8b21e9aa35c56d28d304940a254678d2a1a84282450b8a161a64281546589fe13b435747f782121fdc2a0546386ea0b141fb543f892210e40a1943f08ad51860c78148a8bf0cbc9c9545d8c8209b2a2dc6c90c6d203e320826d08ea209440751c588ca118436391c4a8b31f6c3dc815504d6073c18080eca8af00d408287a6a8ab12c429086af0c5213c423154538c9a163c24554518382050aa27c127036a050a11ec23d08b551363a0863ca89720943f245358ada10e422b452f8a5e14d27e6c04d00923f32a24c7b1101a0d1a332c04b00720884332826d0f721fec3d38669048550aea1587faa88f115c42387c0a75f021c9d7544582aa00541355443854e0d62a20c6950d42141a9c9c6cb272550fe42387d8a4f306544554665807219943309278a7ff1ad49ff543d892e1ecaa1dc08b06b150e634c86ad05ed13e627484f90d5d50de1478039009205dc923543582fe04942c08158a867018c03283cca8631494078542f89e6046401580c2a85b228c387542b8f7209b2a14c547090d509e0928142a84b08bc12e43a3854a00b48ee83a3284718bc12e5421853209e2a0fc141002202caa0ec59102d5506e3188464a83313bc2305417824e06ec0a1541590061f5aa09c3b7044209baa08c7bb0f89503e0a093c102ad503640187e281af024406b462d8c5a1192420c09b021a03ba3cbc77f2816220c42088ed0f2d502e380870b2813481ca03d17307c5501604e81190185500e26985d6a3034b549f1859902ca4602a00c2a104b94ffe9098784a7fb0a8c12d524d808649329fdd24700de1f844128159002e11ba9fcc49f021249c29fbc42f01d610c29fac55f0b394fce3409206a7e3226431153ef825605529f6c0fd01f6413a9f5c09501a94fa608480ff1da93d0e01b803b00723d0a9f3c49f1c1119c63d888230ce14f96681857f1c0d4f8e96a859ca62b1cd498a53e18e8a48e490f88c2a7bf1c849eec72b0b3946ce25291b2a7b7088412053d985c6096a9ebc32127ab04441a853d38816271a9e8d38708522e029e7c40d279b1b0c3c553cb8326053a9e4c2bb07e94f1e3999386a73f15549cf53c586ee0fda9e1c18902d94f063e887dca77f1b9435753bd821a03229ddc6e10f394ee609f8388a76f0d7c9b353b58522491a9d9c40d25d31ccc974538f8d7a4e3a9d8c7bf0fa94ebe040835886db0db43d753ad898213929d5c13f0ae523be47793a0a7531b043c546fd833e1bf49d253a7810205229d2d3a117014e8e3728755090a195a9d0c42911594e7e1af88caa73b1a441f5539b87fe23329ccc7630cad4e5e3998788a72b0adc19c5393856e1aba578c6c115e14e462ab85c4a71f1154313538d86de4b5c8ed538b903e4e2641a83d0a70f1e148ff8798a70b4b5c1fb53838eaa1cb29c0c54726ff1324994c6e526514df6363937b8e8218d29bcc73d26394dde04d803296bf1cd43998b5e96671b8459952fb8e6a4bea8cac405232a1c329bac35f0e6a4d9a9b9c6c3081a0b429b8c6c125d54dbe0c38166a6db095c31b4af18d862bc29b5d21f25694da63aa8658a6cf18343a688caa6cb0dbc1f951b58dfa1e62371c6e323694d8e16383f4a6c3197c32c535f88161cd43c4535d83a207547e1535b8d061e129acc7b711ad4926924820ea6af1ecc3e353558d5a0bea9a9c36507c92f460c6816c968b2d145b583fd17a12d16205840516894d4614e827ea69f06741f2534d86de0ea29a5c2ef0d5d4d260c48166a68f095c9a2c6c90c794d0e3638464a6831ba4357456f8aaa15ba99fc2bb07e14cf61b7872ca67723a43d48784a6731aec99bc7310f094cd605080f4a6670aec8ed5331813a468a997c24b05ed4cb62ab9320a4bf133492f531d8ea24c72995c4df11c21fb40e55329890a14b2993c44308c1459e8b385c30d0a1a2c3c291ff0f294c9639d88caa6431ccc8bc91670b8623a49905323a2b2170c990c68b0f294c7e32f846b0cad4c76339930d8cae196c34a86e724624c3413c531ba3fe1e1a98cc6e70cad4c5e1178258a62b04fc205857326271e1c988c87711c14c3e36686aea61b08ac31b530b887e121a984c78724ae0f9243ac86310e94a960ce92a4a60f1aec9165305853e09e2981c23304f14c061c9814aa5ff48a42e152fd88d614b297dc40b0f0d4be622b884700dd117e363845f0c694bde160833ca443115491052f58316059a979c2a707ad4bc640687b0a5df06440a551f18d7a47c2910d22122b94bb6474922922b94bae8f78786a5d31b0c3c35179a4521ea48bc52e78f421f12972c15925c71f6c3d352cf8a8e132429652af8d821e12952c2b525494aa6360926323de1e12952c4050f0e4a0692b83e6a4fb044c07952638aba13042e1525f8bb21752928c2a90cfd) (q (ReplayFast.packedGroup 6 0x12c423255e18956122aaefc259298a0972aeec1bb1d060454aecc4fb018555aeaec8e82a8470a0cab590cb0316508c1eb55db80460074256927aabb3136caeac1150185574e2bd90dcaad70a3c849829721be365c6cd8283005a0a24858827d0c9e51e439f956aab9f1db4a3c51e1828247841075423ab9e04d46cb8d9b284642c414295d32125508e0c595d521be573c09681330506365c6cd864f284646b2aebc11523455756ae781351b2e366c14882972126432cae9c7510721573e141802d2b9e437c14595c8ab9f365c6cd95cf0e7e51e2ae8c0ef1dd1573e09681330e221d7c1d455cd89b6137cae5c0c31d05508e09a802d28f20e44a1155c984fa42c2ae3c1d31ff157162b695c388c2434aae0c43f094a1182adfc10509be02d2adec093016956ee249846ea53705d40e8929b02ad56e6155808c879f05dc14b8155079e56de41c87e2ab6b435c2928ee8ab67024407c80d482d351e40b455b18fe2085aad7cd971b36073c0ec95ada8ee3ba2ad5c09b021a030aad4c58908dd569e09681fd02d15696420842d2a1d568e15291b69243075c7fc491f9242247c04655a185120a14865839b212550f6026943cab3f0074011808cab3b08bc1bc51d9a3b205221ced1dd02910e461ce83910e59566e24985110a81507e3dd941eab3301240e89248a3b347648ee559789f61182acac7530ea2122a97cc04d08724be2ac9c39104b956460a58393073e1cb2ac7c1dd29d556362a5929eab171b9432c544f82f6513a04ec09d013e1abaac4c63108c5561e28a81e101a9506e258941aa96b0a64a5a55858a260352ac1c1e527d55606043816caa7700dca9d557f83ee51da4fcc9f913aa0ffc528557d88721904238557b8122137c05b49bb936a26ec2f189c4aaf304348d15577807a045404645218a42149c35755758886119a192c5290a561aba18dc31b064a1aba29ac48f010a212c29a84db018555ce2c08156aae3049c1c18140aadf0b3405b55278512549aab6c4ab0ca24b22ab5c62f075d55a602595678f62559641c83caa76b00e40bc804909464ed2ab1c14325334a642d45561851e0ed41e5555f805603c2aaec27b2ab700a40765559850a0884122555785560a8c31b555590ba491c003846ea99f041ca675553842247840a15191823e4642aa8c03b0936491aa0cc4ad2831389e04a80d2907720ec71381b91c61553e17b82fd022e030aaa6cddb037234da6b1c9d119a733346b18dab070a334aaa5c0fb197d55263788d50aa8f15b451a5545aa5a33c2aa1c173024a0552a93c3b30795548ea918df709323822955d527255635daaa0c015048154fe1c293daaa7b060c0bd8ce2aa77491c3ea8142aa73043404d80ecaa6f009c0a45535820254ce04980b2aa63184c30c9400aa5f184c30b951aaa5b061c0968148999b54b466b837f199954b61c083831acd54ae0438251029d54a627b80c2aa4f0a441458d5eaa4b00ec01c8d6aaa47128424e8deea4ef088493b5521aa42070c0dc8cc8aa43335c0da8d1eaa3f184c30b8466aa3b04040848c9ea83f1f44a0f551b89f6119aa8cc03700763372a8bc1112a2b0c841ac4021804201c406155078e3a1c9c2cc869d0d4a14b46658d511a9e354ca7295071ab1544e1cd82b2aa23012c0238cb2aa1f026c07851cba39609f26d3d50f1b4e0a1c6c8550f852a0a2c6bc550d9a9a06d4693550b836a54260939296aa0f14442bd8c32aa0b06240fc821caa07336c2b68ddcaa03063c0a754ff82ae53f695085a8a9f728045028455141553e694280d2a9ef124c3d754f5895a538a159c6130c320acaa79c027018553c668d8d1507063322a77c525091153b630e8d4ca9d705d40ab434b820e0d2aa74c71d0e4e1672a73c6130c320a9412e54e59a9a15b46a954e38c26185c23254e190461ec2a6fc4ef095a118aa6ec3b719e1536e6bb8ceb070636e2a6cc191029d28d63098615147228dc3308a34a9af184c30a807700ea19faa6acca303823392a69d4cd0eed53466aa8ca3036e34baa67c7b329794bc6978834486c70a8c17c42b385460972133cdff1c1e160468542298566099c11d836304515336309861529970224043867ea6db1d049b647b58f6a16a2a64c6950d360ce2a63c23306f153163648634a83b0634a0e54c3887e1192a60c4d30a6552fe2ca85970e5952f63f98214a977186c23254b9853a09f2a5bc12d030e05aaa5ac22b04b152ce08b91a2a9630dd416283f0a95f19749828656a95b1b2c17e53998ea24e6439654ab8eb61d9c39654a980a2013c10354a3a496528aa53d4a107ed529626685d90ba5528ea5083f8a4971cac92554a18d5a0b141639156a643155c2f19320a6e31d24903426185460982931d37124c5527e98d879491cf1834473549da3de1722332c2910cc9526e0c5816ca933225446b524ba496175aa4bc55f0b31525624287550b3139ae3a38e6aa9271b2417d45a18b421ab41fc5491899a4582a47c103068a02cc3dd881ca8b7481c34683e2a66f220c387489da64e118421f85988c47188c270886590ca2272927c6730eed476e23692190bd223b4434851a961f151c9274ad78d6a4cdc35a8ad70f161e142028733161d2b5e35a8ad707f61e2a56bc6b50f161e149af840d0e5e1be457b8ad70d6a1b4c15d91db082e481c476887328b6197c37a833f163a) (ReplayFast.packedGroup 6 0xb4abb81152346065479582cb21960adc1c181450faa20049ed95ec8c5f008c7fc81b50376413474181892aed0e8e042848f095612d425b84b121aa435c86c90d302fe0e8c7d9844f2be90e8e25b90d902fe12c486984ab21aa10e425a90d7091e021409180270b020e8c42b87db2b7655cc28685132869113e01b823d004e365c6cd8ff903763a0cabf80c31dd2136cafe40cf9e9a00dc11e80270046365c6cd80cf1f663fe4227862f209a0624a2895fb11b606ec74190db2aee0454abf80c309ee57742558ee909b6435c86990d52bfb03fc97c55fb805e506cad6d0d32b1f15b4aa9d0d9287f17dc86d48db9e9a033c7d994510c9e18bc8268189089e08f409180270046007446d953b21a603dc04691b7096a435486b943f020a136cae5545182fe05f486c87752195193e01695528c5f00bc3278f4d019e3ecc7fc81b502f6113c11e8123004600740168d971b36514431790d7096a02340c6815f21b215b4aa9953b020203ecad68e82aaa7013402590d52bde42c2317cff91e9a50c431790d8a86304240da817b024650c2a28cf4d1ff206d40bd812301ee18bc86c94318ada508eaa991d383ae4372317c0cf0b6b3ecc6cb8d9b2901113e0678fb3005e123ca1190d511b6434c24d849921b2435c0c685912b3e152c24340cf9e9a08f40918027003a00bc0a88173019e435425588db21a618bc24d849921b2435c86e876b209a113c8db819928621f8c40285b51dd2149424480f10c7e194418090b125a209c22dac1730936436400e81230932435c86e84ab0ed6413422791b728621f843e480670b6a1434ac18ff88b6b00748db84ab005e16d2227c1dd0932435c0338173022604647748e830382024422787f10421113e0e080670f761f4405a844f28a11dae0cb811d2b3d18be06790d511b6434c2558f4d02e6012401b823d004600b4317876b010203dc3d387b30fb61ef43ba91cd209a55dc08e810f1d06435c774957b0596096412d837323a51dae0b98049006e08f400e802f236e50c43f0876b248d50c60cb904d0332473609190dd02a20774ac781550aee46ec968476b832e4134255810901f6435c77485250b6b16d4243462f819e435446d90d31e9a00b486c876b0c5e0964afd862b0c3615b42558173009200dc11e8027005e365c6cd95fd08ba1fe443d87af28620b7406191cd0aee16aaa18ce8305f6041407c82b721ae50c477455fd804e136c0618e8309be436c2fc90d6abf715b40b98049006e08f407b9274abeb4134af2c1b51ff118be3b5862f0c363d3406790d511b6434c2b68173009200dc11e8027003a0dec1b9825728d60ea43ea8851248e117407b84db236e03140ca8e83020241323b5c0cf21aa236c8698f4d02e6012401b823d005a09741bd837328d61f5492391cf003a03dc8db802d07aa0972067cf4d005e508c3b590d9019e193aaefc10521ad033e2c08173009200dc11e8123004e00b421c856d2b4251ac1bd825d0c36116c42587f910ae1f6c06787aeab431604024823d0246009c3e787d510ae1f6c92380cf88de55cc07b850d019e50d60e795d0a847124446d90d2a63b162486e48db805e506a327d41b21a50e8e0b98049047a009c25a84b121ae434ca2b85351d0508f611e90cb052e437c1479093051242c4141802d1b2e366c46d864f0745236e11e90cb051242c4141802d04fa08f4865828f21260a5c86f802d0506236c339825ca353065cabb48db847a0dcc8e7476b8bea436a132c2dd28ca030a11ed4231f6600bc46d90d5047a0dec1b98265263a3d343b583ad2836434c8d4877521b14c76132823d06e60a0c0168d971b3604c41cf95a10e5a42c4327c64f04f946a62c0806d00d251ac2b6929884cb236c141802d21be46a414590b10ea209f211ec8db050600b43b5823d21be0a4414590932162097498e827c847b1dac46d90d528463ecc0368283005a00bc6cb8d9b0eea43642c0823d0c364c7413e90b1050a424ca0d90d30872577c7a6856d08b6212c42b87db08e60994a1a55df8ebe477211ed4231f660a0c016802f1b2e366c12e9093050a42c413e863f0c9e47747a695e5087201b42c0847310b21f443fc823c8ed7236c01687110ed646a614190df051642c413e91eb0cad236e141802d2352437c148909311b61cf439f825c91b70a0c01691a921be0a2c858827d0ea209e4148909311b6365c6cd91dd2bea096412e95df0d920adc25295c105f602fcacf55f59e9a0a0c01691a921be0a2c858827d0ea209e4148909311b6365c6cd837b0722158c7fc95f52bf31dcc86c55f5a8463ecc03680692bea1294869856d28d657de3ec88610b5d57d6a118fb300d201941418123005e567c243850d01c63ba4ac187c70fa651ac0a2814121a657140dd95f3a1b613ec74151a9a8463ecc036806905060074016802f1b2e366c3af84ab0ed61dd4af791dd21b242c47a682852126506c869856d2bea46a41bd946b0fb22184af985aaabeb508c0138023003a00b401793e30915236e3b888daabdf194413e48db87aa0a0c00e802d1b36437c148828b212642c446d825904ba577c13e82790d920adcaf795c0abe7508c7d995f18afe4372af7c2fb09d6194aaf6c279216157ae10b8215038256bc7414c5d98ba085211ec06d00d251ac2b6823cabd313ec74195e7837656f2af2d0d32bc7)))) (q (q (ReplayFast.packedGroup 6 0x50c02680470012003c3ea90d51dd21efc428810f011a129486995bf2ad6115a0afc5351ff202b486f80b921b2236c7a6904d02be435c481943121a5240e7fc81b50246508c7fc81b5006e08f48e984a521aa50f43f98902a3a7436c7fc81b5005e57141d184db1d06024c05a87bb0fe2240e8e9821082bf3d344908ff9209a06d429a80ad21be02e486c84a311b600dc11e8123005e057c7418093120612b4a0b87af2a761eecb0095c4a82f008c00e802f009a011c86a8ee90a4a044c24381610119240e29a80ad21be02e486c84a311b63d3411e812321a615b4481953a82bf3d344908ff9209a06d429a80ad21be02e486c84a311b608f409180270046007408c941721a615b4a9d804d008e435477484a70a4a02340af80eea82f0464b034535924202e486c8f4d005e14d42b690d321b6505c82681090202435c74184ad0745505e07b80270312576caec944e8a6b50fc86a8921015a437c05c90d90946236c7a681230a6a18bcae995628a6b2484b08943f21aa24847fc80ad21be02e486c84a311b63d34013802d095a434c21c94171d0614d442b96172b9211cab0bc0b921b250fcb0ad5d321a9505e07b810101f2505c8268ee90f9e07dc07788570a1a574c23756119b2e366c86b8109020a03fc8268e832afe3ba2a1fc0b921b23d34017943f2bbf15b486990db094a57041d184ef289f577c741543f92423fe446d8f4d0246365c6cd96110286513ca0b862f209a3a0cabf84a7287d584e07f90d6ac2302b486f80b921b2128c46d95f6ac1f129c2928486ac1b491c43f85acac1713bc86d5609904a01bab03c0272bd9195e3a88656ac0b4344b01c3b52195572631f86412b91580626d80b4abfb435cafdc5fb21b557b627980c2abd73a0cae3d5d921b556860e7821c88bb11741bd861b0c3a097484949219f66568449090dd03d23fe2ad0c0ad21be02e486c88db0fca218486e857f2b4156be27b90daab43128c2d6543fa1ae03fc77449219f6602e486c88db024623d6af881568173236c05690df1e9a00dc11e8123005a00bc6cb8d9b287e413405c90d5095217fc86b8109094223d431781c11f663a0c02495af0f4e4a143ed815702aa15dc243848b0a1a1b9449082790602036477480eb28ed248696887610cb123d605690df0bfe435c250943f209a042405c90d50952236c7a68037047a00bc49084870a1a56847d9818d1ff2567c47a8ee9008e571cae6d35727d5568601b823d21ba0424ad04921821216447d995a121b923d682681091e9a00dc11e80e121ba248447a9248ab4301240ee9248ab2f146486e40b9817217fc86b51cd823254a205cc0b9047a02b486f88db1e9a00dca1f904d021250f43f981cf1ff206d410841998eca1d64a3c40b9809a08f405690df092e236c7a68037287e413408492470faa50f43de87f3005e56840448081031a06647d990cb2b9a434cacb91cd0171565e0e08e832b2e436a05cd43f209a042446d8f4d024600b40a0837b0706424c12c82cb01723a0cad78210ab9b3d3401b804d015a437c24b823d11b604243d787f9004e5732ad0cf4d006e013405690df092e08f446d943f209a04243d787f9004e5684acf84af21a6573621c95cd08b2013411e80ad21be125c46d8f4d006e042492387d50f4e215c0918027005a365c6cd861b0c3a424c12e825b06f605040e08e8321b651dc1328ee90a2647acabe90b0ab4308f405690df11b63d3401b943f209a0424a1e87f3010a5684af58fb2ab9f06d40e88210ab4350fc82688db1e9a18bc10b51cd89b6118246dcf4d02f605fcaa9904c8ed7365c6cd864f8ec2573a056cf4d0046193c056817b02fe413446d90d8819f1fbc10840ad8c9e02b406790931e9a00bc3b591cd21b251462b690d321b612c4acb51cd847a048cad0476b819e02b43b88f4d2126432c1d2838313a5193e3b18f4d28a23a0caf680ad1e9a048c011801d005e050c32780f700ce040408280f9209a435c77484b50ed6023486c81892bf6435429295fd239957ee7d987d910c216042d555c3a8aa434a8e6c023003a00bc292947f090d193e74195ed015a048c7a6864f047a00bca9d848f2bf6136c8e6849b2b8547367a680ad1d0657b4afd84db0c9e048c11e953b091e050c3e787db005e4364ae1848f005e365c6cd84910932435486b94530ed651e48268fb30eea4732affc4db091e186c228846321a557ee09181430faa1efcafd55fd8c9a1222af6c64f015a3d3401b823d005e57b486c817f0ada434c86d84b108c2136c27790d7020a127c3d787bb2bf702d40498ff8abdb02b406790931e9a365c6cd95ed29023ecaaf6c23d024605ccad0c77521960e0ca1ac14123531f5c41c83d0815b3d3405695f523523a0c0dd8ff8a353009c01181150186236c86c856d21a613ec86d48db896e46a22fbc11909ee501479543a38ada571427d90d2815b3d3405695f485ff15dca7540ad9e9a0e8c3178fb3019e424c86d80ad2b3e0bfc2fb90d885ff047486b80f702e6012401b823d0246127c92387d5028a0e0c3b890ca815b3d3406783a30c5e3ecc46d8e8321b605cc0249093006e08f4091802d032e065486c90cb070605143ea8801015a09049ed801921620bfcaf790d485ff1254ad040ad847a02b4923849f0bf6435a17ac2f50d360bfa46dc173212608f409180270046) (ReplayFast.packedGroup 6 0x55c3f087db0f92491caaa94572b0600e486a8e832346030c77490930a5614a427e826585ba1aba056c0b91ff2012411e8123003a1f840568156817300bc1098f4d025e04c429a8007010608f409180271b2e366c08280ff1d063ba4a3b91a32b56073c16584db02ae1f8c3ee88030ff202e48588299053e424c86f90db2bb2434c30e84590032090a05cc1231b3603fc77481051d06365c1098f4d001e4134a3b81cf02ae1f8442e87e3100620140fd90d1000e020c01391a30596021c11e83bf0172143486d95d921a619d486a852b04ca424c9ed837b029d19d621c95ba8173001c04180272346022c11e802f2a1e0c0415b82711e5618fc15284890171084e007904d000e020c045823d024600bc3b68675020a03fc7418ee91082543c0e781fb0602055c86e90d10fc61f84402883910ba084c85883bf04e209ac31f801909124354481c5112b75084e00391d304ea084a33ac76d0092240c3f08037047a007492390d3000e022c01784a10926437c86a84890cea578a3b6c0370092001c11e802f124220043b6801d248e434c25090df053e0a9415590b12126432c1108383048a186caf1476d9ff203fc77481051d06019c490880110ba003c82680070106048c01380ad02ae1f8c41c919b03f6434486d95d921a61db4858829d2c06474a3b6c0070106009c8d182cb0a1a365c6cd876d21260a9413290df0a5655f486a476d800e020c11e802704424a6c12190cb0c3a1db297cc0070106009c6cb8d9b2346099486d529b87064f6c16591a2a3a7001c14e82992196424c1c19432a337365c6cd947692431f84481c8c710a3073c007904d000e2126043808304391db615590de8427021c041808b23360cacb02400f9ff205d4024812303a253ac3f087db0fde003c0ba82128c5f0884135445d89f2030a05cd0d50c82437a00ec03b0932491a007c007010608f4013802f036a06dc7a68e8321b604bc09895c70186434c27b803b21ae042429a9246800f048c007812d1ff23ecc05c904d000e435c3b68ee901f6117486c884902323a0c0db801d21aa4c7494d401d817241340078ff9000e435c22e90d91092046474181b710a21db4774812d1f66048c011801d005e18bc2bb958d090d18be07d929a88bb214405c904d0eda3ba407d800721ae003c0968fb302ea3fe40e88049047a048c017862f21aa436ca0c90d30076126caa887a70fc24a1422e48f58a1a121a317c0b9209a1db477480fb001e04b47d981751ff20744024823d024655cc3f095510c5e434a428c0b9209a1db477480fb000e435c007812d1f6605d47fc81d1009208f409184a7096612b486a90d921a655ccaa887e08edb001c86b81130eda3a0cad795aa8edb003c0968fb3017241340ba8ff903a204040db876d04212126011801d032612cc046476d8c5e434c01d800f025a3ecc05c904d02ea012411e87f30fea1eccaa8848f21b2064cacf462f800e435c017941921b5001e05c904d001e04b47d98ff9026204bc11e8027005e14d43168e830eda00ec8698007021a571a003c76d000e18bc86f802f001e04bc098853501724134084812d1f663fe40e8802d1dd2214486a87610a261f1c42495c908e121463b6803b21a600bc25284610eda00ec869823d001e3fe40968fb301724134017812f026214d431695f28edb00bc007812f026214d405c904d021204b47d981751ff20744024823d0246365c6cd87a7250a1f6c0ab85770eda43544288ee927d61434243848d01121d448ec4851801e04b47d980b9209a05d4024802f025e04c429a8109047a1e9c3b690d51ff218b47418023003a043442890d90326236e254808c90a3048c11e800f1ff204b47d980b9209a00bc09781310a6a05d402481090f4e07443ed88f48edb003c0968fb3024602e482681751ff207443ed931d02ad1d8604a95848c5f00bc007812f026214d405c904d021204b47d981751ff20744024823d0246365c6cd87610f4e1f6c31790d52ae61d7486c4761805e00ec01c90d32836424a317c4ab024608f40078ff9025a3ecc05c904d005e04bc09885350c5a3a0c084817503a2008c01692850fb605540ab85772bde121c968850d23aa560c0868ee88a6b123c250849321be14d486a462d836e00d408481752b3114d66cb8d9b0932127c86990d90c5a514c396445da7d6055c2868577090d057e3b0876d23b902e62fe90da815b07a486e400f847a048c0138023003a3d3401b80ad21be236c05c90d9094624847fc853502be062400790d7023a576c04690d3094e15b486a804d25f254ec26d81bb2b95003e490815f031202e486c8f4d001e15b4869845d009a011c86a8ee9094a043cacf445d804e3d347fc815f01724364007856d21a6436caee8535015a437c25188db006e08f401787af0f76117404281152b8a3a0c26d95bc88bb3d34091802712423fe40af80b921b2003c2b690d321b6577446d80ad21be128c11e8535006e491c3ea814106f61ebc3dd802d2bb23a0c04980b3059609648498383116a432a22bc1eb2b09003e0af853512423fe405690df0172436425188db1e9a00dc11e8123004e00b46cb8d9b001e18bc0dd80851d06436caea957f2bb2136c77490d3008e491c3d787d50ff211740a2400f9242057c0c48535015a437c05c90d90946236c7a6823d0246009c011801d2a76)) (q (ReplayFast.packedGroup 6 0xa7c858804b0356435410990d9044e09240078fb3025a3d3401b8ff9011608f401795df28a257143d78e8309b61eecaf3444f835643541138249001e3ecc0968f4d006e3fe4003808b047a048c017844f21b214d486985ab0b6a0a64858804b2ac6577cae287af09b6436c3dd95e88b6b14d486985ab089e43640d590d5044e09240078fb3025a3d3401b8ff9000e022c11e802f212616d4aef95c509b6436c27d8e832bce1ef43e987b32ae2012c865829d216116d629a90d30b56113c86c81ab21aa089c124800f1f6604b47a681232ac516ae0078fb3025a3d347fc80070106009c0dd95ea8a6b113c86c81ab21aa089c124800f1f6604b47a68ff90266048c6cb8d9b0ada14d40b294bf21ba16ac849861d0e7a558c555822503da3ba22d5c00f1f6614d40b2844f21b204b47a6856d035643541138249006e3fe4003823d02460a64858804b2ac616ac0da822510fe413477492472bf6584a29ac44f21b2003c7d9812d1e9a15b40178007011606ac86a848709161b9422790d90cbe089c124800f1f6604b47a681231b2e366caca956328f219641dc873f053a424c5ad83832195113e32f81ab21aa003c7d9812d1e9a001c045802f1b2e366c3b585912196121c24595950dca51e432c915b0e7a1cfc14c90d3212618741c18b60844f003c7d98133026a001c045802f0a6a435c11390df0946127486c90d30b2250a2113c02f001e3ecc09a81330a6a435c0338249025a3d347fc8007010608f40918027053e0a9415590b12126432c1c1821321b214a40a287d50f7e20049ed9559059657fcaf3849b1d06434c27980c48427003c2da41ab801e3ecc09981351b2e366c0d58495092e43643ae90de835709240078fb3025a3d347fc80070106009c0d590b10532084c0da81bb209a436c74195dd0bee434c86b958f089d084e0078fb3025a3d3400381ab21620a74865829921260e0c1248ff9011608f401795710f9e1f5442b880121ba084c237801908720914a5d90d2842701340038083004e143428c8ee9042603ba112c00f1f6604b47a68ff91b2e366c0dd94771d0506ae11290cb0c9e3ba4124800f1f6604b47a68ff9000e365c6cd81ab054a424c1139571037657d4abf8e82844f001c0d582a5212608840078fb3025a3d3411290cb0706193c7748083004e013410980ef01da1ba4180850d08d6022c11e802f1b2e366c3e787d510ae1ee4400846f04d6556421c83b30c36434c868846306521324a2a852c8357437411290cb0c9e3ba40038083004e013410980ef01da1ba4180850d04c6003c7d98087047a437c156864108ea216442f87d1100a09c41d9816d21a245bc19481ab044e0ee60078fb3025a3d347fc81bb25f23a0a113d04d0492003c7d9812d1e9a001c0458123005e365c6cd8143238a56b2112c64f1dd2009c0038083009a084c076830101de143411e82a30556424c86f8221101d06ae0078fb3009a193c7748213004e001c04180ed1ff2075c3b4812d1e9a06d418080ef0a1a092411e81231b3236543b690df274619044078a7508ea2b040098225044e0ecc1dc88590b821f443f48141028606ac39d883e8edb0f140078fb3009a193c7748213004e001c04180ed1ff204b47a681b501de1ba42868249047a00bc6cb8d9b054a424c1d283832ae229843e787d50766215caaa90d108de042419484392b86435a3b4c00f1f66560400342138492003c7d9812d1e9a00dc7fc823d039e07dc82681b521b6492482680070106009c08481010426435a327d597001e3ecc0268249025a3d3401b823d0c9e006423788570f4e03ec07f95fd2099193e0268249001e3ecc0968f4d006e3fe40038083047a009c327847508de190421c90df21a60a9415590932196119492387b10faa200cab8929b03763a0a232c0070106009c07f80f908c9193e0078fb31ff202540268249025a3d3401b8007010608f4091802710b2215c3d087a7087203fc07c90d308cb435caf68e828493003c7d9812d1e9a365c6cd817f02fa436432790ca82bf03bc076850d0602203a007cd971b36003c0b9817702f23d34865815f21b102e61e695b702a9003e05c90d90eb21db48658007017243640a88083047a048c0138d971b36003c14f82a50ed242c4968909323ba08847a68ff907060f3441887db28b205540f28ee8801f003c2bb8007011600bc86f89210cea0a648498465001e15dc3b690df1242001c017808b0cea0a648cd80671ff2424c245863f2196020c11e80271b2e366c33688a90fa21ff442891dd1e9a0e0cab8824903760b2c8d18e82a33700bc003808b001e15dc49090df2336128424e90d72852434a8cdc007005e022c0078577124219d414c90930072122c31f90df009208f43d888230cda119630d861d08ca434a490c00f263a4352428c007010e054438b87190e7e053c09b476d817257e233ac4872b16122a05cd5f1001d02b604880b8801f02b40078605209914a6003808b005e15b4ae2960b21a5084ea948e82817303e405a40ad801e413486b80ad02f2554a056c049000e020c11e8123004e00bc1098f4d025e04c47fc8535017202b429481570fc21f6c923945700723a0c8d1952b212514a60038083004e073c0f295d0815b02e401782131e9a04bc09885351ff201240038083047a048c0138d971b36143405690d310a2) (q (ReplayFast.packedGroup 6 0x55ce15d836f081e0fda999c40f266555c626285caaadf151c299556ba942492c1fb55658ba2174c39586ad07ed13f67a78ffb03763a1a275c4eb09fa1abaaaac5572aa9558e3a9859caac3400c82e81b71d1d555626085c8aaa702740614897912e1bd2a9fc4c9232554ee08b80c88883110423355358dae1bd2a95c6732a531d4432c550f849e08da7fccff9209953e67ee81bf1ccd3fe674181b71ff1530e037884d0a8118de39e867326f218dc31d84a5087e1b1c23054bb810a022410e548ba0a63d3c0da8ffaa9133d5c80181bb1d1d520e02a84830065225644a88baa8ff046c10e546b811609f287cd0fd1eae15b487c545d8aae1722102c051009e0812a2ac08101e1514e08f835a974b475c5d285a2a8a304441ad544f81d6080a90ed0ed1e9e15b487451938dd24872445c2c1085a0fe2349c4c10d26220c92d888b23254bfe735855d0bbe4bfc474532f85724cbaa1fc0e10a5d189635d87310c4950c626685d2a44f1cac1b992270bad50a62e885d30ace1364019454f849608da2a6c54f0a99509e15d82f6977f2efc51c81a518ad21162f381a70f361e64346868b0e062112a11c78723fe4e82a00c6cb295a500417d481580520ae4aa746bf88120abc1a091690d7e2054471531ba636481a9cdd48324ae4e6aa10c6612569506639e948a8007012400153858f064e12865c6b5219542c635a90b0957b125455e5417851e559205cc1770171502e0c89590a73318549cc5409809a55529fdc4a728514c0e3909302a7f3060c9fc52d78f064b5a96dc05525b5208624f8820901f128c40747c1892a1f022b7c7330add4fb60ba956088af03fc22b53e982ea573a9edc07b28fd4dbe096936ea3b71b7c8ed482f8e9a20ba9ecc6892815488639b9220a2c700dc8b153718da64dc25adc17916b52b0624a8ac08b5701442d553d382fa55c23b0c0ff0ec14dee081956ea68f03fcac2534381fe561a99ec49d2af94cde0bc9572a63b03fcabd424989ae0922985c2852a7d08a63058228a5f305e4a3552e185165172968c40927a5366e08b8d9a844f133c11352cb821a569294dc2a32b254a660c395a6a4f712c4ac4526b850a4f6a8f4c1b72a69239e36d88e681af03e406b51e785424f628e9c0ff27d9474608593e895e31ad457848d18e8a2342463c173118d230e3a288c2915f1dfc457489f854e227a8e2c0fd069253e440d4ac5821a2b128e1c09b2af146a625294c2a3370434a875191895e538a3a0c741268d450e252930aa27b129c96550df845647a286bc4a523cd435602091d0a1a71ba4075833ca1974cec9b845f786e617da858d31b26e1424e92d88e30f113c2e340868728113ba6153926a9b370a84171835a9b330a8412c439f8322053c1cf839c98bf127c08587a6988b04640644b5b8b0204ac0ac4ac58136210437480ec958315ec288846e8cb71d5432d4abd809a1604001d3fb2aaa000c3f08158954b01240bc87b294eb09649bd825a94c30a2c30e89218442090a47ac73d0c6d224e04580850dd20d6243fc2c3065e4b82428c6990a6520fe2d9859a904314542a0480f852e06143d947c18af616b23b6d1650a811dae22084608ed320843fa475d822603c2327c2a92321193626d95c08c3f0464af645f786e200ca2e0c03104b516d611594208b57062493d457d8f064cf2270c4bd09c115e690886f68a6b4bec1af93588a53185c30a87270e3a1664281c4a7091111962328abd154a1774562446588ca30fc2f28c5e88cb17ac2f08c448677063c10e433386761a8c199444f91d245c49a941ab8356140221dc24d046d0ee69a185068763140c28386c729850e8e90d915b087e1cb41ba803286231acca44430d831e052409885d4849315942ea423d8d6a520a113c0bd044b0af405242139e16450c289913c83571b2c8d1850a833306b43f387ce8287126421c85112b51003e0b99426800f365c6cd800f1f66001c0cc90d8800f06ac2bb8249001e3ecc0968f4d006e3fe4003808b047a00bc10981430a52571486b84db21b60e8c74181052bce1ef43e087b3109a01342a088f521a9084e24a822721a9050e0d59615035615dc124800f1f6604b47a680371ff2001c0438083011608f4091802f090e143410981431dd2011c04a953b0f6606d43e3904d2b4203520a1c249001e3ecc0968f4d02460894afb8142844b003c7d9812d1e9a3fe40da822503ee4132109c007035615dc0078fb3010e084c86b810901fe413477481f702d9084e0178007011606ac2bb848704263a0c0078fb321ba15e42be848b0c7e1b94124812d1e9a04cc11e8123004e00b46cb8d9b0a3e1494774830d21be0c4415182990772470c33a81430d5e1c443ea82dd0752224c12f861b0cd90c460d5800f1f6643742be8579061a001c124812d1e9a08f4091909306220a74865838323520512188c007011600bc0d585772b2a19d2186c02f001e3ecc86e8ff903da025402c8007011606ac2bb848b0c7e121c2868249025a3d3401b823d024636646ca8d971b360a7c15282ab0c9a42c484990cb28f208841c1872f028a11943e787d521a64a143dc879f1002036c137843b2ab20c4418683b10c3e4cda109c10501f256d20d5c249001e3ecc0968f4d000e048c0d590d5044e113c86f82a50556084c84990cb21b20e0c29a9299028914d6003844f21be) (ReplayFast.packedGroup 6 0x47c444c8786a95f1204a5756b58e9247ca2e7d5db0bf2173aaaad55523de4a6a472c6e1056a108420288e52c9d2f363c286b517995ace36f85e30f295a8e26296a296571b5436b8b2aad63483c90354e1a9c219bab57c6d30bda1d1c3ca56ad8a5a5aae254848aad531d4c3bb56a782360d6ab52c5ef248556e625a95b8ad471b7c97f56a18da64bfab4fc4d32cf15a763a388d8ad3703ac8c9918b0a92122ab4cc7a926714aa62ef92a8ad2f0afcae448c986be1cec46451798f3645e447456958f521e2ab49c4790a5d58d609f9634a4ef0a1493b54458fbe2024a2256918122034ab47c2e129695a360b681670ea651e2b45c4af0086013c0888ee8ad1307a47dc568786ee0fe2b42c11706b521968f8845510c95a0e1348c1cad031b549ff534185824d02912c7ab2449594e2ae85dd247d1896312889926714a4e06391c3188a027c29951e9a52647a2386c4230e1950ae142942aac9f1cccb2755b58bf256d2ae4c7812b91208607f882088af025422b53db80e64f6aa46c74729194e3e39b938eaad31d14b29529b8e664aba8f8c73723e130c635a8c30845f08bc94d546d809651b229ac7350a690e8e02a83a282bf0a2c0af488f807255a2347c889111e232c92d868f07d159fe1188280acfb0ffc4e8567b818e13648b0567981d6462a9a7c36508364d3aa07c125281d59de15c8278aceb10fc23145cba2e248a42e55673a6da3052090c0e1024153fe36986f2a37b1e0430a86e723794e760bc94fe8b974e742e556058d825812b38c77f0dc20ad4441566f885e080a976d2ed0f3959b6374966c908b59bc508470d8e1a45cc422566f834a3032478d25b11e2210c3d5855d0bbe1e7434585caa8570884a158244acdb03ac19b563bac7623a2b35c5e917f9523636f85e90f3947ce1b2841d1e161e1c8f9948c9d173a2c82b81b71ffd59a615b83368cb31d54373865885ab0b5417286aea85b1834a1692b486cf18441b387b6a9270aeca495667881a597ab32c781244e4e0ab2fc2af0682560a940c4052c9e0674940548d9e164c6a263c557098d47ce46b868d230e47ca9c1c61527051a26011965e8d0704cc0b744c7898e1a0c344948d0f09598e36990b087c70d941f156618d6a1e12b2fc0730295597615391d4acb7182c9ac9338a61b18d4ae0930cacb3029c27153838abe4e0a1c4c13f0f6e0e2298fc4bd0de64c7c28d5657a8f205bab2ad1ff243155f62029600a7e7062c0b552578da6432a8c2d19f06690f8e15884032c9a495c1f1482786ee0fca1c4c827071122e63bf82b1097a55f22d0c29f04fd145e92585a0898f1de446488cb11d223749f944c39172461473543dd8da639aa1b5c6a305f50da636c860d0842228c1ee836b06d2220c26384c30a2e1e84b2988c3100e0a2c13553f3a7e61e12b29c6d90c8d5946470935eac9f10143c4564d88064ba2466c3ff1199592e14d835488831104aba85d6ac63157c3c0963122c159260da8f60ac8f010401f83acac8b12143aa86e5295d489647092aea2bb48948ae56438bc64ac2b1dc77f22e258eab20c5df265958fe3709206ac7b1b4c35a931aa91b523446b53d9a43e191a849c68f27b10c5e0658316919b424c46655df8b3a166c39287270ac6158402a95dea8770214a1d5629ac520fe2b1dd6231191577eaef86aeac734b8c0ab4e4f838e393ab1bc4af08d15746ae88156a443155c910563584720e2a8f0c1b523c158ce02a92d5297e04daad4c09d018d4eb646b92452aaa155c46e885511be218cad493acac63489cb17c6a50e5958061b287332c0158b6251960cac57151c303562985761052b13c72b2805489e1b89226ac4b17dc39653618aaa4d82b11c68f0e160f8ab00c5552c014fd62d9875327e95886834961f8bfa445a1fac3f907ea0dbc20a54878e2e521ab0ec4a10f65586e0dd8e72ac33115427056178c561b32a81d5031bc1585624d960caa7f151ca9f5613858210b41fa561186de222aa27c42d289d582e38c87210eed581e36388f4ac0b12f4441560383ca3c32b00c74f231d57fe0d295a0ab97461c9228557034a572a8bac55f22ea17d4a4a55fd80a6015432e55fb8d5a0be2afcc26b1017202c3f055f7811609eaafac269116157ce115827aabe357c42fe85f920f957c68a38605210957be06a9287042157b60938140a3c3049c0bd91e0abd700dc01d8572912b239c44a86f4a6c318349b055e9810253caaf2d1dd02994ab626985d290ef00bc01892ac905721dc41555df85860afc01955dd8a761382aedc4d32325225e39b86b7112e47c2ae9c56d20fd57463d287e090cb21949d655cf8abe1cb2ae5c5c90d220f9aaddc6d52b75572637484d30d5d571eaf28f4cab8b0694aaa55c38dd214b2462c8c50ded56ee29d86f2ab6b17fc302907eab5f06d4801558f84ae563c015954eab5b54b410055a9837615ca9b0c74b11950c4e40c887306261bd41319360ab4f197c9b6454f86e2153aad2c4af08c156862ab84c50b91153e15c854eaadf1324ab755998886563aacbc2bf04ee08daac9c50b094a0ec2ac8c4dd0ded5636221958cab1f1d049b6958d89621182618c6b70d6630c2ac4c5472b0f132428344838906475aac2d1c30405560e05886c505a5560625e84e4818b045c0624f97a0aa3f740f48f96aafb1b14441557b854e0d42abcc1bd1fbd))))) (q (q (q (ReplayFast.packedGroup 6 0x4bee02880532e3136065aa8c230816284a6bcc6d10de932ce35387292e2d31ee67a8d0f0c8234022c3cd1719da0edc68d443da9ba34ea114c6150c320c041408229085e5c4c6c0422986021a9c39483f9086a10f41fb86150c320a04b418d171426161c69d81fb1966025411483528dbb180c3bb4587836e323c1738352887b0c0430a9713132a266430c86172e7200cc0478d790453185460e874d0dba264c4cb8613182e186418082811a2e360421a81cf18f630fc6bd957325f6308c5aa88df11ba238c398835f04520f24451882d07864d9c323812b0b0e10f4ae857398c2a30743a68c3f0e3a1c9c39487151af255cc97d8b5511be23741af88a3105a0f0c95a81510cbe04dc9e587769af31854180861905025cd46bc52fb8c26305cab98c2314262d5435d92faae3333e41db8d7e987f1dc4b8c871d0e4e184c8c894e3235212b4b908e111c023824b9c85991c3215ec2888c3eae731a74352852cae6f022404583d6ae6b5c1461057338c2646a2b97d72f1a9d4f9e9f384a30942380a9f3d3e71c215cc630a8c1ca9bf184c30b94deae5f34ec3208d5cae5b136c233572b8112538ab94c49d094637c2ad1c1912b455c9e30a861929715c962448decae4737b430e8d6cae435c1c610571f9a6e542c6755453854e514ab8ccc212e0e5c62b8ed4e519955c663b88df717f61dc4b8c971b19d615b463b8e10ae370e64a6c57198ee21a9c3948ddb2e2f0fdcb6b571598f23572b89d68316495b5e5dc96d718455ade39b96b6ad075a0c5c257118316567c97a570f977210645c2517da2fa33260e081b719915c3630986192dfd5ade35d96b6ae17322c69f82cd1a715c261838d3aadb733b465681d91a2109ee14f827aad33345468c82cd19115a0669c8d4106fe35128bed17d1995358614782931ac1171e26285c6a9db13cc23151fd8c2a185c2c8848aa313357c30e8d829c2f062410e4c79a9da34e25b4c6130c2a2d9c3308b6898ef17d470b4c4d8da21b546264c6ba3860cda631c23f15dd22562fc865f0d3a1a94255852d1129313e309861518970214041867e988f185460e86d10c26305c352869717f65b4c5ef85010a725a6245fc6150c2e5b6a44ac7270c2618548c488bf18ea31dc6258c4718c61ad444a48bf917e31e462687312d0122fe35986d10dea22fc45e91fd0f524ce462788e718d55c1e3098615182e198460e5705964a0d0457757038e3a1a7435287290e46184c34b86150e2a1ddcb8185bb0bea17fc96d94e30a5a140460b8c2317da2f7cb5c8bfaae071c7438a85b30eed4b4e09692d2ae03184c30c82e12dff0a8412d55499aba552469f45078d4a184c34b8617095a141c23351e99a9a326c693810102f647a2b7ec50d01e5591e2c8852ca1430e041c190a0a71b1cfcb23938ca4db12cc93656fb8d6a48b2b7cd255243e55a240bc66127c120464088816adef2c6c1a08ae8ac5358a41f948518d2a2142b7ac6c90ce623d2ad1c39907ad44fe8a38f0d0a2644faa14c5470a5d4e3e25e91daa5cf1d145d94e23849250a270dc40b2dc530ee02095a2974b12a4a0e8591005e121a2adce1f1c46507470d41cd983e30842ad81cd22c217bc2698be8839b07345444aa18dca122a2adc1cd0ab515d62ba85ed0bd22a822bacab90bde30ea2adcc21180217b454445598e422e9211dc55f0ea658ba0e6cc21176a0734a548987294507365da842d17022c8491e88e90f52529406acbdb25362fda057d2e701a902ae09f95cf11c21fb40e680ab015e072446e885511be226c39986c108aa5adc9c793150aea0a44251823b0ab2156c0c191aeabdf1b2c5874971aa561b2433985b511e925be4b789710119148e0e080912bdd147e25385230aa2147c35748db80aa236ab79c29306955bc637091ec91e31d1c47843898efa155c39d83889df71b0c20687868b97074c77d43eb8bbe157447885cb07d623a4346879caae31574ab848c58d6e1b5c1a088c52b055bbe253848aaddb1d1c2f6879ca3f31d2c8fc56258e7e1e0435284d92c4958be3c0962f0bad4c962ab9324add7135407385368b8f17942e356e982220d62b73c60b0d762234959478d91ae1e2a1f4c78d07d1463e38486fb0e021c2c8c756c5856a5b12554caa911ad501e94d8899271d47b68f696e70dfe501ab73d2070df247b2b72c41d26e15b8e35a8786a8b71d24a2d56358e7658d282cc2a504b50b161ba82c507f13a3674681b720b147e636d91f8adc315742ef874722cd4f169e2814cab9f1b0497d48ef8f5623ba433c7812b9d1476ab488670a395b7e39f8041007e0eaab6ed6d31509572e20295ca801b0a341a2881f0ffe1ecc0068240a4ef012c93b56998de65a6445e56db89561222b6cc6950a590b2611682c8a7e31aec9f89338ada75b4c8f856d7880a284a952c41f25495b3e21096ceadab10a45bd456f88aa4a6c988856eada7226494d56d1a47a2deab67c42716d9314621392569553456491e4aa798a22aa42ef8aa698a3179c2f68c50ad9b042c08282d2a647491499156cb8856109c4d656c988fe14b24fbc40d080627dab63d1ff0f355b1620f83e6a3e7100c8f956c3a5d64ac2b60d52d1e795afe2f19242a61310140ce931b0e0a4c22273c53f09ce040c37b56b98d661154b5c929aac831d1cb2056bd8da61e6ab5dc66111cd5ae690b95dcad6f) (ReplayFast.packedGroup 6 0x1dd46f846dd8692377415388b506f60c0421a81cf0dba35346938af723c10d260c58d830692264c1828cbd1b3a044410782a70602105cabd83d726665b3a1a4cd83103a1dcc6ce8287251a37bc085834926cf1bc4969528d9b061dcc6ce8287009600dc3b88df723fa4d9c3d7810725194d9e0bd928d8c0a35323b9c773041d469696f87ae8ee70a9c20b818b1b06012c40380370c2a1dc49468df707ae1dcc1458df102fe1ebc07b91a51bde514c1ac9367266637b43208271083a2eca9b3c6a70c2a185c253959f0912434c0b351a58212041407f8d4d193632f40fb91a4a6af04143d752fb8212084296fc28b25a71dc46fb4dbd8aee185430b857f0b1237c4b558dec9a37073c68d8cbd022236e669381d11b0346e46a64d1b83e237d23b7c04b05161eba36ec1f903ee37744c98cbc879b0f341e2871d0e2a1b721e6c11b079a0c041548358879b0f346fb876f0c2618545be8b7f0cc22e0241bc0352acd1dbe6dc8837007e0a2402586a50d4e184c30c83b7076633fc6ee8051025a4dbc90d8d1b039e07f40528d4d197a349c8f3818115ee389ca929356879b20dc38e87270c261854154876f0cfe53346278df1096a12ac0c283cd076e33fc096859902d50f366f783c50e52184c30c87151b020dec1e6810501fe326c65e91e718ee0e9a6dcc6130c2a123c9288df72a4617fcb944837878a0ea46dc83b719fe4a3441b4af781f6040465e8c9b03fa0c8404d80f701d920de6de8d4d078a0ea46dc83b31bba33746b583830e521c541d5817d2a320a240258af7064232f407d9247106e0f42946c6130c2a123c8fe92511bed47f62479729092e472e8fe8dec9b7b0f141d48db9076637741db8cff023654121d4c7290e2a5c041d495309b7333740be82891ad608841c1826b1b571ee441883ca9b030a24a988d6b044209ac3dc88311b5635346c08db919ba05f41e54db9a31a54c46b58dab1a9a3604144822104d61ee44188cff02ee0f2a6c0c3831b02063c66e4dab9bde04240c08d6b04425494144804b0c26185413587b90f4e123c92895229b030deca988d6b07063374110811b043a46340a581cf19fe048c1db8177187e202c0aa4d79824a4b7a1e6cdef0512012c1e68831106e1ee413580050442491c6b595230926010415091b71bd9346e1db83b319fe37740c481f902cd333617691c2996b026ca594c7781360302631d7012e1a370416581c50165311e96d8dec987f0a241db826a96d3107458649938c2a1864180830f0502360a44ac0fb020e32d22c3d28d07850f1e63181d103a632aa107c993041e105c44a83c7164a2e1434e86a70e520cd4546841b177231dc1f843c7912a161c1078417164a0f1c34e86a70c2a467ca988334878f161c6c08b85041e1a9c30986970c2a186461f83b316d2359c6bf91cb078d2da62c38b69082130fe2c38d8116d230fc2088daa96d322546598b24912b2e1410784170d4e1ca444a4587970a083c20b86a70e52161c44ac41907f22ee22c3cb25041e105c34e86a70c2618545b4919f066a0cf419f970d069a0d3c02785870cbe5334928924d1846305c61086bb112a311a5b4c715187e1ca41d383fb0c26308c60b86bb0e62333419f8c2116d24844b714ccd841e105c34e86a713260cd265ccdb907663642107c20f170908a60fd821c841f08a41078c778c26305c61186bb067e0fec95988df10e630845b4c615183a5c1c6bc443d8c2a186414d827c869710f46a0422984521a74353834b066e264e4a38587932630821a5c22906961ca461f8bb92e422da4218871d0e4e1c540fe85872c5e303c0d28a12932730fcb81434b84525c8461f834b041e1c7438a8cb316aa2a342078a1315de264c34e86a70e52184c30c8715128e416462794cd066e0eac10e91c326de31dcb4c4cb38e52222a63bd70b03a206dc643433b821e0cea631ccf103ca32c24c9cc770eed0d2e1bd820f04520d2c63189930e3a1c9c3948715151a284c0cf962f181d318e1bd820f0d4e1ca41fc841086970dec114820f0696348c4c9c42d08210d2e1bd86a70d3a08a41078c3f0c26185430c8c63231a161c19b827d128e020c04382831a3632b468c8d370792011c20a821d2e0e307460b82cb1a22198c4c9834a8b0f348c195858698c70dec63194e72e4234da631cc3f29e12da634e86a7066a251c6f54b678b6605b2114c22916492cc62188b1183fa04da4a3c6150c320a7c13e420f84525cc4659820f1b790f1e5aa8c63182d083e353872907ee30fc6d592fb0e3a1a7439386a70e52185438a83c719f2083cb6f83a70752467c9b7812d039e07e40fe921b1a3e58bc6a28cb9128e023c0c080fb066e034c5888b31250a0694067420f841e2d524a3c7290c26186438a96df074e0ea48f392d2878f083c61f8dab0e52184c30a86190e2a01241db81771afe09f4140832b233a467c141829f1972365c1d38ddb01fa251c5b38b690cc64a72107cc3f1b56185430c837b078e0f246668d7f04fa0a04195919d233e021c14f8cb91b2e334c6ed820f19f2347c04a81e52e0e4712107c12d041d333661f8dab07920dec3098619076e33e49b3820f010e061c12e8ccca6cf0dec61f8dab0e3a184c30c8715025a3334a73825d1bb6022c3208dc523fa1dda107c167039e07e40fe8d1f1a8a32e407d8e27250a1fbc107814b2a41)) (q (ReplayFast.packedGroup 6 0x36f40ab402582ea54b467f4019803200941a4950c819b17f46a64019803236b409c8293051e36741d48d6a804b00946f780191b5a05f41e68cff024a0c0c64d825f02821f541e888010199097e00c8dad0c2618641bd8383070235ac6e082ed04bd0c0e1e68cff024a01240128def003236b40be8139006e31fc3098619020a0f440a0837b07060e046b583a9075e539c12f8d9d1b0637dca9182cb076e1bc44508ba128922e8c26e830906065b9a1e8c125009237bc00c8dad02fa00dc30a86170f9e1f543ed9247091e548c2498ded091615dc0ac83b7128e360a1e6c0251bde0f342db87d507a200646d6817d006e184c30c88f71b3a20746b58d27024e05041bd8381075e539c12f8dc11b0637dc16582ed0ede326c3dd8622903b16dc3ea8019103a36b2120c2cd048123de00c8dad02720ea46b5881da7a6349a1e6c0191b5a03dc08580ff020a04246ce8cbd193635341e6809b03ee360c18f80ec8b6f00946f788010b6e033608580ff019a367465e8d830faf0a6c3b9c31f116516de01b80251bde0f4400c8dad02fa491c0258d83003236b430985b7075e35ac1c188f68b6f04e439486150e2a467c1d543d1891e127c24991cb1be1009600c8dad02fa16dc6938127004a0deca1a40258032349c0938dad02fa00940a087d7107216dc1e846dd859649aa311c093020602ca012cd27003236b42db817d027200dc38e87270e521c8c30986150c32185c38a8383070235ac6e0804107520974a73802504be0ebc1768d9d011637dc1658d831936040c02595330f7a1ecca1e91fd1bda53bc96c45b78c26185414182971bee12d433f43ad85960d4a06bc6bd0c45006600c85f91be5006600c87fd027200dc39387290c32185c6f786dd2e4e360c02580cd01ae367414383491a9a05ec2db8ddd0ee60c041838cbd009e0eb401e810d013600cc58880ec875b0d24b938d8301ae3674143804b0dba00dc64d83ad23d11dce6f793670dba4a722dbc28700960c149b3929c88eb043c8dc43ad8c26186416582cd27fa35aa06bc0d71a9a0d262fe8df281af035c65e83491936024400c87fd2e4e360c066804b0dba1eec01b817b18c607046b582850f661fcc10881d31a4d0d2644f86190c26479c6b582a700321f4409c87290e2a37041d683851a4e049c0de814102e622d467f40d780321ff4b938d83019a1f4402783491ad6035c6a6817b08ea00f404d921b024631dc6e083850386050223ac0372e4e360c00c87fd019a0d246b582850dba012c06b8475059647a223ac111054e0d6a1a4c2a700321eec30986190566096c8f383970596326c6e081c72a66349a06bc111054e00643fe97271b06033436e8d6b04420a1406b835127ae37741a4803703ee03946938cff024e05cc1df946c86930654a3f40d79b0635ac1428221032a0a9c165926f048103366f786130c32042c07f81051b3a32f464d8c7723ce32d46e08d6b05964c2a00cd7270fba04e401b8d830096035c67f817325be1dcc3d780191bde041440e8c9a803300646c180d719fe05cc96f803700961f743b987af01ee04941a4830101ee1f7442c84b3094e12d46f88ded1bee4cdc2c08641039e033423a96fd197900666c180d719fe05cc96f803700961f743b987af01ee04e42db8c9b103a00646f7481d8e52184c30c810b01fe04246ce8cbd1a9a0a9c8f38c77032a46b200cc7dd01ae1dcc67f8d83100e21641a484b3094e12d46f88ded1bee16049708641003211ca1a4cd8301ae33fc0b992df006e012c3ee87730f5e049438e87290e46185438a83491be253a496d8ded266e073c68d8d9d020e36021a4cd8301ae33fc0b992df006e012c3ee87730f5e0d244638d1b1b3a041c3008d4c8ee733fc30a8617091e1b743b987751bee125c6f68489091614942bb8df5197a07c44634773891e1c7439487230c2a1c5440e8df08b6f360c06b8cff02e64b7c02580370ee616da40ec49529d2311a3b9c7c501ee1ebc36e8113023a32f46a681d92d211b763b98dee8b6f035c67f8173024a1f742db81cf1b7116de0ab83499b7a37d206bc7c503160d246ee86dd103a367406b8993193616dc65e81fd064203b40138166932720746ce82a7031604e439486130c32479c44f91ac8b6f1f141a48ddd0dba20746ce8993091e062c6c1804b006e03e4b4881cf02da16dc6f8817f2349264e06b82a703160144b88808d039e07e40fe803d1a9a32f464d8af72d21035e30a8617010a044408f8117197a37bc64d80d70a1a144cb92481d869237740c58d83009600dc34e86a70c2a185c19f828713260cdc0fe816d02ce009c5b3881d010a038c0878113091235346f78ded02f653da40ec18b06923774353869d067e264c19b81fd02da059c0138b671b060a1c025803723c235340bd881d0f5d47860c583491bba1a9c34e833f13260cdc0fe8167004e03bc0b68b671b060a1c02580370e3a47846f891fb02fe14943d7849f1bdd478634e86a50c02591a5b3c71d01ee042c08380ef1bde3534292860123f5264e1a48ddd132603dc081810701fa326c6a68cbd013607e407649939b060a1c1a48ddd0316012c01b881d0f5e05ec0bf8d4d1be207e45b3481da3fa4b4a36ec3491bba062c6c1804b006e0c0436e8d9d050e0c1c65e81fd02ce009c07680f7021e044c6a68def02f61ebc3b9c49f2a46) (q (ReplayFast.packedGroup 6 0x20746fe815708721f8442e846e8167041c08488951166367c04d91cd1b4102b60838216803300648c880190c26185caf180ad174228a405680b50516119c5d080b300d2019414186130c325c9c6678c8f25560acc12d837b059607045d140b588ce02b4034806505062e8405986130c3233ac05a82b304b60dec1cb82cb1bb6070c57b8ca91747507cad84af7974202b4514c0b50c2618648f3862dae4e369a233c0ad1742544c05ad727255502b600c8a2929be4f9c05986130c2e02b470180b52a363284696862d2a5a341205ac0ad016a37ec05980191452537c70181091c22184c30b953d19c600dca1e87f308ce13ec63f8ca08f5f073c97a40ad8032184c30b972d003228a4a6f80b3174628a400c94df27ce2e8405680b518c6141c0598183078a326c64f8af719221ebc03787bb109a311c69494df196a544ca718d2b010a022c2a285131a2a32b43788d1906b61f5c1ac82cb1a2e0c043324cb599c214446744c918a0e02cc0c183c515ee01bc4268c90993f54bc00c4c9b94520064a6f93e7174202d428380b30306184c30b803700de1ecc42687f318fe546c648c01929be327c64e959b194d31fe05981c1042d318e28380b303060f1400c94df0c26185c23384fb2a3a2bdc3d7806f0f7621342a08c9f1a56311e0db95bc95ef00dc01c803515ee3212283d7270a0d2e8e07b80cd2a3a026caec40b5ae660062056c0190c2646a405980191452537c704810903064f9c30986171c0201346238ca9006a2e8c3d7806f0f661eec42687f30422073ca718467010a136c05a80ad0a82023c663850d01dd311e00c952f14512e8e05981b71a6d2e8638e87150eed28a600c94f514512d9e30986150cfd2c46155924c95ef3234a898c92945734bc0da8ce4945302cc104860687a301441e849cb893e150493985a88ed31da41a248b3820e04046484773830605d46824507809a012c6c24351830236ca184c28311664aaa066c1092a95032e34e86a50a5a466a059c01906120334059835123225cac087821d01961c7434e86a50e4e1a9c394861503f607dc1f8859d2366097c302852d1a5e38146fe8de31c26374428883db1775032e3538729021e5cac10e81fb07f2180c02780430e3a1c543bb841107a60e6404680cb0a0d0d462fe8308816702cc18485fd19890c2605980190c26185c65895e329ea35743b98d39052200e402780430c2a18646a884a1139646446a983511a7e28a40858a2b0ffe2a94678812d2436026cb8594b91a760c249354a2b9a221ef46aa86130c2e546c2338c8b09b6024c9bd4351a3223544309861706a20414645951b0c0d0d463b98d390fae34ec1108111139646446a98d5d1aa212841488039009e010c30c861706a2322c04d8033024604b4678817928da0efc1db8d491a820c84a2143519a76012c6ae8d51094234e4148803914561ec440283511a8234ec6ae82910c2646a4a96972f282633c21a8cd5d094234e41488d3b009600e451587b1100a029c11086a7054e47542528d4f25c2547c18095a3295a0d42515d1911aa605e4aa249cb9aba35442508ccb1456322c08289cb15ee05f40bf8d412d16354a57bc7731a721f5c69d804b1aba0a4401c86130c2e1ebc3dd8d112e5a579a4e5ca2b0ee61a9c34b95492e160be4645917d139528aead584fb1aa928a638e87150b4a1dda3b9c7730e3a1c548c887768ee73574a7a8d510c26186415182b32a26096c1bd8397199646446a9817f1aaa1dcc27d95aa8ee700dc6a282cb09421a9c34b8c8b05f604140e3941f0ede1dcc69d49db8742539a065c6190c2e013c04d80330e4e1ca40fb81368167006430a80cb0a1a435ca7184ad01651d8620e820e8b6f05cca07446381224712065c4630b6e032a298c69d0d4a14ca065c01929ea006406580cd819a0062065c0cb0d3a1a943b085311c02184c30a89da8b6f118c06580190d3a1a94309861508d616dc06694f50a6238244edca2b1452198451649938c26185492848f788061e1a2b9c5550ae516de23186a508d61a7406585390a62280a231c01908c616dca978d548b6f344438e86130c2e1c54645917d037e46446a2971b2bc61dda231c0cb00321a7435284630b6e4644a6f89db0a622c4447b952d04be02cc5f148f78032032c2db89db13262c4435294df0d3a14c457b801929be46445b381bb1942327c47b8ca696cf0064a6f919119c233a467188f78a2623da588c9db23221c74393859895ef32740dd8cde93b7537c3b0c69d0d4a18543b04993803216dca6f8d2b019634a42898d290d4a0064a6f869d0a624644696871d0e4e166469988f78af62f8a231c0cb00321a74352861511ee118c3b0c53321ad118e00c899311ee184c30b85fd13b612bc23184db1a5e07b46fe8e0501fe1d843e6884d2b35276e309861708ce136c7058d2f03da37f4702882122ca1d824c9c6130c2e546c70948f78c26185c25694ec903b384c6fe85891a0d16de28394e2816702cc70385131bfd099e39893f084bf099c12f857b0afe340212fcdfb0b123412066c6130c2e578a059c5150a3237e2012d411016500666f980cd1a4e006466e952d1bea075c0128cff04be1f6c3f785f91bde042410a40258032009466e44dd809e4dda1e8c12d24350f36a9b91a286930f6c1df89da86130dec8c643038c2a185cb77425f8256) (ReplayFast.packedGroup 6 0x340c6cf8e031c0e02cc01fc03f1a5502ce35286150c2e5a6ca1d40998002322c2fe8ca2807f15fc00c8613025607a49ce8ab508aa2a4a000c0670032040407d80b30002547464184670fae32a46478099193a10e4320803f190e322409581d1018211cca2594ea8183026464e8589194d00fe0008101016603ec64187d7191e54742338ca901323274320804f00321c7439386a70e52184c30a8c89018200fc0c380cb192e0fdc5d983db193207f494c8599194e49b40eb82a1158e187464640cb8002040405980fb19061f5c647951d08ce32a404c8c9d0c82006430986152e02323430e8c10818304040008c89016603ec64187d7191e54742338ca90132327432080f700321a9c39486130c2a0304b808c8d0c3a032c4598c9907f22ecc3b08b9e8197000408080b301f6320c3eb8c8f191a088400c951d08ce32a46428127036a026464e864108720164033803b004e023c0658c9903aa006c3d288250fd64cf423981ad0bba329a065c01908ce32a4646861d190a1ca4309871503fa4bd46538c930756075c1c18a648183322464281b50fae323c2338ca90d4e1ca438a8c9707ee032c01380c1193207f497a8ca707520e9c66981d71355030630a83db03aa2ecc4d7864101ce030464e40cb8fae323c2338ca9009e18544598c9907b6075447d8bb3135e486c320816506063272000c0b3021203dc3098619007a479c00080cd18ee35bc04d8dc91a56032c1e888b319c2377c1c281d522c5032e08480011a0602cc00c86190c26479c6b781610c3a382406687d71b0e013c01e809b243631dc6e480f70e4e1a9c3948d2b07ee04dc0dc80cb0692377a065c2a9007a1c7439386150c2e0c8406595e1236e064c2ce416182121864059861323ce00046b780cd0fae361c110804f007a026c90d812318ee372403181611bbe06a43fd88010faa06bc68183d12a4233841c28140835f018c03280f7077e51620d4c22100ca090c16594b282c302cc0b082a70212186430991e7000235bc06687d71b0e0884027803d0136486c091806300ca03dc3938729064222cc9eb80ed0196340c09b82cb039e47541218e0709521fec70187db0afe055a0b0c001021202cc06687d71b0e31dc6e486190c26479c6b7806300ca1ca430a87151b620e9c1bf8b652ab21ff441983cb2a4e09a46ef8321160102d60338065104619b2000c0fb000217e466240998a4a030204bc74906ca0faa000c04f007a026c90d80b30fae119c30c861323ce016407b87290c2a02d400080f106020c8446780970182058404c8d5f1ada35a41078641176610745bf41618246006435287270c2a33b46798cf51a0231ec8e6822108724b845d985d50352201a060c6150c2e140a04cc019012e187404d80010166494c027803d24361f5c38e87270e52184c30a871507a20594b178303041e030404c8ce9199e058466f40998136494c38e820f0e521c54393962f003218740e7804f007a486c09187d70c26185404c838518ee375c6bf8dc502c330e43208c6c81830304a90409980c6019430981410f9e1f543f388012ab2091468b8d8f002630e40d640978166026c07b800101e20c8418080b5009e00f490d81230fae119c30c861323ce018c0328d0f1b2234dc6bb8deb07a233ac0da83ad02821f3c3ea87b9100218bc9358cb90596514a000c0b5009e00f404d921b024602cc3eb84670c32184c8f3805900c6019c03280f7003200ec304850d0a4a0acc0b08e011a1e364469b8d77190210e41e888b303ae08846758deb036a083c3c88793075a05043e787d510ae1f9c3cf880108de026404b80012ab216142ef88830c4206bc1ef870e875b33ac30c861323ce35dc1c294db113e376a0b0c6190166184c8f384670136013c01e921b024602d42868525056603dc1d681d702c10eb63eb80190d4e1ca430a8d171a2a33b4694933d044222cc320885f07f2348c5d98805041e108497041618c3202cc30991e708ce026c027803d2436048c05a850d0a4a0acc39487150e3a1c9cb1787d700ca03dc00c844b0d4e185444a88b307f20eb410780ed060205848c4861d2e464cf46b4864110be2ecc402841d04e10586292804f007a026c90d871d0e4e184c55f85df156a16640b0854724da0d349de48b383fa0c840764895a39a341a1d6c0eb0c3202cc30991e708ce026c027803d2436048c05a850d0a4a0acc39487150e3a1c9cb1787d70412018c353820107f2083c1e8889519be36146b681b5075a20043ea814127a60e146d7889f1b890eb600c83ad14c12256027803d0136486c09180b30fae186430991e700b2018c03380190872225466781b511661f3c42b846f0af617fc6c448b38fae186430991e71abe013c01e809b2436048c0a093d3070a35ec44f8d7e912b006421c86150c824cf45d98859035235a4210841d161106a600c803b0c261854110861d0f4206a463642b38e521c5438e87272c5e02cc3eb805901ee006401d86a70c2618546c78d751a66342c6ff8e1904420acc21c861d0c824cf45638c6d10b207f43d083f903522f2a233c4b513250ace0e781d501da0c846f340b58166026c027803d2436186430991e70246473405a425b887211ba05ac0b30fae018c03280f71ae2362c697822103a202d407883010642378c1df8217abf2055205ac15100c6019c00c850d0a4a)))) (q (q (ReplayFast.packedGroup 6 0x48ec4bc897527062602304c88b121116163a491f28ad71ccc4c740438082010c363863c8a3b1b4c37a401f80ba265403d80790082010c03e807f12821cec00f851d12f61cf431d863d0ce6263c4c3835b0d2a1a6c4c08045082e466228ec98f124a08fc305805d132a102495988df11ba235c44d882922d6252c27ac73b0ef61d241af87b70ad60e2a00fc941132a00f400f8041056e261c28e897b09ea2594365940105f20fec19f898f0d661b4c01e80432566237c43986f70a72141426484cd12d648b44bc451d8082010c15944f5930e263c305805d0e7626543bd96b925365b4c4b588dd0cbe19844c093a3129625d43a4939e89e345a444c916a89bb177c931446f89824bfa233c04925c910f6305928a87d71b04b4a43df9e7239c40dd8fe6875b1ad43c543a983da07947d1434b9dbe07a475a43499e76586c7f44327a0ea574c79d42b38e7a4d12121c6cb05f1037e7188f31036e3c72050c1811ea9017603d807900fa01fc4b74059881e45b2022c6b52475003602580471f9a3ec475f8045001a017472680a100b21b1c86a805f1f563f6406f8fb7059a24bc49583490c3a3f442788fca81bf0444b254059808e3afc7e680591fa2028e08982b280b301647ec83490145016602c80a100ba39340068045008e3afc0258fb1053e18a43158fcb1f56137c49482cd27aa3eda051c0a100ba3934497899d0162241202cc0a100ba39340258fb11f9a435402f8fab1fb20d244d2899d0c3a0164b3a8fca81430174726804500963ec47e686cb0d92017c7ec80a1094e01647e883491339028602286c90d96011c75f8fcd2cea3f2c0508fd10226090a050cfcd00963ec402286c900be3f64365805d1c9a0d2426f899c80bb003402280471d7e012c7d88fcd233614947e8805d0d960bc43648fab00be3f641a480a31349017e14f84ab0ca219fa02ec04723863afa02cc4a7094a3f4426f8fca801b011c75f804b1f620c7c022869b0142467c06f800d05ea043404d8f2a80af1da410a400d81be01141798e4d0d921b2c165804b1f6202848cf8fab008e3afc18f8fb70602015c004805900b6017c02e894d13120034a47897d130626444b3874d2b9e526444340df80963ec4050919f1f56011c75f831f1f6e037c16691c31c99037e050892d1262012c02696f8814718747e584a52ce902867e6804b1f6219447ec80471d7e0c7c7db804513121bc47e88113094e14942a884f51fa901160238ebf00963ec47e68d0d1a1601140898fd101420c9c195832f01be038c7e386af2ada3f641a48b81135210a448c40a1808e3afc02281131fa2043472681111f6e020c0258fb11f9a09e413f85b5046219447d582f91fb20b341a4892e808b011c75f804b1f623f346868d0b008a02841928231014609e21a4c3490de23eda051cfcd00963ec405186511fb234340238ebf008a02842928fd105363edc378898881473f340258fb1008a34340238ebf0142342cb3f8324814303c401580290142028c32995f7091101160238ebf00963ec47e68d0d1a160c9c18f832b065e21fc1928fb71f8e1abc077956d1fb20d2c7e684450976011447989a107520eb48aa827712b200cc4d4841d12c20f6e1bb888a875b011c025804d08fa269c4d486db0a390ea64798445008a4b24243865504ea09dc04693e3032e08021a5c6f11fa217e47ea434980963ec40238ebf063e0a6cb7442b3894e090e2928550835f044c25385252abe12220d4c1eb1c4d061e8f5939504f1058659280d188462c32066d3cb0e7e0e72065c7830821030616c933081671d34a164099813244b428991248133146428a9120807f000404c8cf1007e006422586a50d2e181468180ff195602ccad540998132181401f80c10032112c35286970a0256ac70280ff198903062fe8098816717f42804099807e000439386a70e52184c30c80991a2204ac0608d5101fe042c6588d3f01361f5c03391c323ce31dc09b82cb07ee02cca6c8d452d020d2c59d8405139d03060008d11025603040008d11007e00f407b80190896184c30c806719620f1c07e80951a7e479c2338d392e2a10f406580550606129ca7481ff1dd20d2c53940cb803200046a784391aba0164032803b1a765cbc110801b0f422094403933d01a209b204cc03f0002006422586130c3202640658067196203f469f91e708ce5c5468883c70c2607fc56540cb81320306000803f004e47346aa409980023444095803f0e4e1ca430986191aa203fc0858cb11a7e026c3eb80672386479c63b813705960264059c0011a721f5c69d822101ee1ca438a837b074e49ac15387fb035e54546a44099a9b20d2cb408b4080cf00f430c861709b900fe04c8001007e019c30085f31aa9019e08280010c06354201fc71d0e4e167404c8001016600fc06080cb00ce33c42fd8d068197354c2fd8e0a8183006422586a50d2e17e42844067820603e4000806300ce006430986150c0a32c469f8d4f08ce1f5c21c85812e5e11cc6168c6110ae115443c85a8807f02cc04c810301f20414000801908961a9434b85051aa2340c6fc8cbf1b3e380c3eb8581018200fc70340c19b0e1a9439386a70e5207ec6ef83f91a56175c1df8b6f13ca06945cb403f80ce00fa059c09902060414033801908961c7435287290e461a5c30a86170e2a0c0c24692db0a0a) (ReplayFast.packedGroup 6 0x26ec2f385ef144d320e2ef85e31449320621389cc98ff44347b2856d222931ee2c08b6e98ef15fc5b74c6d81d65322020c4010081319e01d8039006a39e2631d55b04f131868cb82368d8b069426141d99f220764767404185621b1402046718c3a1274338488986524b34357477d8e6a0ffcb5a40f58efa2222079c0f501e600a4041827887cf0ad421083e698a31ba48bf4a6589ae2992227c44f2dc9311e04083d6918b0abc4624c39854a0aac1d54b33a646235a40dc6d90da62cca12cc39704b110ee15c843a802703f440f881b0ffe4a1445b801301a530b615b967697970e9c1b8827889e713cc230445d813a11725d1c04916b612549714b9f8d6e21ccac8888296df05e42d692a10c512da60fb859a96cf5b3c5b48b0683cb56fc26f9446835b04ac0f281ac96cb184c39e872c96831b2447a4217850e51143e380d30022004c10b4af7825615fc4714ad98a2a03624c6c20127ee07fa4c2c421277525de0a98c6692e70614ab3496d898252749574299853257ca4b4c3412a69258e9b688fd09f64df247ec0c70192009c9d34787931a1e1c47e898512da1ccc9898af692b704642a8493f895a1542491c2a307ad1e1e4c6878711fb23f42058405081a24fc4ad957312451e1e4c6896d12ee1ccc4b989630d822b643c3896911ba2154af58553280525ce4b68733007600dca4889730ae6215446e8787130b1ad44c24ad98d822b6490b87868c4f1aec31392b286231cdc1884b3b8432086c0464b2b91ce487c90c496b884e25aa584c753292d2c06330864295ef155caf548998f1647bcb2946279132189a56cc03500765602313c03900761cc43134ac58e6624a255fc1e702ee0ed44af95b7237d2af65d383ff168d19060c581f90c812ace13f8281011600c424443d182f205fc789401f803e0f42554c01f24d9299600f962491b7007c46d4a61803e388a514c01f2cc9273e00f956a8a2f007c28b49af803e58c24d5c01f2c6526a600f95de934f007ca4149a5803e528a2a6c01f0a99268e00f92269343007ca5345ab803e16aa2fbc01f0bed267600f8ee88747007c1d1499b803e5282327c01f0c9d265600f94189323007c925498f803e46024c4c01f2709261e00f92d49307007c96b4981803e4a7a4bec01f2505230600f88c089a3007c26844cb803e132a4bdc01f243525e600f915686af007c1ab4975803e47024b7c01f236d00ce00f8032811b007c046496b84d247e490f948c92cf1c9c38f87250e2e595a4b2d6c72dc5258600f84b324b9257e0bb815492bb1ccc940477d8efa4c924acc36f27191566395855892af00e493b46bd8d7a58624a0c7311281255639992a492a3551c00c494f8e4a033228dc53b0a3510ae3c1934081a310ac068494d896a2d9a47bc6c311ed252e39a8e1a90cb1af4432414182e60502400c1131001096e248825a814b1354052462f850a18ba4a4c6d31655251607c96908e0f1cfc9a6457d8e7e15f21d3c73f074d0036024800c86d31c1c1b445358ef214d20afc49702bd223e146888e92831de4b2d44c78e66131a49ec6c92b1d24ee3bc960492731cec9dc48cd8e6a233249bc179157924d621f93fa92671adcaee4931803e12dc154928290234d0c9438810925f0e84b47492d8526533a0a0c1250281110e22195e28f4b137c3d2492b951629dc2018a5a916722cc206840b15b124a655492ae924b10149a74909833a5b122cfc05500a2157c3a9859e920b151c967852f158a5102480c2ef05b60c921d5c73f075523ee0da93d28c470b3c0df862291f3026caea48f3803e56e233ac4af2352570421f95950b22456c33e86c7246219d2471c1d102ad22ce96889d0912b049499b48878c3a15b45ae487f83224c02421c035020a1ec2408c1e10421201e01a80f90f4d200629280ee8ff70abc1a088b11022560a3f5c0eb0dd210b497b47d7803e1ba43aa84850cba59e4b75827709a24b540b285a28f9f17a42f78ab28f6f5294ad547a58202311a3c9c4990942449a066c19301991da636a887310d214ec98f451b897a1b5428d470f86160c1c86046db9dda3b9c1828ef885a31ae4157834105a11a4e0bc817721f91a160c58641916a1cfcb46462982f2055a052c2c301d2029221ec84324b61eac47185c90d0a1e2a04cc6e72a5652d431b407f803e0144951407d8e664baca2e407b8e6a598200fc01f132901e60e081b51ca5010e04c8eff1e02144477e40418efa1a4a00fc98f003e010439787330e62010c4d14041887a252c6288986803f10f4314801f00f601e403e807f008245b41fd86410e6625ba320c9870da642c44a540418c821b6c39a89870d6a0104b30923b24ae235c4ab895122b218dc90489550e06115498a88f88c83261c4cd8655129d007e4c3801f0e1e24e449d89352536235c8ac86408e1f261c387895f12921d863998c508e1f261c35a84210c42101448089870da61ccc86588f88db7261c49e89450cab1ccc92b462188421882320d6e5126518a6213894a8c430ad4b784609880647b22b5c7330bc65b0a21ec01f126d01761af843c80b347fcb30403d8da610a4865401f803e182402c82b700ba26544a5898712ba263cb7291ff0ad600f402096e325360feca5689648c13007c39f805d132a24944a5856b131e1b0c2c2895d0f0645b41b783fb0c1210a4a1185e70bda)) (q (ReplayFast.packedGroup 6 0x6e48424e719e0e39c479d81b91e4939c678381c31ce13c1e7b19067036a4032780cf511efe1bc47ba4effa05e3dec0da90849ba73a9481781b721090de66e981b91a6108d6ace8379046a0bda77ecffb0de240c21bfcf631eae0dfc7a34b4182f63d5a26ac4d50449094e1298b409c4b3ac471281bb1d9908c601482311e5539be77e8e6f03ae07747c74efd9fd23e840f490849c9f53cca304e379c6e44e271fc41308220bb41d54ddf9bbe393a03ec4c100f938de28c8f069c5f14ec5014e099c7e06dc0da8e2e9bef37dc7908e091fc937de6fb8e09036e38da6fbcdf71e6d0ba61748f969dd710042028aec9ac7539c6b14ee9817a36f47724ee7846209e2772c6cb05be1aba03cc0791fb50f1e1e396da99635c246584d69809e51dc04d8dbc85f71b2c17d4d399ad234e2616cc2d0b6a0be276dc28921793b4ea638379046a0cda75fc53b145d3aee19091e29d6f0a8c98b4eb5837206d47b34ea7a06206dc7534e7981860bcc04e4c6385ce54ea1d4c32b18c50d261d483488e1f19e404646db8e1e1b6c73c90e287eb0fd42094e839ee63a840dd90249cdf40bc0e88fd49ccf4cc4a324e638c1614d271ad06d1f3a079c7f24e2d9cc638d471681c51e99398e8268e67038e3cb272dcea7037e446210bc177042d38d60e081c31d05133e8c885008773142c01584cf077138c67188e351d2606dc8064e35837238d2644cc891cb63ca203cce6f00f206dc7164e5b8382398a704c1b50382396a280c6970d4a140267fce0920d5209ea58882719fd3ace55f90da9d0b271c1a089cc9cf30c3c8594dbd8e521c9c6de4e77857225e2738c1bd1fd10e0639495210701393e7d2908903d23fb26d8d4b70401085e1db8216919b27c44e689d1119a2842695c0491a5536b61b883aa9077377c6d882e99b5a07740e88ffc85af0ba416b43a9a5723c940db8e3a81bf20ec06f83a91c9e3c52737c0791e3138fe72a81c11e3533264d88c8b94ee10145454c89836a06dc71f4c85a2fa322c6648c85036a322272bc2a9192538d60e28e5e9c63419c73981bf1fd138a67d0907103ce3fa2387c70f0db5388e5438661150938861fe840b176d06ae05e80bf0355387614d823285fb1a5c35382fc9c3706ac0614e199ebe06d48044e09a09a1bc48314e078d324d521b5c69506d538068439031036a3df26ffcf3f1cee06ec7f64df985b64d2a6fbc1bb1cdd31d6305860d18e9313621192a685e31b4c626426585e209926fac6992bf51ace35a86b3182937ce5d98661176137c639a96e29bdf013402580471dc9379e01b803b006a38d26bacd751bcd34ae0268d2a9bdb0a4c1468f409aeb041c6ba4de79aea042c0818e6e9bc7297c1a08a5a9bbf377c0e881d71fb1377e7c981dd206537760f48f9c9b631bc46d8479389261e4a6ebcfc91fae18747d44dc1876a0efc85b4dbd826e25ea43bc61710ed36e60f38fe09b6336c40e881d71fa1362e0248d8a9b6707847594db1a04e07747c54d8f8092363a6b4c1071ad136be18d83529a7334e46b44dad9f0a075c7db4da183a2076c0ee901a9b3f0fb43964d9d851a0a4c81c4d39821634e26c8c28f052e426a6c7c04d00963eb26c5c04b008e3ada6c4c28f052e40fa029c053053602326c2cd851eb60a447a04d85851e0a5c7a44d83808e3af2050cca9014136067c681db202d35fe048934285cb0b94b0b4c93809e324a6bdc053011930fe1108c3e9a3704ac68d4d778e7e0f4c3bb4d759aea04040848e849aeb399c082904e9adf13448c54d6d9ada35bc08280ff1c3935be73780f91db535b6080810901f638826b5c04f021a02326b4d1d323a23baa6a7ca77083a2a326a6c6d329fe326cb584d49852634ee9c583449a7303f476d4d3780aa12940464d2b808e3aea012c0252b652afe0958abe9a532d9c592499589962652364c6c90c6b1cf431a4d278e4a1c6c25b84ab0b31346e1da80b8870334446a08ccb239e35141c081bd13a1345e0fe936e8c6707e49b744698c6611a2062c2e30189345602580471da5343e026804b208d343668690cd051a4272686c28f0526425a682c1f923621902681cd031a0a0a5414390b89a0b340c857828b219d340e1448297052642d2680c2972c3920ce18f829b04f120c614783b527da20c441987db0ffa55040aa4cffa6c600ca2acc3770ab120ee06f81c510750ea60de81bf1c51037e72b80de842f0c1c10b434b83ca0ea40e881d71d7d069e4f889b1034e28220f2c1e507520d2a0f2cec11f0207c47f54017a52e15b4008801703c933ce11b898699db0dbc675c9f113ba10745094ce18e8e279266ec41b13dd334e1b789f0999f1cec9d548af976e22bc5c14cc789964832479c195023a23ca2e2c55d0bc2171265fc2b7197b184c36486ae8c130ac43044cb9a30e45641b2841d28b532d69b5923c9553013c5544cad85420b841ad4cab89460a5cb064ca982fe060c0c28f2e8c632a0454685df1505115e289845728e211c22e0c6310b8249ea1d4c1d30751275639b873b13a9329e78f8fe303823962650d0711ed206d480c4233846609f24f9c9df144210744f94c9f883227ba64ed0051e4e0e0c7f94c9b8e921d143a38b9a9933404c80a84df1cb1325e0dd81b71e65324e088808c99233a9481781bb1ef5323e029829f011924b60c0892c991b152c2a4808c990f) (q (ReplayFast.packedGroup 6 0x1774606405995e62ed45d48bab24321ccc02c4af3a1a610143a390cf21aa30ac60586b50da64c6c30487330e622bcc12b8c54a19f101420e8b75243223a43d490cf0e662dda615c4050e8e445c6154f0b99723c2c3c65123849e18da88cc405222f32e446b83651e161e2a615c4050e8e445c5c9921911d21ea4a52964f275230aa88bc4050d6a1b4c904931b11d21bfc8b887a922ed095e12b96f4a1ab1d1c0d285df2369434e8698405219a5ad2869c40516ea486447487a9219a433eb2796e317ed43363998fed8e6a2d2a5acc7330e6a2d622eec5dd1fd9432e20286b52412188485ec8e90f522b5a85cc5f91bed2ef63998731177942c62ae85dd216248fa85ac6e52a5142c63d59650a15f183429a509fa136481a3b6c0ff0eda4faa84dc417202141ae39a96e0a02352a44d247698d6e1da2347c77f0d1d3fb60d295709e7f1de4399855526b2593a772c7510e7a493a704ce091dc93ca679481b9037a3cfa794cf2903863fb275ad0111d6a41aa848c74f06ca232a736d07b204a06dc7504a2b94563552719d5211a89329e0758ca68f1f101435a878e994f1ba41a69394992f329c64b8e6d036a38ca45ac8b503fd092e208841306e2092c1d54ee59e5e39a40dd8fde842f03f410b4d138d3a0c0c29b494f929e344c84f828d219d39e67728e7901913b9627f8ee4899b1e0434c86a1099a554a82acfe103d23e62827d04f20aa41ca7f3cd991fc607cc7c04f9f875a4e5c5564d13852a344a7c5d05d1e760e0c81e4e3585521dda6c0cf8b1c6927de4fb8bf88813296c545840914c5079e6c08fe720de079c7cf50898526523a450c10b05262282827d055209d421e8178fd503ce339a068c0d116ce2a3283ec4b1191d3c3e0bc817f030a3c3a80dc4a3093e4522685c25f11c6342a767c8010056583a2e5c305050e4bc20efc1df03aa172a0efd01b03be3b3a82ad0551b423e440f18f888a4707842915015a982500c29786e50aca5784a434d9983d207bc7cd4199824e0664af640c5818a0b8c0148d989f831d6c3b3818b02d13e2e7c581d503a23f027c5d01503b63e2a82ac1d503a23f1a4afc3b512bd36069ae8d80804b024401243559346473a16ac6770ea211ec98c422d85420b54b7f90d506aa08b48694c45823241546225067810251ea82ad33109f1413e7f581e71f451c4e389871b0eed10964e696cb0849412e3a389e58e922792823c6e9197d2d163b187570e5927ee5a289d714b20ffc4fd503f99361e525aecc9b0f3127be39987310e6a2d72212c9c5084a27ba164c6af013a0b2281cc277066d409e26096a089871b4c2614fb18f524a6a4fbc9f715c90f861f088ca90eb21d42b94ae187aa3ec2203c8b314222bb42038b528807100c7758ae1081a2eda201c9f1138e100c5085013ac160e9a338c2910ce12c3658694851645402615c80329e7b4ebc9794097a4fe025c5c14517885a145a652cd57036e329273acbb5034a302a730cf69203206ec74d4e3d9c7a3cf473a81bb1fd538f67308f27036e38f2730c1c1036a3982802cfd52c0640ba7fec497093a448a714ce291ffa076c0e890189ffb3e3c0ea8fc49fb7124c24c91229fb33f6482981031ce53f6608381011d0d3f465fb8c1308aa2f6a7e6c6a522c13f2e00c803b007e341c0248177025658e27dbc04f00aa14ba1f5c3eb11d13ec61e9808c9f5b10745ba48d3a4561e2446b924522b2234a7d5c7332d6a2dea7d2c6730d913e7639996b49f2f2ed42108b2088c70c2c23148f5847223d278ec3ab0829367e0658d9f08213b6635a92130759221635a888486330c6419186ae8af31ad42bc83ac95a31b4c3688ad09b6707b476c44578926115a694cb672e1e34a2408c095102110e621c849108e5356e24c895686974a144a241e589a2570a0ecc34b03ca07640ee8db29a9713249634d1385220a5c68183af2121238e09588e2883f107c6ad8d1303de352a6eecf1d1e3e1bc46ee4811821220424b2c6d312c9148e0bd85229e2b0a6c91140a182f6028256cc0ff15b12bde0c18af692d31ae44b4487f825e21fa471c17511c5201e02388068f9f178c3e74e4f850a504a6c8c17328d12c2608a8e4e929f0a4c6c845c1854a1702279c4ad09e524861428920854716cc584425985460962382c71f129d094e33e825286d31c141b443138dae0c4a055c627015526ae01689aa9bd3108c98444e78d6e139a291c1010a4526be39f89ae87471e0c1d14a298e7e28a2673cfc5203207a488f441f883e075c0f18d24883f37a40ea8d3482c3339c78a8d5681a30584068841f17713b9604e8ee49f27470c16f85209f1b01340238f049f0b041c08490ea9eff54b40ff4f679ede40840dd8e9e9ebf4c9cae085a2868b3a0c28a8e2481b303f406c929106892ace3288ab29da73b4c21741ad812a06b27adc3b507663eba7aad2ad258e174a7a6c71d0e363b9677291a29e833d046fa96d89d5b144428a8eac9ddb128433640fb81f6041c7764d9da28e3a9426f91349907367481b828f2095289e7a68c83144e17a451f4f4d9492293c2ee8a3089d7112c00c8331065213aa7a4d209241e14727a0cdf505f21a8c2964f338c2e1854352869d2d593bf677e90249e3f422482a86f120f93c767ee8fed0de23f9278ac1b51a610d3e5098a090bbe281a1a6c34f069a0232783d117205e) (ReplayFast.packedGroup 6 0x11b66118c032d462faa200c05905ca10042058b4916aa2d3491596e088030164172840117da2d548588c048803234c5a4906b17c50b961728415018e30340638b4f17fa303c5f28ae92caa45a2063d4a5230655944e780c70bfa1a2406f42e585760b941fd8369181a0086a529565139e4f142fe802101bd0da61fd840b1286273c5a742e588023034a529011184610b45f58c03183e2f745a98bf9164648642f4846d0a761cec09f88ed0ea20da43b48c150d2a1cf417244018802529425e8c0f294a173c9af83ad16c512f620094a517c910062008c0f097a10045fe921911d21ea49d48bd88b9f235c8ac921917f912f65f28401a02210b420b83d9080212f40e684e324863082271c8e90f521e2c3608bda897b404420b842d08021ad42e78bdf097a14ec9d488df10c6138c05386570c0a17f4a808e828caf404421686212a5a05340a781ff004e5152310d0b90691173e5cc83ad0a37235c8ac937116f110065ac8bed0802309c5948929172510064a486b52dc6235c8ac9371171a0f9e3a3931a86731b9c19c422d820a530a020c4c10082100411642d38d720d0415782d287ab02c4744436988aa21d435e42e58ce64c3216acbed15de14ec462422d8df6146a02cc22d00b22eda04bc7470bbe4bb202cc22d00b2025c1b442bf857e40e213ac6e90ea257f413a409785aa308c60681a5012d0b5616a969f00aa03ac2698d130dd254fc2fc85cf04922984395969b2d2e0afc13b95972a520b94b3642d5aa7e03ac29795c12bb6176c8c986a90a62214437483d50436554c6118c0d034a397c8179025203a177c1f342758dd20b5413a8b3a87ab03ac2988fb70c0e1d643b283d488f74ebc327443dabc214ba1f3c4df185d0da602c822d07ce0da21f5c67d24990da61f5884506d10f9e02c83e70bfa4ab21f3c22d167210bc1f343699672308c59a8c65240e45cc1b443e784060804a9687b7192d0da61b488af16190da61f3836888331b9423d86770cad0fae1f588451846025e04b8c0287d71b943a895fd07d6152421e8b3b083110f637287512bfa0f94347441987d6152c2a38549085e134c3c086e50ea257f430a835904061494ad593790cae4c0c32e85b51dce1abc36682f508222b846d883aa87d7134c37287512bfa530429680e708f625e41f28b3b0dca530407084d30a5a11ec3a895fd01ce25e41f28981085e181c2ec95ab07d61dc410094b70496037a1f5c35909a61e0437287512bfa1854ac585b51dce18dc35786cd05ea104439f8ae10eed0f963a8867904e6562a1eac0eb232621441ea427584ea19e4a9443d58d521ba4a9f80eb03fe52dca3c947b09a24fcc040824b2aa6037a189c31311d908b61168bb9045a016460296d7170a0f54592953f17be4ea446b924501d62fecabe95c5082e303caed92ad0bf6080a1eac4192afa2fea161c18b28f508b61168bb518563002116c05907ca2eb435a822d07d623a43d48620845b1d1c21e86e92a7e1e04269969f2bb6015418184a70a960b0c1fd840b08062db45d58ba7168632fc15b86551762572420b856f2da631b4653822d0b4a197c1ea901285871774aed85392d3e015426986e901d61b4c35a96e32c7a237c20b88730dee0cfc63683392d2e0b0c4bc443d96ce482447487a90bba59821f2c6d307ca101421e8af317dd10f635a8747087a5a7caed83030d8a1014399878d19722dda362c43d2bb614e4b4f8055080a1b4cb1e84170af20cfc63696970d1f17e4530443d96ce432a1f5c6d308790f961f2840515be1ad4202878a87cb1d1c1f586c52a7e17241f246438e320d74b1a93448c431e142eec733175510f67358bae87d710141f58b211cea302c7cb88f107cd0fae20286b50da618843628b1a87cb10141f58c0f17be15740d2896d087a1bfc1f243eb880a43546058bd907d648222e4c41d16f5146e38487010e161a3c2e4446d970625ac60d4369a6a62c2a178c455262901661788c0505e2300c178805906d10ff646b915924aa237c43988a30e8a190c28894fe86d30da41fe8bc517765bec5e143fd86d210145f188d317f90da65d6846d180210143c383fd06d22e5465c88d707590da635a87450db2183420287332c9e5ad4a4f931b11be254c431887306d2146c2a9925f171214ecb5c88b9113224ca1fec3fd186511b62028c530e665ad45cd42f185e2308c02c82f108da2ee228dc7790e664d643c7446d983a18343a58bfb1e7e0d945c242f1927a307c02c893d176e0bc42368c430e8e1772236cbeb0bd248644768869183611b428d94a517b924f649e8bb500b224f45d98ba924322cac474865f0f52252c5cc84031be64db45a1493d927a30ae5c08bf7083a55f249ec405127a2e6690c88e90f520eb249ec40517c21cccb5a8b7480b30164602893d18052bce39996b516f12b7e46b8cb916f124f65d6893d16f12266a7f8b990896226456f493d883a1d2488c43fd8e665ad45c6405980b20ff461148998cbe1b221fecbb92dae30845f686b507fa226460743fd97da2fec3c788df10c652945ef92150a7624cc57786bd08963e9460b405980b22edc1fe8845012f025c60643fd8ea2307c5f585e9243223b493f8af307f63bac1fe8b53294a218c5fc8bdd0a761da435e86a3127a3052579d093294a2f7435b84bd0ed259c43738b228bbb1e54474922917d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b167f08cff177d08c611582308d1353640a793cb29a6579233dc9a70cb50e3639d813f199e20ac1c6461b82c64bca2f8c6490dd5173e2e781b903863c822e7cfe5037a3cda2bccf291d6915a624f87b48abb3ffc7a981b520ad138e75581b51d89122e0a7814d27964f6a240d35119e652aa1b1cf3d06c60f5a237c49f0b5910ee2cd92bd0b3a12aca434205840a10ea060c11701825192236c1bb1ec5117e0418c468877104420a9629058a1ca41bb8cc6880306ec7bb40f581ea4ac21f8c61d0cd90f9e60c826916410e1e2138b7a86af0c1c06c43439c422d0c2028b52862b1cf433d845e8627039c11342e58686308a16bc341162d02a605485e30bbe2f8a16ad0531ff606dc7434275a0ba56bc7ab40a9acd62f92010d4f903720714729400780b20b5400380212ae602a41a992dd05ae0b9402c82d5000e0084ab980a905ae09d420b8c1f1706306c5918aed2bea2064476923c84eb55cc05492dd06a609d4172d011180612f460685df21c909d630a87510afa55cc05492dd06a61cfc3c1831304ea0b945968b2f166e409c59342e581524b7417242758ea21b9430a8274862718543a886e52bfa1e0c26994a513364a4c95d86af12f2448c36642e58dc2105c30a86e52bfa300c60f8aed0e8e1ae415782e5181a177c189879c85cb2bb460f841706de1e0c26994a5139e266c5ee929307f64aec35787fb12f21b34131950e85af00846114275aade4b3c8e181fb090201e48ee85688043001c010805905aa55cc13a80a9885a03ac90180a90fd509d616a805904ea0b5c37086d316410b5e16b8c0115d61d1c2ef840d23e90b5e35a82d711d21ea43c58785081a1ccc57242d787ba0f9a13ac27516f62c6c60584270caa2fc213ad4a520224ab457884170bf23edc4e783fb0f16235c8ac83570e8e031e90482748043001c16a8059004210b407592030fd64ccc054c29b2d4e080a010c05906f60084ab9973518422c9435a850d039e1b5c577840d055e0eb42bc88df1026206445188732cbe0b4c16896cd0dea12842a0886f10d61ffc94295b3062a556430d8b85183a508460b402180b2073cab98c212e6a2c9435a850d0dae2bbc20682af279a15e446f8813103221ccb2f82d32d9a25a4054865f094242d42a0826310d61f0c18a4007800e307c0038c03000e2d4c02c82d5000e308c01086d30f06031c65982c1085a480c3f586e9202238741f8841505ae12ec97f8c0c818f016416a80071706308c0108747070e0b9406343878e8e1dec1ee855d11d2306c30688c917f10b9621d8c0d255a17f42fc85f505c900865a980210dca1d1c23683dd0aba177c4758b830ef60d7c20089712a5610541a992dd0b6a369484c90dd070e232a236c46d018f10540638c0c88db00843728971170610ee200855328063032200cb230ef648f42e788ea87cb00c424543698aaa4c521abcbfd2c4e1a22003c05906ae0b5490180070fd60a6c8af888a86af001c02c835718420da42008c0086d3206c1b483d9181652940e684e3207d0d5e1ab8c0516f20f9447487a912962d321abc05906ae1d1c236836908762dec59e90110e6a105cb1e446da19a5b8221dc36908762b5c46b915926e2426c58d443b884e19547f6966286af001c16a805906ae10540638b850876303a1abc357170a10ee2ae86b50e9e30748578b5486af2e143a78c0f0686500c95685530bfa17e42fa812105cb3edca01872b09a6094c13f843b06ae039c45a9014800f001c16a805900423004372861518420b94200cb5f2dc10b961b4827511d2138c3d49235294a0b945b14275970248f4590400785aa01640038021885a03ac13a8202800f0b5435a8007180a0084236878b11ae45641f3cb7907cb48f458c4021980a1b944b88b190d6a00843c288d722b248f45bc40218e6a1cc45b0400780b20b5435a86e50c2a1e0c010841506a622cc06383e50f16235c8ac83dd2e6a437400390db0bfa17d486c857f1f6646340b58e2d0102399c94943e586a61b943a895fd2dee1004003956f259e039c2409463006500863728615246a00844b883e480bb1d3c02e43e587ca1b4c23796e10e6a2d1a1f2c3430aba2e143a781208687102c5aa41218d6a1de43c588dd16aa017460b40218dca185491a82bb0ea257f420c86b50a1a1e0c0e7836908022694269940300424c9c956841705ae48048e38df90e2e17f42fc89ef05e657946fb8d75024238f403c92bb18ce1bbc4bc83e707ca2f7c2f8808d0a7a22440b88b250686265c3d9440188022c6cb688c0e8d1f4d7c5a8465d881a2ba22e7c05d182912f65918427170511b6205840d15b5100647487a908024ea45ab4401ab9e2f62172d1691be22bd216ac2d508da0b5402c82e508022fb460296530f562384ab993cf15dd100616a805905ca55cc25e8ae317c6103420044bd898a234c36f840d25fe2b9a16ac2e500b20b546118c03181a2fac90c94a511da55cc5ee886315da485460f42d580b20b9425e836f181e2664a52888b134255cc5ef8b2507f60b5461044bd80b20b941b784bd0b9e1a2432e83fb081a2ba449389a08d132ff4a52888b17de2f5c58c8ac516f1197690c88e90f52197457493b317e11976a52865795e21e2a2e7cbe5294a222c5f08bd3162a2b145ba44bd85ca55cc02c4401a79a15743a385df16650b9602c840105ca) (ReplayFast.packedGroup 6 0xd5ca67818302f63dda1abcedd06ae412218dcb83219a0c6a193cf8d1e8609d42948edd20920c9c7c5830715f914a6359892d09221254898451f97be2f545ed865517b912065c18b7316ee5b4c5be426180a21d4c08c85290a3e1ddcb9b826112b602f4240451f823212d416c895b0dd613e2156c753023217fc38a87170ec61d9c2cc84a70a3e02342a384e909f20ab432986ea8ecb2be457f8b03160a48bc57d474f85ce227c71a96848e9741c40db8e9a8e27015c7c58d3a8e1f3ddc0da90288e17127c249913a8b17163c2c54709800e04ec2d9860689ff13fc71b46b39ede06d481044ff8a221454782448389fe120c8a2849d225119de76a90510cb7011cb0646598c7238e40db8f228c7307040da8e5c8c37186c71581b71e2d186e0e081b51ca10dde1bb8fdc8b9f173c385444985be019c04d91d70c3608dc224461bab56026c086832f28be3d34392859889ff127c27f4541a72a437c19940a1814232a42a045cb850209fc014808301e116562e590648647045c1919552827704ec2ed45418a82416a2c3d73712e9156e63082f88a8305f40c08f3889ff126425091328427084c02680471e05084e3d994c310de084cacd85151e0513eeb06962d093644ba276c49509364482241c49b094644ba21dc49f0a8249cc2374381852a58b2189c753257a5cdc21d424d96922d542f18b4e840b066c16c413b8276132400387530bfa16cc2fc93812a7e3edc10284fb09fe09340658411082a0b7c18982ed131e18641628375241a105c11b848104c6168431c94870eee1674397815107022d4c59e8b5516a219545a543818d9e0c6c1af83810e92161c9034381983a308460b8b250cc220ba18dcb83170a2e040228b7e849b0814003848b1f6e54fc26d8577039e0934a31898f01ce02f41a9840706350936003848b068610bc694905f200e06d47ae4205800e122c7db93810992037c6428411082a483436583130576519c4c782c506ea081412691a90b3607f4a14420585f2467411b413b800e04ec1fd80cb082210542d986cb0576081427d84ed017e0bb405e83811966222c9c9871923ae1b3c373863d08d61c4c445835d07460f2407a8bfb183a303c60b8c230aae1d344a040f58e92120c6068bf918e6178c07a4483a6be234c46f8c091816301c4518b0087132fec60e8c0f18ea1d341c443c997da2fa45f28beb17c22f9c3a486b30aae398a1c0c4ed0b6617f43a9919b03fe080c028816502c60fb44bd94650dd6098416c94870b32194c11b89a685b319dc38742618ee21d9cb9b8975297e196a102c13b07f61c4c003813b0bfa16cc2fc87530916098470486211c7a10441fd8577039e0e8c1e482050e2e1c642ce85992c5205440b2846b082e07f41c68d6d0a2a3aa410a87f310fa11bc2ad81c11d5d081609d83fb000e10442fe85b30bf20b641d182610ea6122c64286211c7a105415d86cb0eee0e0410284171b3e07f41c685950a2a3ab42888ea90382387a102c411040a58a42f891d687472e0c5bd8b7511a62e121c0c65f1c7a1d4c2cd820103fe066c21d84ab082e19cc72b82f904720e041c683a30bc63034605873524ad0e8e60b862518450e365f68be917d619545f04381970618945be42d988221d4c1ed842d11160814101872b23ae519c07283a284c304ec1fd8713027617e420a86cb000e10442fe85b30ece098479e82bb06c6021c61687712e6e058c95e952928ce112c3a9859d0aa60be411c83c5091638f41fd838d17e22f842f18bfa84c3104422f9737082a1b2c216888b040208148eb807f28ce089eaab91a88277001c3a984db0aee073c2fe85b30bf2122c06f84fb09da13fc09d82610f06518cb0992cb03fe01440b282d90702089c18d84070576471c05e83f70dd6120c019431b9a721c2c18c861b0e12588476b8fe10a2a1db216cc00703fe058cb0985772e6e117c79e88b5124625d469c8283284e3d0c203870b05b20c6418d861b8e963cc40bf90648633127c24c910885b3012c0238ee284c3001c2fe87530916037c09d84ff09da13ec2fc85b309b615dc0e783431c661c2c217830104c2186c16c83191a42351c0da8cd885b315748e882d92c423b5c798906120ca14540be856d1395186e0fe833113510b660c082150fde1fcc942887d08de445456c8ef284c31dc431a82610c3645ea130c45f2e6e1d4c24584db05b2042432c82610e97060c0bd8f608cb3117cb9b80bd056e1d2c7958163075e196495e42618aee470c8d18261116a00ac7a18283053a196424487931bde0c6eb0694c3222a1454779413b8bfa001c3a9848b01be13fc27684fb0bf216cc2bb81cf040252a4101816502c6470c086809b2336019c9e482b706861d2c18d813b0e272d4c5aa8b4911a62d3a18dc31b069a349c389413b8aba1c2c06f91c3056e0c049e482cb01360434795813b0e26517c68182d90302042402b95c685b30b64798413b8472037c08691c3054a30ec6b5848f0cee1e1c8cf813a8e974bcc4918f2a8e173864831413b81be04ec0c081090e13499c2e5d649201504ee1658f3120be40ec8218d0f0276042c2e547019e223e1c0dd8e46889300cc4c384488ddf3c6c0dc8f2e8d8b3bc47dd8217217519ee24f846686ef06f479642d9a0c241942b686c4844f518c1a991e523ee0b64060822705520fdc37583770cf5)) (q (ReplayFast.packedGroup 6 0x16e62dc83b5076639147c181b71f2916e62d083b71cfe41140db8ff4804300847fc436b86d60bd4703920104b90c6e18d8e8a8b433e6c72481b71f11167e746900088c753546aa41d588c607546dc8f988abb069454144e389c63b5a0eac1db03aa3e1a231d05f1f760744803437788c641fa0e1c55d06ee06e40e18f188b0f320c1498ded051a06d47f7455dab8e41322adc9170c4e246a2a0c6150f02134c9df423199a234fc0da8d18830f08c40c3452993060fe228fc5b10b351356793901f193a40ac7f988872065039e07384d486c70d8c2ae451785764cc207ad4c901e90f7e32c83de8a1732c469f44d7991237fa23ec2f3013a0364222803288db3f0c77b90f5217e085c8704463836e3a8a22ec2971db5030608b80c0838b11740e281b91c81117672181bf1f01112601d803921490306060955284f7194413d44439b823d6c7dc43f18526118a1f5c3eb03022d021f5d05d02fa3cea1e7c11908b90f262ce813b0e562622130c26120050f168799003037e3a3a02bc10700ad0e261da83ce86370e2418d8e68871306e40e28e5486c71bbc0e19578857f34a415f431b837e3f7a15fd0f10d8a43420d9c28d05260a1c84540cba06a410414290368017001c06581b1000e032ca48855f0f0216fc2bb81cf0bfa17d42fc859f0ea64fd41518fcd091605940b195c1063606cc6f3916101be188471e86990d5a135c26c841100660f648088517132207340fe8363168a35b40508e0909060afc03c82e10ab618fc1c4800b1b0a0a5c14781c11cf9002e6f384430892002c31c8eed1ed618747a2438987be36241e442bf8de20a4c22183c48367032c0038fcd0366045c26691608367001c06594912b560c6c15195c127ea05943a9848b0bea167c7e685f90bfa157c3c085bf0aee073c69c838922c21a8426b84d9099a00cc042845f11aa028431f8ee5057e10bc1ec89cf13220bb45a28f43129e120c1f584430892002c33783f122521bc4873400b914e21c43f3806f008e002400581b31d950fc633783f1214e1bc484a44498b5a58344408879008e002400588230fce06cc76183f11d91110e221902d036a3de2221c5ad2c1a21e4023800900161f9c0d98ed087d734e42df8677078a0f2483c90810de207321e4c5ad2c1a21e4023800900161f9c0d98ec0878b3b8432d90828713001c06594912b5617f4101431b800e032ca488753091617f420a967b01bd0c4e30d8e6481b30b7c17986ae8197032ca8080d8849b0fac221413b8e221c5c2ce40d981b2032c09d80070aee0c4c301824c8627180c3028209221e3d8c889962102fe0c4c43c846e8627073c94287db118e3ef40fb900d1dea094e07f851527d5093600387530686101c15d93c907ee07e49ee41219d2611b480640d98196104400387530c0603642ce872b11161c5c2cd821b04320c4c24281210b0e16843bb412181961054301800701b2166c02a831308f22cec1298283090a1e1c09d8219043613a4286841105761d4c2ce872b07f207ec20b888b0c0a362c090877125e609345fb8bf517e6198418d424d89060f241c4921d02161bc412692708243032c20a8603000e03642cd8055062611e459d82530276086410d84e92bde1214302841105761d4c2ce872b07f207ec42884171116154c38b83fb0eee197c61d82a905f2029c090831b86362fd458b8cb517f50486224831b0a3e0f143a68cb51846048461043c59812219460843138196104420a82bb000e1d4c30180d90b3a1cac1fc81fb0ac6086410d813b0b3613a402a8605062618fc16c847d290e2cec979897512460a0c6c582371e8606ac1e28be117aa2fec5f8922f17f10f1624183c90712487408586f10cde21c4037824d87a204f47bb40d98196086410d813b000e10543018411057607e41fc91d709d21c6416281f702ca01443a98605039e03641e2850d08f212144c78ca716760a0495d82830e9e093436d8771162e0f241c4921d0de22c821e2c4e90356142cb9b92f312ea0f1436d8333162d142e3bb948909560b64061802b091113a68d482531a6d0f1687c83c90ee24bcc49186c907121b6c19981ab0eca04fc7bd8f471eda3d3c758861d0de2145462441ab8a16132c0d540d985960f143bb865f0956323c16c896f187619f414182a923521b6c19980d910a257bc17c80a7162e112658d8b1310ca2c7206cc6db09124b240158e1b1922389427e834501b10f268a08f730ada44aa1c4cf7d229e15b489b4327903648e43a293d8855b406c250914e84c33e3c7668ffb042e3fda126d0fb20063d5c87e8eef006e05fc24f804701fe573207ac2b70a820be2065c7090276001c2ff80cb1c6239c48c6848b29d208040ff859b0e361d548e195ab227a06bc19893928197001c06587530915032e09d80070692105417382ed05e60b2c20882bb01963bfc1fd87090bfe073c1ab8261009e026cad58f930c3e13a427c875d25961b3c373830107b6222c16285b908920d744ca854d08d60a0c15683c5049a0e8c1e480f507110ab6a4580a104ea1c4c12681071f1509862ff835706921054173948b000e1d4c17682f30596104415d80cb0232080c0ff83ed085a01440b182ad04c252fc28685492c563234061889d2aa60a0c01486e505020c9a1abc01919ca3554697950b1c150c9e7a181cf1f1a0c9c3b88e011ffa) (q (ReplayFast.packedGroup 6 0x52e400b8337066a2cc4033401f803e1a9c39483f70426006422586130c2a46ac4fd8a0d13f21984b8a971f1c21007e00c8d451b9a335ca858d1e8003000405e8ba113b6007c13e82f9aa5a0c0a13ec6970032112c35284fa841f175c2ed40bd803e0be4000403f8ee618b200fc00104261c7439387150e9e5c6c5d089db041e251c1fe803f003e1424a5b403f8e4e1a942eb80bd003200ec38e869d0c2a185c01f859d078e5784923852d0fc2289c23142598032112c35295371c35083e29b83511aa502f600c84990936380a00bc20f085e2d9c36240018032112c38e86a50d2e1c54000874f0a0a02f45d08993091e133c00b40bd8032112c38e871500021d3c3b89523017a005e10980191c1638146728017194502f6000801908961a9434b871d0e2a1d3c27d40018c0e1c9c00c844b0e3a1a9439486970e2a0004282848c8003006422582130d4e1ca40008ba10e1238fc1768259039e32cc4a389cd07f20ff405e85310a1622fc388425980022e84384865f0e5238fc353894707f21ca471f840f0e4e083c109869d0d4a184c30a8417086a175cb3485db10824b3c235871327c2275452a8a5724ae27a2000c20f04260064225871d0d3a1a9c30a86190ee2548c0008d7704fa369c12c83090826109419a8b671bc2336c4a88dea884b1a7435286a70e4610bc96296692b5607f47744309839e103c65989cd2386142a12cc213003200ec225869d0d4e096419a9539084a34e4a888de119b6540c0bf927484b31a743538431086a103c63540018032112c3b895230c32096410986a70e52185420a84110002073c65994b90612273428583f9017b013c35287270bae176c05e81fd1b79142e00c803b1a72142ca88953d2491000620886a70e520fe400c844b0ee2548c393820f04261a7435286a70c2a186420b85d70bb6136ca5c84351b4e0cdc42085bd0a1a4b3c2bb846b0e261b6c000953d0eba380c6968e0f03ae1fda389c615146e28d49f046ef8932005a36dc01908965c72362c2130032378466d95091a4516f6391949b1ad1161e2028bbd26722f3217cc6a70d2e0644a89839905f1142604d85990a6222fa1fec6c507f90c0e01f80190c2a185c7058d551a5e35c46da8d0709360a3ca1b812b03a21f847e593370aee57846fe42f9882a4bcc17c41458ada0512109c3030c060c0c10985f529a10c0e18186050a12084ca6845098bf20c0e181821300321c7435287270a121754303952d031e1674003820f043a382c6518e131c0a341c697810f09361f3c26f81e90eda331229bc18503063502284c0190896084c352869709f71414267c71d0e4e1ca438a848dac5e176a231cd591a1634ca1fecd611b250c0e109830308c6180c109830308c6181400c844b0d4a1a5c28487270baa083c7058ca319ca384c70281050ada05fc26f8c290bc6177c21d43038bfa3214109c01908961a9410985bd07fa05240138303091a04543008e1a891b0c0c10985bd07fa052401386150c2e16ccb55848d0bfe133a246ce132a5a1a7435295ab018614dc0ff81d9023213fc40e8a9a87fb0c0c515860304250c0e2fa821284bf14342464231a5560f1c27d42138032112c10985fd0c0a140458495ab198a38147058d2f19ca384c0f6851501fe4fac24c856d02fe4a22109c7270e3a006410982310c0e54b42ce830304be39bc7058d2f1a0e126c0958b6e846308c45d08c4f299a197c2fc8213041e1c7434e86a50e4e1c8c30986150c2e1c54a968689079a1674ab995e1000e14b412f884103b22aec55c8a9b156a2adc64586bb0f162b441fe42318bf2006422587712a46084ca8981910e521c54393871d2c5e185430c86172a5a5c6c0a485db0b3a048c26d800729724aac118848d0a1a0f1c27d85870c5b354c0bc8cf08b0f184c30a954d0416141e7118a8889f700fc00c844b2a4600eca618e0327ca13ea1e3c04b009233d2118c6a70e520fdc34e86a50a5a1bbc42083c6842728ac38e87150db61d3c393801908961ca4b1786130c3217e42ed84db04621ddca91862d042609642838d5d18f2552466594e518b1096617682588a0f5c9ca9e800109b61c7438a874f003200ec30a86170a0e470c2989511091a15dc3b296151c1e380c28a8cc08a0f54f4000805509b6006401d869d0d4a1a9c39186150c32185c05e8ee90066141c2bb81650eca143442084892a220cdcb9b9615086a55cc0688de08a0f062c38942138032112c38e869d0d4a1c9ca8385990a0e14b4000953d000e210410942318e521c54393871d2c5e176c26d85f90db61d3c118869d0d4a1c8c30986150c2e1dc4a6694d701421c2477482ed0b0e1c6445f95e100be14342bb87651aa63544085875c8ecb00043ae8d2d036a338a3aec0190076585421d804b1b0d1c6638e87270b321c4e003816c8e2313b42488dfa8427006401d87110426380a388c019007601bc43092750ada33a43e08cde8e131ca4309861920b23c72377cc8b1b9a33e463d8dc48db738cca908d11037a332a362c28d050e357a359cdd105fa100a33bc00b04390b2613282c88047008c039814886f30de46ab42798b6a36b413c466f833e06745d746598b7229a2329d3c11b2118e614b8289051e423a276c49f09d9189e0db8e8088033a8c20090288c3f41e481181b51ee118762138a688c3741bc80b81b71d31) (ReplayFast.packedGroup 6 0x10c1998a1300020fec3b8865f0bb61e0422384130822092c3a089a3075608cc5a282ef05b615942b385cd0d5e00cc112848d12ce413c259c5ef0bda2892246c3310865111e06489a5082e0d4447483190f52111cab986570559111e1fa8a590e6a275a1a8c79b240e1d1c4dc85ef14490cce1fd80430ee2379c32f85db088e104c2088741091a2f7c61183510d820ccc3c588d7230e24945c2448d8086176c32f8de70ee2111c2088413014238f41ef8df71c12268c24f83ab05c235d403c8293091a17b42f7899f2c19123654085e914f9111e1fd83d91c7a37dc22381cd08c72f7c29d8bec888f028471e83df1bee38244d28575093e105c36984250bda17bc6128c3d133e30cc29f960d0e660a4c9ff4425884a10f6551853b15311096369849f0d6a0eb446f88d710e6456428e920702160a4c3a389132c19103eb6b80c913f60fd41fed04b0f290fd647487a9055a0d86b30807b0e66274a17eccdd13fd036651d89fd145e291c4ec83610aaa1d1ca46873b2c75032636986df1459010e2ed80430d2a1a6434d82fd0ee203644e780010eae1dc43b195ab0cbe1e042eb9161040607fc3958007239e284c1fa8cbd20ce03221fac41707ea27ec5058a050e6e120492b8a1087eb105c24089f1140e2844b008a0486c727bcb1e966319c1036600086990d2a1e0406c86cd082a18ac4d183aa85fb010c2ed836305f90f3654583c78816298a17ed5ab10a21a642eb89cf0abe0bf46648a7f18fe26c42e784e30a2a29f21b1c0010ee21a6434a878101b2175c36684150e5618ac1d5433d886a0fd2199cbcf2d6e2f0218cc8e90f521e24156c25f143d08d65488a97153219545354233855a26ca021c0012b56176c3c080430d5a1a842e684cd018256a45a280830ee226444d18411287208d4a1281330ce607fc0ec82330862332419e82be8087176c8b0804282d3273404ec42113e1010e0b4800714261dc4ad585db0406175c0ff872b0aca159c02189cf239e02743518303082e197c18c86e711990c663678417061223a43d4826504be4a6c957873513a5097e51d825f14b1099650a8a191656286a04ec0010f0256a404e8e770d5d010e20b80070ee256ac32f85db0f020fec1328e3f0d461b3c216830302d617c437580811dca03242078a010086308c52996d31479010e1e383cd14a2010c51741698bb645840b482f9ab560bf212fc6b711da23a443987a90de64a6c75f425d88462eaa0b4c5db0ec60be412f86a32b56197c0b486730c7a366c12e852f0606111c2eb425d8d9e56ac2ed86eb139e33241fe8a7f18fe2a2c7cf88df114621cc54685750d6e097420b879106661bcc131853b0c8a2a7a12ec7332c7a01143a38ab682d3176c17c825f0d4656ac2eb81690aca0c0a0b4c77101421d5c3b195ab0f02175c4e7872b0ace33248e7855b07fa0ab42e7836309c6165418c80ff02d219e4373864b086647dc0b782be82d3000402394cb18961bac0b480c3060200a404780d30f8e21f43d985af0b5a0a0c1478c7f0afe09747d343fd97be2a4c5488a8f0bd231fa12fc0010f0256a404e825f102a25e217cc7630bb6175c395823b0bb6175c3c082650d461594ad5830305f20bf617e81d88087115402143cd8e661b04b69931b0e8e2ffa1e3cbf90d8227bc98d874717dd0be62ed87710bae1cac71f878104ca1a8c1fc84170d9e0fec3b182f90ce618f41768a7b06ae0c24546435791da23a443187a927522b4c4e18aa3242a2972181c54108790be635183fb0cbe176c2eb872b1c7e0fe420b830306a20be4373843485f31b3c17c830886a3308c55896d315990c2664d920686072f7c5498a91152a2a5c54c87470e6e58f217ec16d2bd205ba17cc8ed11d2226c45187a905f247c455a8ac711ce2a7217ccaab25662aba156c9b7137a270c4e096b9136909f621a962884cb000406c95a884bf000413295a8803f126400f41e59f6e07920edc17503b5096629c82ac8463075c6cc402581f20092109d20b11b21be42608703244a170a107c3431419076e0ed8830817b05e45d140bb8d86182200fc4df020a56fc43685448033047c259899c802f07dc9b740018002181400c844b003e17f4000c0010bfe02ec2d982131e661a9439385d5002d007e280801e817717d4000403f824605aa011ca450bd228b200fc2130032184ca7d4017944e384a000c001002e007c5d085f9129a0a9417c401f802e0004a8986a70e52007c2fc971b07ee1aca00fd51303221a9c34b8119029e5c6c0a48023079a0f4c013854d2a9d005e00085f906ad000600b8ba10002007c109865f0e520e9c11c861314221894505401f803e1c7439187150d11007e0008729002e2e8410991cf1ac5005e00b951300021a9c394801f05fa00fc1fb84031ba100fe13e801f802e544c0c88001003e006422586a70d2e140412c88fd0176553a00fc7710d4e000439483f7002e544c00c803b0d4a1c9c34b86150c32175ca5c801f05ee470c2018d392a2237246ed8d971ace00fc3788670803f185430c80172972045c00f403f9a8a060c6e6401f8ee2544c00c844b0e3a1c9c30a8617004654b42ed965d007e167426d84b904be08c200bc0170d2e006422586a50a0a007a033cc4d1361007e39386a5041e0d5a00bc77100021a9c39483f7003e1a7439386a70e52184c30a861923ce)))) (q (q (ReplayFast.packedGroup 6 0x176a0eac3ad11ae4564b5793a116f10716b30873314fd06ce00381b305f238f46fb8463030f08cc12585ef0bda061c32a8c328367001c54681c503660fec4e78cc8838b2a8c5578abb087a17a430f8f750ada44b20d9cf9f11ae456453e92191501066e36993710646481a072c00101c9061e2f792c281d326dc4e189c5135a1ccc2849256814b0b5c5724043a0aa075c0ee8f8680430004021952d0bb61e049fa80210ec61d5caf28007142602940c3898d019203a41024187882e0802074c0c90cbe23a415687a92672282c339874104ca100c9d440a5939e0fec0cd40218002176c3c080432a5a4fd43b187572bca008450980a501d2019c0c380e2814b029403380e32a5a061e21880dda09e08c47f38da11f11029632f85db09c60fec22340218002176c3c080430ec61d5c1ce91dd2bca0c0ca9693f50cbe037426980e9044a268ca3b93f7014a0e9c18d80210ce61b9429691bb030d008604494cb25b6467c3a0824f0b72100c8a981e5170207546f18020814b00043ab87810ec657941ce84d32a5a4fd411293f728ee0c0c32f84130e82532c372852d2376153c4bc80a501a2167c0c3c5b9090103a6269836f044a273c4cd89a5074210d4074832b046e25e206ec001008603742ed87810ec61d5c1ce81710102021c04495e5060654b49fa865f13462d142e692610862083c33981b3074e061c15f904f03aa3f9c6d081c4857f322c2ad82ea830f10c4a9695ab05f223f417182dd19160ce40c382be8367000433984310bb61e043b18757073a05c404095e5060654b49fa865f07f60e840d98c6705d6078e8278fe71b42078c2d042eb88622a34175927f14f65b7453f42eb8b3e186c1758235084a326418c8e968367000420983fb0862197c2ed87812b56318c17c8e7905be34ac69c8339151a1b3c32580d108da0bac11a84ed186206cc3a483238e8e29c20d9c55b240e3d2447688e90366226c3d4927523e21e2c565420f886254b4a65874111fa104c20183a7063607548cf865881bb00042ed87810ec61d5c1ce95e52a5a4fd42be85cd139e266c4d2957307f60e8420b88fd067a037433986e7261d0376ab9865f2996513435880dd06ae083c2f7838d0495083e107832286af2f7c6118bed2752237c43995bb1841083e5ae88e90f521e2c10789771701083e6a68b8302a6083a191cf911c9a06dc7d140dd951a08d464d80dd06ae48242ba4319836e41b2181c0010ebe0e7a175cab917022b4c556957d14f10b6690895ba8533037cad580e6849717bc2f68b8c844b134ca01853310a215943518302841f30bc29d8c3c83bf078c7f340e781ce077c0f781e303ea3b020efc0e703be3fac0f58ede81cf039c1078db31fc5083e0eb81e11d8d039e0ef907281cb54ec175832281bb0d5c3cc40438bb6010c06e875701ca039c4d7800127ea1d5ca4b84ab01be284c3b188670abe273c32f878110ee083c6948a0513e649fcaed96d3091219cc505420f82ca083caed88cc841f5674235865f0a0a03243398649041e100c4fd8a0514160bd419f88971401083e064850b041e07f476986f90e920cfc4f593ff13d9039e2ed80dd01ca273c3b880e72bb634a4aed8007119a589c8e742058cbe481c91c8747148619cc10240e781ba03942ed8007142603243b8865f06aa281c5078a0307ea17a4b4e40e58002176c06e87570ec6010c25c83fb0ee2176c32f80071426066c209841104961d04102874701ca134c073897881cb00043b8824b08220fec32f85db0f02083c20b8ced168a15942b38033040603945b3420f8192481c47482ad063245c43d486ff22ee2ef20cdc9a5082e10b44e682d90dc2481c91e8ce081bb176c107916f0bb6083c021819b142603744e7940300ce038c2188967209e08c42f68c991431081650c8a33148e5b4c52040e39992097a06ec0010086066c50985db041e134c3b880a10f020fec07184130822092c165874112f20ccc11280a501ba0eac61c843306b237e448086e50532532c33f816d091e14246c7825f209e360411882e919323964450900081c700041fd8a130bb6134c3ab87710ec61e044d294031322105c12f8375139a10ac37488510a5a259c07184ab040a4b6a1bac37505b323a416c87a9143e0e961d68a1c86eb1b84b768a0685b323a43d493a914210a662968f410dca0a6212fc9b9136e270c4e087470e6658f20cdc20f0086066c06f42338bda10a45bc419b8bb61dc40cd84d3049625e4052843301a2325a0cdc00109a61dc43ab87630f022694a0189910ace10d40b7842b0dd2066c428852d01c612ac16c92da841f000402187570ee21d8c32f85db0f0208cc207949727ea219c235947901be284c1ba843109f6032432f93e10a163324201820f074a1d0411c8a0b0c4a287c517825f2d49083e064865f13f6281410783f50ce65a945058a2f2da62852285ce911eba440488286ef22050dd623591830e0e0dd44d385050a1326c421489dc8a0b03249f084cf07ea2952267d20724721d244f4440f8466010c3b8865f099e284c06484e3081e0e948e784fb0472334c1a882ad0c4a02ec5058741138d103e2828cc90966103a282c501136217b450345019d2a44547b2910d0dde444227dc0671425138e4e785da899f08cc02180de846700043ab87630bb608cc25cc867066726444d184108467) (ReplayFast.packedGroup 6 0x26403cc71f2b1a1ddc7e0807885af1cf422040998d6a0264866803d16ee2de41b48b3c81331e0c0e7823107f60264a018186849f0a8c5ef8bfb05ae4a6c09f88df16aa218c409893317da134c29686e9164a55ccb338aee83ab570415181cf089604e416b81d5010302045c0423380021c7cac6839f0eed07560ea85ed04662fbc32a8b7883ab093c0ea42d797be2fec602873325364c442b942c388524dc215fc66f055b157453b4299a432280a132c6c30d822722127c3fb139d092eb6a923884774cac9d44237aae60f3211aca5b081a2a2a0eecb2512122ee204ec09d0c6102a6054846483671b4cb6383ac833747bc2e2416f807a2e5a073c5e711090356b5e88d90b921d245b840c194fa4ca454340b18cde34d2050c0a11492178452740a18bce17b451f40798002377c0ec94771bee078c37880df054e01e204ec5e70bda2ff204cc3ad03aa235c8ac88d92d3a1d2453840218042283c0108a130132176ca9693f50042027450880e704c902764d289cf07f60772010c0211842008404c85db2a5a4fd40038b81183e020654480d511ae45648c393a1124a0732010c0210132176ca9693f5013a02040038bdf18462a3439f813917f630145c287332536054c46e88550ae6115460b89630e8218ec57783a1081a02c47234081aa5a053c0a6800b010e020401380c3151a037c0f1409d8bb60264a9693f5000e008404e80a1018210c493f8a8b180608ec5c140c1804202642ed952d27ea0274050800702de300c2f68b8302a610a40608fc682df176ca9693f5000e2a2a050c0070bb602840b788d722b208dc626824f26e210145b6416f875a100c3648586814302845408bef16f210a432a40a181425abc2f688e903aa1ea4206966126721ccc5f9874115c902863a381c511ae45649048417134902762ed952d27ea001c3c0814f029a0224040802f004e04bc2b3940301de121c0ec85d7079a12ec350939903362aec551843d23b62b3a04cc0a1141e000401080a11426176c3c086d30132157c151875327ea11ac04e89a502de1cfc51496a9297e0e44676863b099e06cc47487a92672282a0b7ca1106c2039e46b915913ba5b944f8409d8ea6105c8b089af22de1a64508863513de495c4f189e113be5ae44f340998042028450985db0f0208d404c80e7134a05bc04e873f057e0ab414c83fb16ce092a15fc0010e3e0b0ca4342998002268c39f87810bae52ac156962f0d5a1a841d584130ea20b848c2416fab56080a073c0e912ce05b407394030bae0204963409980021e040b780990e7e07741fd83550eb60b0a0eec417049505be00084170f023f04074896702de05b4218868303ba175c016808703861a641d5957314e908d601080a11426176c11a82990401027604e8403140a1b2450889f9157a0afcb5c8b672bb63eb44fa42999426105c04c829907f6273c201936d1416284415fc73124ae2772156c0010f02268ca5583548533105c509824b942203661d688d722b248249b88ce08133105c04c89cf07f6105436483631421026620b842f2bb602642018a050d92275450889f924ae2af4b5c89e081331b4c06c836106c6235c364915901320c2211ac0e90a12077447487a9046a092c132d66104c71ccc502424b948e27b411dc5ed248108d621880c1818210d20eec6d324125bb44f241c391d21ea41b08a108183377c0ec8991119e03020d9ca57102e294204ec4110a16140404e89cd2bb6281c2f48a0281bf377c0ec951701830ba441d8ddc815710145da40a18042030461085db03661d4c2af84830bae1a6425d8a650c6a002c0558b81085202844e7843105310286000855f0ea6175c532800b17021d249fa81510f020fec2088333082a0f644d2823b2956073421a872f115a028447588e904c620b43d483c30f120d7c5b540ab801624645698aad152e0f1c7cf8a6715921b0409f88df08aa02ac4318f35036e1392060c5db03661d4c2af81c30182308c5ef85db03660b949d488df10c61adc2af916f0bae2fb425d853b2cb21882060c0010bb606cc9fa875300421e0406f81cf01821cfcb54947925e9030600080df039e176c0d9855f0042120c3c0916f0bae1a643508635018230c41fd8411066610544d2823b2956105c397843503ba02841d7831d046a17bc5f5423589aa3c7c0da8f0081430004050855f0bae1a848b782a30aee54a446a8787010a4b1c26696691c120f7c1898d6d195a18e4025960c83bb1b4c4b2803d263617bc5c88b8717161c0c1788b3e81bf176c0d987530abe008406f81c394ca175a06fc5db22de002c2ed855f0f02175c34c86a10c6a03041fd84110666269411d84170e5e08d4545966314da29ccb5c8a6e8183000406f85cf0af2030437881c28367001c0d981dd184208942f68c00844b0be471e41dd800e2a220d9c021000e176c0d9822504960772127c1d5075a08cc2f6851a8497500c17c871f12ce37dc26b8d7703b2078c378951700f1077611281b30042001c2ed800109a61e04a018565290e07747e084111bbe07644d294771bee1bc417482a72a2d08960d98021000e176c1128a8c846f3324102423180020dbca558706844b134ca01856503ba0fec107ca8b03373e7c46b91590336105c4d2820594fe29dc7ce8a6883bb037c2e785792b561bc4299852f0386224c55041b38366)) (q (ReplayFast.packedGroup 6 0x2e0c3a496b281034e0460d9239151654fc25e4079807a02140448021033e179c04080c300f102062f3819f27020204474922927222fe2040c5e724aa306a03cc5c7272230da01ec085011200842ec803d018201e404080c9175e3eac5f84081807a01e42f18081176a2a245fb8be911ca54fc59040818bc6020406a80e701b1035606a953f01b32ea45ba8405034a3eb422740d58e8a34a402290cb0bb902060e28c8b14ee235c65c8a6880f301e45418bf118162dec005865506de222c04040798bc601e45448bf701b22fa4399863f0db254fc5c08b2107ce109c91e8327247623b4235868710320c5ca1440798ea603541fd807900161cfc1b7898880f30f3411a807914f903563a98c71075a035400580e301ce0e8c06f838c81cf4e04a9f8b7f17ea1d8458f40e3875a235c8ac923901bf105c04540d591ae456446e875314fe29f4399855727022a1c30687452472232c534841706be022c53140c18042176404480850182037c0648c0b075a235c8ac80d481bf038c05580de81c71ad4442922d034a2ea45d5938125ce4cb2060c0210bb202140608c0b01c6102c32e8b4f17e22dec99984170ca9038e1d688d722b223643a48b7a818300842ec8089010a00f406080df081a102c575957316a1037e46987ad24aa03665f49381183103063a9888501820fec0dc81bd2d820f22060c6b5245a1b4c3a987ad075a06cc8fa925511ae105c38192450b8612ec045800b0181022e39f836f0a5100f601e808b0bce03645e38c570846257439986870d1a37a206cc6d30d6a2ebc5f887331bd1022e0458c0b019203640d9873304b903262028bae8117022c0648bb4807b037c2f385ef007a102c32e8b4f17ca2fc4605933327021ccc20b8045181100f60718c41186a1ccc01e8b8e81c74e0460583ad11ae4564161824b1739037e07180df08162d3c0648b5081c71d4c39f836f01c6037e06f96d50366302a071c3fb1311037e3d680c92749036635a86d31bd22eba045c19f232902166118089004217646078c210d6a31c404288df11ae204c451924501162a340058bfb170a03645f684c52b4257fc5dc95732c222bbcb9a8353164a103437182d3036e34f206cc73f270254fc60e8b250da21d341349421256a191c60b865f08d60c54b54943f15c1022e61086b5010a23843f688d7248a237442a88df10e615dc26d819f0b8e2fb49c0878717f6155c399945d132e3074345808b05ca2d5409f8ccf039215c424d820b041a583421d86670de5022e35a808511ae237c5fd81cf11c21fb404596d7081a01e4577408b833e4914a2e868b270230744cb87870b8e21cc44d86b509b6022c60b86610c4a0c4437a86f308a6042c14694c3041604f40e4408b80021cfc0cf924528ba1a2c34887330992461c35a87530d8e022c5dc81dd2b960fa4374841706ba26a4967841f297d022e000887310261ad421595732e6a2bbc37a93730cbe23d2044c0210bb2022c6118c0d183e001c0448a8a8117001c04580d918162a0c06f8aa70bda1ccc0b740df8d6a2ff45f8969d0e664cea06cc0d91512179c37e40d98192071446b915907ba2a02064c19f01cd022e0038a8d18421ad46028c0f033e066c0424089833e130c6014085914a2fea03cc0010f064ccca3a84348047106cabe40218042176cae082a30045019e14c8a068047008403c85db0112284cae0844b00ce284450280df11be235c4319159010a03241fe8023140224cc501408589a6576c29686e5141a05a491c40678002176c50987812b82112c03380d901c6143426994030a5e14b4993958d290e1b94374848d010a022ca1d8fc10f0e5574174904f1fce36046c781e71bbe0a5441d93f881b303241a888ed11d2218c3d480d901be287c517893314b1037e10288a481b3285c51c89331445022603c8a11004201e450995c10bb60a8c04489a5139e110420b842d07f64de440d81d523fe133a044c0010bb61e0404493272b1a521c04589cf134a3f041fd841704be037c507408981120f642ed87810a12412c07481cd01b248241fd8231038503a6102850901d2412c9e342058d6a1b0450e40e98a12285c4f186c10e920812044c00107b2176c3c080890e7e334cab982330e5a09943a18509040a073407492090bda23a45198fb114310816131938683c726fc2f38a4a83ab4ea41d24041834a0102040c387163501e603c80210bb60204ae082a3000e2a3464582051515020601095c10bb60a8c00380790102061e11b8234810301e401095c10bb60a8c0038a8d041e0204569409d839e027460785e1180902260a6814f005e022203cc079039e00842ed95c1030e308c0ea82a3180617b411241878002008403c85db0f0257042258c1f17f22f7461186d30546300c3a385ed0aaa1e5447688eb10c621544998ccf17d62d4c269852f0a5a56ac34a86e92ae62bb496e8daf07a9030e4778b82813331bc2f08c6880f3026401085db2b820a8c03c8c21176a02ac6008423033a17b441e40798002176cae082a30f0207540e7844b03c6110439e80792806175c26c876b010a030c0c38e3c83c71ad45ef8bfb2dae2ee49d4895511be2c94431893317da134cae141d5839e54b42ed93f508620be40f140898112118204cc0210bb6073c0ea80990102308204cc5db2b820a8c225824f05ae00043c181cf0896) (q (ReplayFast.packedGroup 6 0x45c6a18cb7192a011c0488035027a372c24f8393087a1e9c66a879f0382048c3d782f8827b062c63e82f1027a335221ec06d022e32540888cb70122046c6a18dc707263354178c2f11ba90e4e63e860f0c1a4dbca5b81cf0aee463439f839301ce370c2399471268d10ee256811f00fd0a2e24d828a848b18443058383048910ae154808c856f18343058297094619b2145c60f0c1615b422d417b853601ca035c5911b86013402d8063092e5822034c109020e371c6ca829b07b5018e307860d0aee16446e1849708e50186143828b1b2a0f3c6ec405b80b6350c0ba8cf702f633540c08da90306372c0b88c7d0279016e031806b0c1e347402d8da9030a05f40bb8dcb19aa33dc9b794b71baa073c0fb85770b2232dc6e1851906a1016e68e806100b631f4308860f056e33540bf8173024e372c67b8069114e1e7c04a8093196e06cc64a40698eea376403580690c1a182c33642b780d631f4307860d056e21642158cf7296e46342bb873f072611cc0738dc2885705e4213c6031b950ade03487fd29b21844305837b073609146b240bf869a0adc36582fb05ee02fc128805082d3284c0448169140a280c71786b714225ae416c929b2432197c46f8a0710c6138422587810ea6157c2d9842682d328145018e2f11da23a443188a324521ea494d843b0856157c3a987810d6e1af42708a51089616cca4b816908d6197c33988c314ad10eeb218a4c885723a43d488ed140a280c717929b148e17a49c78a570ea21da406c86a10ba510a62f785eb1491109e0b48a0a85b31adc16c929a884b03640d84423890a0f54a1f816283931d6c0e44369893e15fc1b4441b825631da135c26b100a210a20cc5b329290836264820c881f07dc16e440b85be03221ffc6e5295d0ff62d982dc8113022450840c38d461a6c08980c284e706341ed40d98bf217f42fa82dc80ab015406c404f809e09ca1c3c04f070d0b7602782dc83bf013c0ef4277809e09da0e2c04f0389008602780208033013c00c408b809e022a1fac04f11e509960278264849b013c12641ab809e06aa1f4c04f08f50f9e0278b3a87cb013c65343df809e2b821a6c04f06990f760278b1087b7013c4b043d5809e1f5a1e7c04f12610f2602789a4878f013c4e743a5809e17da174c04f2aed07fe027864e83b3013c4ac408d809e493203bc04f130d01d6027898280e7013c4be4071809e230202ac04f099500ce027803280a30234027c04f00aa0e94297805103b223fc039807100ea01dc4c58007122a243c48e891f243223a43d496610e662442028c05500a2166c0ec81ff05d2243c1d28055009e17d41d142e9874a3eda0ffc2e90c0607fa1d2c605074907660e7807300e2013c028821d03b10f0e301859a874b013c02881ff03b224320ffc051009e07fa1d1c4ff227d0ae6acc874084e71cfc2fb8078810b1b2c15c808482c7591491b8485083209cc6bd8163256d0e7e2429378873b1cec9b0431b868628441a1831b06862742116c4df04590e462c780cc871b284c504870d13e10e1e075842d07b652c4413847f1add0dd67df81d120d101f6360807c827b04b409e816a86d353f40ad4363893e515a1b0c49f030a1ec21abcc871376293c2f28a3086ab0e6ca5a4351a8e64faa19ec57f02b50ce61db817527dd09ee255827b0ca20f92199c12d28c104f62c9858d02790c9e25a8c8e864b05ec0da8810864700ac2228e1a863b08040ff919b06520cc4064431b87fe27c218cc2ab12dd0c5e0c28caa8627002c4e843118842327a184c5b32d510c0e6a7842908362ee217cc047020200d492442d785360b5a178c5150a450bae32988c685d3014496042e5ab82147c7af416996ca1cf431d94c52c1605a475b42e3a5fa230a16ec0210c0d0b5e2da8bca81330b5c04c8ad4857b002c4e641e1880a069480641df857a40220e9c1d31d9a3c340eb8edc83a7077c0e981e1205d077e84281ed1fd1027604e8630807b00f45414081942628240408a048113284c0448a088133077c04c42d783be2ae42f685df1585077e2f385ed18b5037682781df01b909de26896c9006507962b1827703c90b262e48bae85875b9453441c58ea6261c0e242998da645e202ec55500b900862fc802084d349f41988230800300041e74265800211f212fc0010b1509760008b44849f0004622424b800252aa11bc001059108d60008df884670004682423180022222112c0010c81083e0008684841b0004215420b80021c12066c00101990816000968c83cf000491a41dd800226aa0eac00128e90726000839e838b00042be41c3800214820d9c0012afd066e000839c82df0004192416980020e4209ec001281503a600091d881cf0004a5f40e3800251da06fc00128f90366000939281ab0004a4040c9800213e2061c001234d030600091dc810b0004357407980021cb201eca7b245e29f2010c021007a01e42ec8a0880f300f45088021007a01e450280850113283cb7d8a02810b59043998a0726fe02142f38a0f141a26c4022953f19022772042d32d0e921d144f44081ac82281a03cca13007b00f401085d9181a022401e8085004201e404088ed11d248a40608bf92c862faa060d381114620645c18c1b183e2a2c005953f097a2c8c95a82691162508432f967315d9020603c8089007a0214010808117d6) (ReplayFast.packedGroup 6 0x372c030806519aa064c0358107021201a46ca8dc71afa347400c83391b5101ae01d8847009a372c0048cf70092016c037806b1b2a0a4c14a8da90eea3762035c00919ee012402d8847007601bc141804d1b96019466a81930ff20f6c6e3806b196e324c25b8dd90ede0a446be8d65063e16d2035c04d1b96019466a8193001e350c42787bd1096215c01d806b1b8601b408b8c950f4a3472035c60f0c1a01ca032c00f1a8601346e587f90fe2019403540738a2611c2032c00f1a86211c3ec88531006002467b8065020e04040848d95192a371c03f8019028236a41bd8dcf048a13dc0628d6480d7002467b93e91a3901860048cf703a23472026c84b001e350c68e87db001233dc57b8dd4801f00ec00780611b9615b466a9501009a3472030c853100a01ac42787bd108e212c01d800919ee012402d86110c1e18046e3807301ee046c087811500de365465b8c9500c20a4c146931d012235f46d48d6505961e7c1aa812519a901ce3008dc7032e214c402806b1096215c01d800919ee01b46e181431ba901b64238853001233dc024805b0c1a182c25488db050601bc07f810b196e365472b80b51bb101ae0048cf70c1a126c24c849d0922372c6e38dd91b86065c08e832707ea30ec6be8da91c9e3592007c8470fb2212c01d800919ee0124308860f00d63354092800f1b221e7c1bd800b1a3a33540048c7d0376025464a8d69196d01ae42587db0076002467b804900b631f4308860f031e5184091879f1a3a02540498cb7192a043c07181cf03f6055c0aa8dd51b7616241da83bf0afe370c6d48d7d1b960a7446d404d86f6212c3ed88531006002467b804900b631f4308860f0c1604ac3cf8095012632dc64a91c301c60b2c0e781fb048e05546dd8d65076a0e6c6d4400980d600241998cd4801301ac68e80091b7e00ec308860f024e01340fb8cb7008e02543cf884b0516109a026c06b001236fc02d860d278615dc026885910f610e46e185911b96126c2b685a8809b01ac68e8127001236fc01d86110c1e182c3fc828b1b9616446e1804d09221e8422c80950126136c65b88f9192901ae03980638bea373a004c009007f17f46e740099a3a00249b78cd5007e365402d8d43036a018c3fa80ac80c700240318dc70c1e21740398bd10aee16446ea89031b8500266ea8d1d00c6371c0048dcb093e073c0358dc300da07dc65b85150c9a1db2036c06300120b72035c0631b8e00246e5849f039e00fc6ca810b0c1e14442bd8351081e32da004cd1d011a00dc0358d43095e06340e7803f1b2a018c6e3810b00b606d40368009012a024c65b8c951ad60a0c92484930cea370a036c12700d6350c0da8037095e06340e780631b8e016c308860f00da32dc97d87ef0f3e01340258dc31afa2e9433a80e11af501b60318dc7064a3752035c1cf00c6371c01f8d950c22183c30681f903ee34746dd8dd5196e115c1858047012a370c56c941d0f8a048c09687a1006e3352031c0cf1b96018c3008d4280c7018c9b78d1d1baa33540eb807f1361018e04681cf023e370c026803f1b2a041c0678dcb031a016c01b807f04221fbc42b87b91baa018c0b5806b005e347427980931929018e0c6860f0c1a15dc031847308ee3764036851901aa32dc6be829f1551047e0678dcb0b2224d2067c0cf02790356308860d04da0c141838dbb03fa32da067c4ad007e365402d86110c1e06242d5811d0506347406793c326924dbc2bb8027024604cc66a803701aa36a41ee89751bb235f4251804b023e32dc07e8095235d047e308880102be370a06accd5004e0a0c306860b01aa376415283271aca35f41c1942b06020c1c0768cb681ab33540138577095a31f4307860d09460adc45388a910ae1ff423982451b86373c6b281dd09de11a2067cd1d0506062401f8d950c2218340fc81f71b7632dc07e830b03521f1c404885b04da35f414e907d1b520adc6ec403f8c22183401f84ad023e05b46d480cf1a8606242d581ff00a60a0c1508dd91afa35943008dcb056e229c45487b90ffa09bc12283b319aa18cc6dd40cf807e05b46d480cf296e335403f80d51b9609cc14182a11a3a35949e994150489033e01f80cf031a09cc0ff8283054237640e08d6482db0a9c21d413d8b4a01ca06ac5a5019f0824039408daa5a335203fc1b51a3901ce0108dce807f01cc01f82dc80d71844307816b02da048c0e7879f019d00fe0398d4300fe36a46e38c7d031a12bc01f8dd90552395c0468cb7022e325403580d502d501ae30785770b2237546e18d7f28e2240a01fc18d0212016c308860f052e128409e8d65054201446498117196e3254023803528ae0244035803f0f3d04f614b803900d652dc68e8cd5048a505447d407380fe36a4306860b027a372c25783cf00e605ec6ec845d054235f46b281c117a252dc0fc81f719aa36ec65b8383061e50aa0e0c0390c1a182c031806b016a217a09ec11b031201fc6d48dc700b61844306849f027a014c0288d7d05060aa4150804b1bb2359415b8039114e21c4411806f0f72210c07f826d192a32dc180809b03ee03b209ec60f096212946ec8dc3056e229c42b8ac11ba901fe6e38c7d0c1e18340c582a7027a01fc69b84af1b8607046a182251a3a36ec107845703ee32da0e0c20905b904f66e3805b0c22183c07b811b0222))))) (q (q (q (ReplayFast.packedGroup 6 0x3244741857f020a127c233828f05263d1c03084fc80d30d240318013009a180c20083d11e2604ac0e781550fca2184648857f0c0a11bc741404d8692018c00981bb0c061004725804d00d2073c0058c9106f615fc175856d1d3a1294ae0843f23521b1c39f860507ce0ee4aab8255074a0eaa034c01303760d240318e4b009a043c301840102fe52ec3028c911d0607a41b4856d1d3a01a4ae0404d802606ec74f83490c0610040a88b5b0fc21f9442e8861009a166c003404d880206ec74f858102a212540bf8349297618142d48c910b363a0c2b681e90a22240c74e8a9b086e241423040138692043c72f8f25002608740fb8f8f009a01fa009c3491e4a397c03981952912071c090806f00e2004a039c349032e10040c480731f1d01c60438293051e3fec0308ff080df0414037401382e20d240c48f8f1e4a397c0098125032e100401a8467093e01be302902480c30b84a28404d8272029c1a4810f039e002c648857f043204e4053837b0026550c3ee87d125f23a743f18839024a01240bf81bb006e0184026948880c346fc7fd842b20620a5ca19962c809b0f7481884a316dd004e09c80a7069206ec0378013021e01347308061080201c47c78125076a0efca448ff7032a25d42478c77192101c609c80a700260d24031c10f03ee385a026c34903f60232009c06f0272029c1a481bb1c4a004c02680631f1e01c4ad98083080218040564083837604e40538349009a004c0318f8f010606ec09c80a70692013400980631f1e06540e3812111563fc471280f900de231c3f093b50ee240c2031c1f900c5020e0dd807280e306ec09c80a700de1f1c3ef88c700e201cc20040718272029c030c6030691013609c80a70692004c71281bb29120134a828f8f00c21f1c038807f8c061002030c139014e004c1a4807f1922002c0dd9489009a54147c783b71fee389404880f900de034cad98301068a09e4030829b1ff501fe0dd80a7027252241a48013009a54147c78e2500de08740cb840100e21f1c30280ae80e306ec1db8ff701f2011c03780a7027200dc3ef880f118e2254038404d814e04e4a44817d0692071c09080131c4a024407c804700de06ec01b811b023a13f4741821b00fe020c7fb8261060e4f0c4a285770f8e01343d98401092616447b340838272029c0dd81c7024201fc741817d1c4a03e4023806f006e02bc3e392850f6634040418c5f092640c47c784011ece16448dd40af814e3894ad980ad868a40ba041c17d01f2011c03781bb014e04e401b87df0f663404463849300e3020c81840538ca240c2009c139014e389402980a70272398403781c702420d240dd8195015e0874005837b072e3fc40098ffb00e20a9c2dd848f0802001c0bf85770b5a0d6443c83010695004e07c833f06160a341668013068e181405640af814e0d2407c811b023a117c27e837b072e0c2c7f8828d059a004c1a380ad8ee23bf2029c0a7027239840dd806f1c4a34c41a49489076a3e3c0c480530236047410d84fd02ce0fc4099813504ba3bf2029c139014e0d240dd9489076a3e3c0c483b31fee05f4037821d00160dec0568ffb00a60a6c2478279060258444a280590f8e15dc2d8887d0b5a1002056c293061625149c487c680df029c09c80ad1c4a03e403740ad839e04e405381bb011b0d240878849043a46e40c494891f1e0edc1da8ff707523982037c1cf037604e405383491c4a01bc2008c9103e23e3c2d993c280df04e405381bb1c4a02440238349011a073c056804d00de3e3a026c139014e0d2442494bb02fe06ec01b818900c6059c2d5947f291200bc74184fd052658b4026856920621eec2b68e9d08c2506c26d937b1fe102b67128e6103ea40ba046c577039e054c9e18f8e80df029c09c81bb00de3892041cf670aee46ea03fc34905260a34a4492791fe1018609c80a7069206ec300840100de06ec0308ff7012203e40538173027201fc3f087db0f92034cad983010a1a16d47f8828d276a201c818849515663d9a03fc1bb118e01ce2bf902e80c3024407c8139014e071c0908349037604940b9803700920a1c18380732912065403f89450f8e1f2c3e287ff0f6620343dd88ab1fe24dec16682211242018493583470f42114439c853d097e035a03fc1bb00dd01ce10b806f83e240ba02fc65100be435c159406d88be0872035ce4b1d0e397c74d8abf1d1d01a66a583b080cb03fc71340638466020c8dc4061844200e4143804b01fa0184332881f28921ffc40489210cc609b2030c29101fa0c1c332834680b70dcc1d3404d82fe00dc24f9356807f136c2e0400fa85e13ca004c063009a31f4306803f1b96002401b897f19aa1d44066400980c2350c6e3800919ee347409581d1001e32dc04a8064801f347402d808f01263254086800f00d636fa02dc0611a86002467b81d10256003c6df804900b6184430787a10fe201a464a810d013601aeaec8dce80d306dc8ef4061884e00fe030803f1a85019607f800f1b7e002467b804900b6184430787a100ca1f74286851302ae370c2bb914280cb184430780ae80c308242d282dc801f183c305800f00c6372c24d828b08b2335426d8dcf00c2371c26f8c9516120082030c063009b373c00cc5fb0041003e00784991b8e126c6e585f31b9d003e0078d4310961f6c0048cf7009a) (ReplayFast.packedGroup 6 0xe847f8837b1cbe3fa4698936f1f1e05d40248ff7076e01ac81480cd009a02348128525205e39bc8108589019e056a046c08d091e124c24c9021203a10fcaca408d851e040441b404d84423e3c1db828f1fd204040ba80490bfe409402684930932408480e858f228501ae7c78ff7076e0a3c72f8fe9020205d4024803900d6409493e83011b5618ba035c221051e127c026c26b111e0c048f18ffa8073397c7f481011f1e05d402480350a1a24dc8108525204a40bc73780b9067900be009814d0026048c0028e5f1fd204049b7802f2796004a017ce6f205e3e3c7f48175205215fc62e8628800b004c0358e31194a00141cc92ef026204bc125400580d655846528e31009a004c0178699016a4dbc046812b02ee031475d82d51fb20a4c0028e6d0072082c06685d5011e15dc2c78dd31cde034c2888157092650243f0408f8152374a01ccca505263aec7ec936f011a01241bb808f012200e41b08805016e10d2047c6990d2a0e8411a8414800b01ac0268ebb05aa0a4c7ec801326de02340bb812b022649f40778301065600ac05683b7011e0ddc00280d31d9e140c2bb863f02b2202c1384005817a2d6c00295f8811f01ac009936f011a013493e832b015a0edc08980ef011e009c75d8fd905aa05dc09580491c62064c0a58e6f0742055406a8090818b01acab08013194a00bc05a936f0d321a5406b80c50c0e0e4429640d780d6558401780b5255a02746e940d3a0ee06dc74f40b5800e1a6405a806b002638c400583950e7e1a5465280d30c0e097c29640d3809a07f405a80c58a4a496205ac06b002638c400583a1012201340fe808d02ee04ac024837b039e0312017c06b2ac238c40268013005e02d40e7800b03fa0dec1d0808d012201240958177018b031408980070aee055c3f18805016e03c404780d3015a3c5416a8fd901ab0a3c01c87dd0fc21f6c3dd87ef248e123c2a884db26f6085473940d382ee0edc0aa80cfa82e1f8a062c06b009a07f404681770256004c718800b074202441bd81cf194a181c00380cd0aee1d540ab87e3100a02dc2e580ad076e505a05bc301065630fc05640b5809a01ac652802f04d2004c05b8606805f01340358ca52ac200bc00980b7018900be0358e31009a004c00581fd074202340488177051e01ac0098e3100160e840488039009a07f4046812b00920e5439f81cf2b123294003857702ae1f843ed80cf1cda181c0c9825f029200bcad28fdb248e515c05a40cf83860fbc9fb40c58c0e028e29382310186070a035c04d0026043c0c78228809b004ca96806b009a004c0578e29011a04ac3a580c506ee05e406795610146257c73987db0fde0e2475382151fb2042418f83e91cd9033e14e95a2818b013403580af194a004c05bc7590199028e009804d00d602bcab080c5011a04ac714874b12be1f6c0bb804906c639b408980a305360c7c1ac40a3809a01ac0578013194a0234024956102ee04ac714874b12be1f843ee87bb018a024c0db87db06c639b405b8091006a0ed416a8fd926f602f426d80a320ed02de08983a1125e52d47ec82cb05b60bbcaa880b7038641d426d893e818b0a3c1498091125e0b5205cc49f0fc21f6c9238363016b042473940af8026043c0c78603043a002c39f8395000e02bc38d87250b3902be0c7810f043a180c04180790eaa02bc0758087050102be0c7808300f21d542cd9461005e00b4a35848880d7004c718810f031e005c33b837b015e0134035831f05ad02be0098e31031e043c026887f12ea018c8dc860307e6123c03781cf00b201cc095857716dd013600980af016a043c0679365002e01bc095804d2372181430181cf00b201cc2bb877120362dba026c013015e02d400b80cf26ca043c026860301720312035c3c500de01ac0df8eb3220d03160c7859b00b20872026c1cf033e0674026936f16e2110c67340b9819e0f140578013016a063c087837b01a630ec72d829700c601bc0958d1b0172031486040d3819e004c05a80af00b65182067c013016a063c08780af06f6180c1d0839900c6087430281cf000e15dc06790b721823ebc863908d1d0243142218049025605dc0ae828f01a5033e02580c5019e42747478fb921fa43ec142812b0d260574069c7db06c5033e0258289019e3ea47258fd31f9e00e424f810512e5033e1448d1b1d363f1488e911b006a041409581770cf503162218fc5076e43da05ac0b500260314a96808c818b054410040b5802602bc71883992ac20e84048828f06f64dbc714808d1a3602d2057c013231a02bc06281912ac216e48c68e29001629a2062c0130296004c0978131015e32948c6824b1c52002c32c9560815f02bc00940b580263a6c0db833b20e102be0c7810f0ced02b63139048812340f40db8e7a811b392c0db8fa0810f00b4a3040838e3e066a03fc7810ba21c7c06f40739d4606fc889406f80de392a038c4b7191d01be0df8fbc809b043c95692c70619004e0098349021e018c0268071025601bc0e781fb1cc20ed41df9489032a001c2bb807312ea123c2d88b6f080101ce74081bb1e9501be6488349021e004c031807100de181474140719e2606ec725406f869208740cb840100d3127c030c1e9083501361a480630026043c0268e3b1e2600d40df812b0242180c20083d100d246e442494890c0a)) (q (ReplayFast.packedGroup 6 0xaec17d80732c6e16cc03b85a500a703642ff8d9d00a62f5c5ea8bd92c822f7203bc0730b660272039c07305ea0aeca31957307ee0dac152960a80e70bd4a4982bb045e0fda038c1cd013101ae0b48a0080bf01cc814405b860629a202bcc4d05f901560248d8280a7305c6078bfb24422f7a027c41d06ca1d24785404d943e05a452c404b8efe424201cc75305c900c60018e24805f0afc0d3402d8e2e020a014c4052cf9007600583cc803305fc0a240178d56030a00ac5f30031004e0bf81bd2bd900161a280038026000c0718e150006004c07180051bca34c40f787810f060ab2009c0032386004c1738ccd000a0b2c0e7800b266600540318017003a05846ab8d731b460e641468db7030234a41808056803b001c00191c30026002c00a80632a5a0b7c666809b2b5616cc3a9801d0e5601dc1d5854f07a600a419780c90c0d00a6086919b02c609fa00ec0030026002c00a81652b56026c00b952d0b66470c0318eff05ce522ca18873f039e0b7c66682cb0d9601e42cc804f071e0dc4132816f1a1a0fac13a801d23360c0401780570766412200ec031065e48141ff919a802f005403180052a5a328200ac003002600141008015000e333485191c30136043417390e31f8a3794005873f06f6073c1658219002e00a42bb8de5010601dc7b4821f118e503445b4015803a03ac0028201000656aca1891c30026002c99982e705be33341fd809b021a08640038017002a1d4c01689750b6216742a9821912ea2f2441f831500be129401c928f0096182c6eb92b30e620eec1e093588097305c16488d317cd00e65be802f257d00b639f854f066a01dc34f8078802b000c086809b00160014100801323860b9c1bd8007002e1cfc66683ab010e01dc00a80298ea601e200acd31002a368a00bc7210e560e942d1859d0c02005a00ec0050006470c0059333233634a400282010006470c00982df2b561b2c6f2816f0039005e21f8322802b342455f8db68027000c8e180052792004c0718781057e34c2009c003238600149e48015002600a400b8d291bc900a600180150026466c031852b003b0f0c0034017ab56466c26491c300161cfc9e486cb0136043404282370a8e086458792cf000e34dc13b822700b5004e00e80032b56470c03180130d52005a009c063238656ac365800b00261cfc02a802901821d4c003402980160dcc09b8563000d007600191c32b561a7c35080150366005e10c800b0d9602fc8e4851f000d005600295ad1ce1004e997831f0a9d001600191c3002a002cab9842f000a000cad5810d002600540fd91c3001607f4a1881cf0d9603ac1958321065213ac18e854f0356005c17b8e711e0e0e6c12881472b3e123c00e802d009200a4824402d809600a482e83b7005d00a60dc90db221643cc01d892c803b3ef40dc8fa0802f000c009801503f656ac0fe800501d60c74275832106560c0400581cf23860b2c6668449002e012c00e8fa11f9e3f247da81b509323c4c49683991f710076005837b003a414c83a907b207a1264085895702ee05cc82e83991e750076005837b1f0a05d400e909721d6356c874401d836a012c224800b06f6073c14391a124d642a48528f4709320e64496909c802f42348598faf2092430c862828d020e01240ba801d0fc2001c2bb88e2800b000c00a81fb2386002c0fe957306f6073c1bc81611aae342417383991b4636dc00283b7085e0cac6c64015a362038a009c0031a62038c0fd8fe903fa3e3c0ba80492386002cab981cf2b5610bc4c6917b065613ac18e8ffb1f0a3fdc2a7901d035640941438123003a001c3f082fe800b05d408382930059000e0148003000e00140098d311a2e3e3c02480171fd2002c7188399200606041d08ff1051e397c080837b039e00d410a87ef0fe21fcc3ed87fd106a1ecc1e583b71fee0cac00a80cd20520b742cd84a300a606ba00ac5770eaa53ac8ce801504820b52014c005002e3fa40098003001638c41cc900303020e847f8828f1cbe04041bd81cf203200a4016c3cb106a52f2014c3b52a5a3e3a00bc0030026001400580291ff6005c0fd90191a5255cc1a940179a62005c0fd9019031e1cfc041802d00fe40bc075802f805e2dea014c013000a34c400b800303f640640c7800b0e7e020c016807f205e2dec01480eb005f2dd42f18b84805b3e3c69883b5200621fc12540298026001400181fb20320cfc00b8e5f160e0c147fb85b51fe20b3456e80af05e9000e009833b000a004c9b78f8f1cbe3fa4718802f06f60e841cc8ff120060134001802905aa0b340ed9019065603ca014c31f23c5000e0268005002638c4017839920060e847f8828f06f63fa4698936f1f1e397c0019025005a00e481480cd00d63fec088831f01da00a4419406b851e04040ba8049006a0b34ab381db0926128480c902120620cac2c7827a805b0014001804d002638c4017839920060e847f88fe926de3e3c0ba8049076a4064195806b005200b49d380ec80d700148128fe91cbe00d4419930505aa40c477e82cd09425bca001c04d000a004c718802f0732400c1d08ff1051e4dbc7c78113205e4ab400183b520320cac07680290502591404e40039f1e40bc29290210b12044c2868e5f1fd204040ba8039000640a424b819300e240c2026c005002638c401783992006) (q (ReplayFast.packedGroup 6 0xec00f805d00ee0a4414a90ad1b3643ba05ac5fd03f207ec05981950436180c02f806980d23c32032c7c7063203fc28a806522a20c04a2190ef060e0a54864829d04fe16d469b863f08925382059cebd0a2a3f52037c1cf025605e40308b6f1e1a38548778577012a143c00392f30392284cb50837b03323dea012c0ff039e4fac3b687c70f8a1f3426d87ff10fa1fa442685430ee202d46848fd701661bc47da9443054e03941ad8e4b00de009205ac1cf025605e40308b6f0b5e45442bb85830dda001c509915d035902ce3b88fd70de23ed478a82a7195a3ebc1eb835b01663ea202fc0af039e453478482530a2a03fc3e387cd0ffe21342a1805f0ee2453c37890ed1e2a0a9c65690c707ae0d6c85580b386f61b72057c70b0632096202fce0d01fe1db42a184db0ee2453c37890ed28860a9c072835b00be3a8c012c2cb004900467669029204a40bc07f8515093e05e42bf8b6f08de00443e1887880e701cc1bf40ad81b240ba054c419246e12140f240a3942a05a4516409d8b6211e45b496928137062c1024099814609a2041c20101050006a028000812f0b246074091855e204c5cf82d2811f05a45ea408d813a002c1a740878b66558a042c0d92559020e06e801a80ff07a40f68ebc80fb000c76e4079a0065a2487f405d893e2a9202dd0191d3606fc8834045964a2c1c3a480c6807b12142d996450a5e166ca3782dc803b05cc02480371af1006e03c8a7b14fe006c5428a8b15120074b5c8a7c803b007452f8a890dae01e453d8a7f00362a1422a8a8b0e66242c4838a8d253624a4b69940711be237446b865f0cd219ac711886310e621548ac93a309ce2a042aa87470ade15cc4a092090b4e088c094837d08420db200ec07914f629fc00d8a8515161de400e8a63151200f453e929b2da6237432f8e23274629a402e8a80807b01e453d8a7f00362a1454596b91511007653f8a8b0e662a3400e836f05822a24534807f24ad007653b8a8d151601e453d8a7f15124a6c46b91590585006e53f8a8b0e66006c5418781003a00f453b804500b629f42698a8d208e296c2c28a6880b72a24545807914f629fc02d936d0cbe0b6202dca890daa01e453d8a77151629fc3998a5b12560ac447b88df11ae24ec8c3805b2c45011600e803d14ee297c022801b150629fc54587330ef201e412b874126da2a1cae0865f054629a454083650aaa02ca022ca8914be00f453b8a7f15161ccc03c8a7b14b624ac47b88df1026597c4d8403d94d229fc545873300362a0c5468a8924ae105c1e4401d94c62a344d8801d14d20d7c534807914f62a2cae788dd1052237c4518a7f027e006c54187330ef224e41c58239151218dc92b83b3150e55a41ce846b05462a0200dc07914f6130454586c10ef229fc546801b14be1b8403e8a7701a20ad401e8a5b12564ba48c7888c807b01e453f8a8b00fa29dc00d8a5f14f61b04068939b14c62a343708097150216fc39982b91512011401e8419150d01f600d8a5f00f229ec54586c114fe1ccc4d88187246623749d68829089601f4ab98a630c8609f203ec07914f62a2c53f923311be204c4d88a5b2cbe2a2200dca8d00f216fc18089b10bb6020c3c18a69030e1d2453f855700f229ec54586c10e661de4485890709ba01f4919856b1502068c0d088df11ba235c9d68a7d0006228c1b3844d0f46006c3e3882501b6096c6618f050a6a232c2428a6306ba2a1c39f80e72ad20ef475e4083999229fc5458a8d00f229ec360856b14fa48cc46e88df0e661374540807d0982155c3bc8a7701060e7c54340838c1a1b643a283e1110501fe20b83f880f32a3453f8a8b0e66529454196e1150201e4363807f010629f49c0820d150e297c544861d008901fe54587332dc22a0403f8a7d01075bec544407f95161ccc9c08a871512016c0224079951652945418a7f0e665b845408a850d764ce498388df14fa4e0445184c90a8e2a1c91d807901a21ba428382e280f329fc54594a515062a1435d8733260e29f4b708a8127022a1c91d84170db2151c264933911be228c03c807f26660fec5448e231db20b8c3748de280ff01e41b78a7f151652945418a850d761ccc9838a7d2dc22a049c08a872476105c99f807f14b62a2c20689b080ff01e45458a850d7652945418a7f0ad629f42a38a8b0e662a24b208a810ea64dfc0ec8a87082e011203cca8b150a182c53f8a6300f2296c204916909e208fc46e88d7105213d4534407994fe5294541807914c60aec4d893c5003a04fc06c8f6280f31e0c5458a850d760fec959856b11be235c53e88a322b210540f381d50d9e1b9452f8a89150e388c91c88d1060a3b6203bc0771d4501b62fe806c80ef15fc752406d832e3a8c3028ea10312392c0348ea4808f3b340f88f8e800b053c00594bb10920ba4a3f80050bfa048420380530685001600594bb10920ba400280338bfa3242002c5fd0c06002c10e811d021e03dca5d884905d201b4a3f8411082a00cc04e94890ea647ec00291a9113a10fc3638ee52b0e1222019c2bb0ba609242e8856707921a8426c8df5086a0cdc1158032800b379c0188e8309fa001474e8401008e0a4c24d8185045a49d42b68e3a80db002c0364073a14242741c290f280a70f1c03980770b66001c1a780730b4a0aec17d94930b6658dc0294077a926) (ReplayFast.packedGroup 6 0x17c4e3830100a610ca006c00d003b00bc00d400d802a005c071833b0066005400b80e3007a043c10e806d1092545c23a833b0086006c02280d91e1e0034104860500f243bc7ea82931ef6040c0498035003a0b2c012849f2be10076209841507da0dec1d58141003a1f54251849b093e1efc8a5912d007e579a022d61f0029008601080568087005430180d9229900f60568017002a180c06c86050086038c0878063067611d47aa801f0b3611ac2bb80d90036000c7929003204a3e3c8148e5f06ae284c01b804903e6041401e81e3062e4f8200fc01b0006007a021c01b005600be06c80468057005400b818900561cfc102402b8036001402140279a96564a00fc0a1255a007a010c0270582011200bd1b1002e1e0c3c0801b0162005400d802103de07b40f48cfd00c632ea010c015003634940f981f519de018c65740178f061e0400d8a09142600bc2f38d34802b006c00a87830862107a00ac017002a006c01081d2802f005400d85f503a5005600d801526de01ac00d801526de0084737401581c6006c0278015084a005c0108349142600bc0348a08802f16cc027401580ee005402e804f0b66013c03b80e3002a0d240d885390aee006c040802b002e105c04c80230d621d4c50985990da61c5c04d83090cbe1bcc45d915924725af4b5285e700c900ae2cb80e71002149403e802b24fa0cac19885030ec64da2040c5590a4a022203bc3fd009d01ae2fa8e6e809f038c06c8349009e014202ece6f0035013ea5292ad00d6008a00bc55907f21a8c356805d0582005c2964045ad0e4d22021ca130bce17b45038425141100a62088029008a006c027831b231a010a014c04f00520364738404f86361044b0f831b0052011400d8077009e00160c4800480ef0c6c014804500ee348476280e30102063c2fe812081030c6c03b8ec5021e011410e4077863600a4022801b03d200140c4818f1d7233ec0718700809f07b40f88f86805302544f8804500362844014838c808b002c50889f10626284c3be89dc8083006c0408041085e0d4c0528045140a013c0034045814a036402286d7013a01dc95694a500d5027639986b5082e598446f88730dee14e405480af1426027400340af8e66598446b91590d6a5904b5f925724762dd45bc842316fd02a6607865516f5029602284172e0a0d0456e86550149010600d842d01020104054800713e102ae5b68bb9175e2ea45d58749264102a6216841701520274055953f07aa15242a58ba717661b4435a873f07be0c2432f86f3117a22ec3d49159253648e45e040ab884a10b435a8bb9175e48b45d440a98a72027604883fc8103010400d8081085a2eda040c01b0102001c5084081a5ba0d4c508804f81b202440018f7f291501060278c2301020ac435c804f07b2105c00d86d3013a30340208beb098a100c3cb4041813a303436980a917ba010450840a987b254fc217409d87b201dc04ac42500950206576804f882e020436980bb15ba195456e83d913ee013a040c41715de2fec1f18b84800339c41a4840b05e60002022c9cd000e0af4022836f06f60b1404040458046105c59289cd164642f4022408187f20b1c0e2831280e3152404e402d8e4a00b2028c081142100ee01d961480472fdc04a8c01012a01440e7802307b201c46108c1f0e661d1c50793d1012a01440e783d900e2308460f86810d861e5457588e92ae61ea43474023970202540258bb5012a014460f80231801025660f842500a22e043998c0b1842155c2f3874922cd024639f85b30432086c0fc8011107e021c93493df061225bc0168c3880a33084507801b0016307c3998077181601445f496430f56238477d8aeb2ae602ac46940518036283c0038a0f1702307c005807718161ccc2d980d900a258ac5ed9555125239d4a278b2080a316cc3a98c1f0432086c302809d00a200f46bb867d1832197c6098cb504ce2c84a9f8fd08027188c9d8801280ff441c7b481bd2031009e08781f72692009c076407d811658a203bc425000d016602c804a80df1b5c048404b8096281a023d00500fe011a025c9f100de27341888a130e8e28442bb804b069e2814b1f88e90f524a6ca528a00809728441318a1114261d1c03789cd13e2261447487a900961bec9ad404b80de27344f88a130e8e26144758a050aaa012a037ca110aee01bc040404b80962772037c78114261d1c50889f1141e01bc37484d3140a155403b8cbf141625041b289dc80ef284450287331426100c675963c80df283c5098a1113e2280c035921911d21ea411e89d100de271cb268a0480df486447688a3237a283459596bb2b4e282a034c5e7205d01965038a0d140645d4504403d815200f2030c0fd00f9017e16780932111017616093348087010c1ba900e80ab1de49ba402582064a5200fc4b3085228c2008c1fb03f2073c2fe86030c0a009400f80111f1d009610d81950bfa180c3029141004a123c80d82ab00a1009630186050bfa45040fc8fcf204a01848a3401f83f607e410d81950bfa180c057805f003e00940348ebc803f180c2fe8195043607ec02f80af03f218141d18319016602d428a9151003e1bc4037401f8bfa065410d860503f60e8c18c80b50a2a454407f80950c06017c0fc80b302f204ac28680af00aa073c03287df0c5215dc0039143226a)))) (q (q (ReplayFast.packedGroup 5 0x25c9478301001e2b6426f823b0f8e38ec0d087d300310056000801f2a0a003400380050ea6022c20980d9039e324439f81890c0618142748599049a0c249b68d77072e55d426d824306b20c04007c0311d061004410916515b1000600680d900060084012800700160ff400d80d91ce24994a45966f0602005417682cb0406003c2bb837b02c20004196802700521c3c0c1802b1a9209d2015c0d9000e15dc1fe8021001e009400f800b003639c4932801505da080cb37816100020cb4a45802700521c3c0c18f430ee20f7c70084a71f1a0e02014d5b51e7641d468a80cb02fe00ea013c0fb00c1009600595730029007e00f811901b218141a4401f803e086c006401f803e008606c8348803f045400683fd000d00061a48001049d006e2d98006802b073c02095848013008c004801500a100262128009141227c45098a1119d627743a48365098e2812004c01b0012073c39f836f0ea655cc03a801d80820fe200dca130a12109400d8a11140a28242f382988013284400f89cd0052002400e878313a237c439a88dd004207545098085140228249548213140e179c00d8a0507aa155c506805513b900860108425011100864e8801d1be2235c8ac80671425007e00e89d1142628446f888d722b248f44ee40099422274400f89cd003a37c446f887310261de44e384151d0a1afc4b482d10012282c32f823900de581c500401f9426274400e8a111be2235c8ac873500521b4c20a89dd2cc61d2428488d9213e02341c38088803b0074508842514261dec3a980d907f6274439a8a0909160224502807b0aae237400f8a0d276e277200fd237073e4e8c1d7877100e500760288017804600560068425010a01640039011078e52940b4804d0146023c20b83fb17ae288439985e912c9004e00985fd0105004e88f801300360054003804b07920d3a00ac0830026006c10c82070aee16cc934875301d20054014837b1f8a000c2db8f68802b04ec9ef807507f1004e0e7800d803600f400681e9002e005430180d90c0a004c071810f00c60cec00f821d0b3601b4013803900063c4c7e78fd30dde3f22009c0d90036011c015800d802a00340c4936f2976212417480330026105c00e8a111426282401182991409007600a800d084a4f0a009c015001a005c9b78013003a038c019401d802a00f400d801d03d617f488f401d802a17f47864013801a00f400a801b01b2447c0f58f0d0042006a006c01b001a0364843400d808600f400b8015109200341fd801d01c6043c19d84752a2e087403681bf004a00bc1678013138e0dec0298028805f03648774025837e0fec7ac8f51059e) (ReplayFast.packedGroup 3 0x449474015803e0004002800d0016003c06c81cf002e181420195d708260104883809f1a52025c947919300230784055400f839e55cc28b836f0039001600280070019001600280010c06007c09d87530b364f7c006800b0432003c4b783090022001400680d90006081a007cc391aed00160008017003e0364002818900c6541400680070ea6022c007812100b6100c6948097251e03d40f0834d00e202aa007c001003e54140068007000a1d4c04581650312180c1fd8413001e13a400a85990ac2077a007c001003e54140068007000a1d4c04580d9039e32441bd80170c06181410480311d0639842008e9d1a52)) (q (ReplayFast.packedGroup 2 0xbb40318f69223a446c85190e31df200dc0bf849f051a042c32d400f802a0004002801105be0b9c1fd801f001a002c00780a7002e08246948097251e31441d688e10fda072c0d280aa8023005400f8001000a0034005800f0432001c06c807f1a52004403883e48023007c002800d0016003c06c8017012e) (q (ReplayFast.packedGroup 1 0xc0c7800d000e00b4a968086800700040068f7f01b2000a000c001001a002c0038091002a004400780130002036400680070c0a180c2bb800505ce) (ReplayFast.packedGroup 0 0x480230002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34132 : (runProg 6 (evenMask 217) (s34132,get4 s34132 0) p34132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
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
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h46 h64 h77 h78 h91 h96 h106 h111 h112 h124 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u112 Z3296 112) 124) 128)
  have u126 := (R u128 (R u124 (R u112 Z3302 112) 124) 128)
  have u120 := (R u128 (R u124 (R u112 Z3307 112) 124) 128)
  have good : Claims4 f s34132 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,(R Z7344 u77 77),(R u1 Z4 1)⟩,⟨(R (R Z754 u77 77) u111 111),(R (R (R Z4826 u32 32) u78 78) u96 96),(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,⟨Z1508,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1508,Z1508⟩,⟨(R u112 Z2498 112),Z6646,(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R u68 Z168 68),Z3730,(R Z7480 u111 111),(R u68 Z168 68)⟩,⟨(R Z969 u91 91),(R (R Z4982 u32 32) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1803,Z5947,Z1803,Z1803⟩,⟨(R u53 Z2721 53),(R Z6814 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4010 u78 78) u106 106),Z7733,(R u4 Z345 4)⟩,⟨Z1129,Z5202,Z1129,Z1129⟩,⟨Z1971,Z6206,Z1971,Z1971⟩,⟨(R u57 Z2920 57),(R Z7013 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4450 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1300,(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),Z1300,Z1300⟩,⟨Z2198,Z6414,Z2198,Z2198⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7173 u77 77),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3548,(R (R Z7379 u46 46) u77 77),(R u65 Z24 65)⟩,⟨(R u1 Z814 1),(R (R Z4848 u78 78) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1568,(R (R (R (R Z5649 u32 32) u96 96) u120 120) u127 127),Z1568,Z1568⟩,⟨Z2580,Z6725,Z2580,Z2580⟩⟩,⟨⟨(R u65 Z213 65),Z3787,(R Z7527 u46 46),(R u65 Z213 65)⟩,⟨(R u68 Z1008 68),(R Z5008 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1837 4),Z6010,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2744 117),(R Z6870 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z384,(R Z4120 u127 127),Z7797,Z384⟩,⟨Z1163,(R (R (R Z5243 u32 32) u96 96) u120 120),Z1163,Z1163⟩,⟨Z2007,(R Z6256 u77 77),Z2007,Z2007⟩,⟨(R u121 Z2938 121),(R Z7062 u77 77),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z606,(R Z4539 u120 120),Z606,Z606⟩,⟨Z1331,(R (R Z5495 u91 91) u120 120),Z1331,Z1331⟩,⟨(R Z2240 u111 111),(R Z6478 u46 46),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3319,(R Z7198 u46 46),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3594,Z7411,(R u68 (R u65 Z64 65) 68)⟩,⟨Z885,(R Z4870 u78 78),Z885,Z885⟩,⟨(R u65 Z1692 65),(R Z5728 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,(R Z6748 u77 77),Z2623,Z2623⟩⟩,⟨⟨(R Z275 u78 78),Z3829,(R Z7601 u46 46),(R Z275 u78 78)⟩,⟨(R u117 Z1064 117),Z5031,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1879 53),Z6082,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2761 53),(R Z6917 u77 77),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z461,(R (R Z4262 u32 32) u96 96),(R Z7833 u46 46),Z461⟩,⟨Z1186,(R (R Z5325 u91 91) u126 126),Z1186,Z1186⟩,⟨(R Z2052 u48 48),Z6306,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2981 121),Z7084,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z663,(R (R Z4747 u78 78) u120 120),Z663,Z663⟩,⟨Z1360,(R (R Z5550 u106 106) u127 127),Z1360,Z1360⟩,⟨Z2308,Z6538,Z2308,Z2308⟩,⟨Z3380,Z7259,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3651,Z7445,(R u4 Z149 4)⟩,⟨Z916,(R Z4937 u91 91),Z916,Z916⟩,⟨(R Z1760 u106 106),Z5802,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2667,(R (R Z6776 u77 77) u111 111),Z2667,Z2667⟩⟩,⟨⟨Z316,Z3878,Z7655,Z316⟩,⟨Z1113,(R (R Z5102 u32 32) u96 96),Z1113,Z1113⟩,⟨(R Z1945 u46 46),Z6146,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2821 53),Z6944,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z523,(R Z4407 u120 120),Z523,Z523⟩,⟨(R u57 Z1242 57),Z5384,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),Z6354,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 Z3088 124),Z7132,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z714,(R (R Z4802 u78 78) u91 91),Z714,Z714⟩,⟨Z1464,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1464,Z1464⟩,⟨Z2414,Z6582,Z2414,Z2414⟩,⟨Z3427,(R Z7297 u77 77),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3501,(R Z7356 u77 77),(R u1 Z8 1)⟩,⟨Z758,(R (R (R Z4830 u32 32) u78 78) u96 96),Z758,Z758⟩,⟨Z1518,(R (R Z5627 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2507,Z6666,Z2507,Z2507⟩⟩,⟨⟨(R u68 Z172 68),Z3737,(R Z7486 u111 111),(R u68 Z172 68)⟩,⟨(R u4 Z978 4),(R (R (R Z4987 u32 32) u96 96) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1814,(R Z5966 u77 77),Z1814,Z1814⟩,⟨(R u53 Z2726 53),(R Z6826 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4070 u32 32) u96 96),Z7743,(R u4 Z352 4)⟩,⟨Z1136,(R Z5217 u91 91),Z1136,Z1136⟩,⟨Z1975,(R Z6220 u46 46),Z1975,Z1975⟩,⟨(R u57 Z2926 57),(R Z7027 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4455 u32 32) u96 96) u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1311,(R Z5445 u91 91),Z1311,Z1311⟩,⟨Z2207,Z6430,Z2207,Z2207⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7179 u77 77),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3566,(R (R Z7388 u46 46) u77 77),(R u65 Z29 65)⟩,⟨Z833,(R Z4853 u78 78),Z833,Z833⟩,⟨Z1572,(R Z5664 u106 106),Z1572,Z1572⟩,⟨Z2598,Z6733,Z2598,Z2598⟩⟩,⟨⟨Z236,Z3794,(R Z7553 u46 46),Z236⟩,⟨(R u68 Z1015 68),(R Z5013 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1853 68),Z6022,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2749 117),Z6886,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z395 1),Z4143,Z7803,(R u1 Z395 1)⟩,⟨Z1169,(R Z5264 u120 120),Z1169,Z1169⟩,⟨Z2016,(R Z6266 u77 77),Z2016,Z2016⟩,⟨(R u121 Z2943 121),(R Z7066 u77 77),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z619,(R (R Z4719 u120 120) u127 127),Z619,Z619⟩,⟨Z1337,(R (R Z5510 u32 32) u96 96),Z1337,Z1337⟩,⟨(R Z2264 u48 48),Z6493,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3331,(R Z7211 u46 46),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3620,(R Z7419 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨Z890,(R (R Z4875 u78 78) u127 127),Z890,Z890⟩,⟨Z1706,(R Z5739 u120 120),Z1706,Z1706⟩,⟨Z2645,Z6755,Z2645,Z2645⟩⟩,⟨⟨(R Z280 u78 78),Z3835,(R (R Z7627 u46 46) u111 111),(R Z280 u78 78)⟩,⟨Z1070,(R Z5043 u120 120),Z1070,Z1070⟩,⟨(R u117 Z1900 117),(R Z6106 u77 77),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2786 117),(R Z6924 u77 77),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4314 u91 91),(R Z7838 u46 46),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1207 u32 32),(R (R Z5341 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u112 Z2061 112),Z6314,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z3012 57),Z7093,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4756 u78 78),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1397,(R Z5564 u126 126),Z1397,Z1397⟩,⟨(R Z2320 u46 46),Z6546,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3386,(R Z7268 u46 46),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3684,(R Z7450 u111 111),(R u4 Z155 4)⟩,⟨Z935,(R (R (R Z4953 u32 32) u91 91) u96 96),Z935,Z935⟩,⟨(R Z1764 u106 106),(R (R Z5813 u120 120) u127 127),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2678,Z6782,Z2678,Z2678⟩⟩,⟨⟨Z323,Z3882,(R Z7663 u46 46),Z323⟩,⟨Z1117,(R (R Z5119 u32 32) u96 96),Z1117,Z1117⟩,⟨Z1954,(R Z6158 u111 111),Z1954,Z1954⟩,⟨(R u117 Z2848 117),Z6972,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z541,(R (R Z4425 u32 32) u96 96),Z541,Z541⟩,⟨(R u57 Z1253 57),(R Z5411 u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2131 u106 106),Z6366,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 Z3092 124),(R Z7141 u46 46),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z718,(R (R Z4808 u78 78) u91 91),Z718,Z718⟩,⟨Z1472,(R (R (R Z5604 u32 32) u96 96) u120 120),Z1472,Z1472⟩,⟨Z2418,(R Z6592 u111 111),Z2418,Z2418⟩,⟨Z3443,(R (R Z7303 u46 46) u77 77),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3528,(R Z7360 u77 77),(R u1 Z12 1)⟩,⟨(R Z780 u48 48),(R (R (R (R Z4836 u32 32) u78 78) u96 96) u126 126),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R Z5638 u32 32) u96 96),(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6682,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u1 Z176 1),Z3753,Z7501,(R u1 Z176 1)⟩,⟨(R u4 Z986 4),(R Z4992 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1822 4),Z5982,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),Z6839,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4084 u106 106),(R Z7756 u111 111),(R u68 Z366 68)⟩,⟨Z1148,(R Z5234 u127 127),Z1148,Z1148⟩,⟨Z1982,(R Z6234 u77 77),Z1982,Z1982⟩,⟨(R u121 Z2930 121),Z7043,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4463 u32 32) u96 96) u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1316,(R Z5458 u91 91),Z1316,Z1316⟩,⟨Z2224,Z6442,Z2224,Z2224⟩,⟨Z3230,(R (R Z7185 u77 77) u111 111),Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3581,(R (R Z7393 u46 46) u77 77),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),(R (R Z4858 u78 78) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),(R Z5696 u126 126),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨Z2602,Z6738,Z2602,Z2602⟩⟩,⟨⟨Z248,Z3800,Z7568,Z248⟩,⟨(R u53 Z1032 53),(R (R Z5020 u106 106) u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1860 68),Z6042,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2753,(R Z6897 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z422 65),(R Z4187 u127 127),(R Z7808 u46 46),(R u65 Z422 65)⟩,⟨Z1175,(R Z5291 u127 127),Z1175,Z1175⟩,⟨Z2026,(R (R Z6280 u46 46) u77 77),Z2026,Z2026⟩,⟨(R u57 Z2951 57),Z7072,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z623,(R (R (R Z4738 u32 32) u78 78) u96 96),Z623,Z623⟩,⟨Z1343,(R (R Z5515 u32 32) u96 96),Z1343,Z1343⟩,⟨(R u112 Z2273 112),Z6510,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3352,(R Z7224 u111 111),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3637,Z7429,(R u68 (R u65 Z116 65) 68)⟩,⟨Z901,(R (R Z4892 u78 78) u126 126),Z901,Z901⟩,⟨Z1724,(R Z5753 u106 106),Z1724,Z1724⟩,⟨Z2649,(R Z6766 u77 77),Z2649,Z2649⟩⟩,⟨⟨Z291,Z3861,Z7643,Z291⟩,⟨Z1098,(R Z5050 u127 127),Z1098,Z1098⟩,⟨(R u117 Z1909 117),Z6122,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2807 53),(R Z6930 u77 77),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z493,(R (R Z4330 u91 91) u106 106),(R (R Z7849 u46 46) u111 111),Z493⟩,⟨(R Z1229 u96 96),(R (R (R Z5348 u32 32) u96 96) u120 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2079 u120 120),Z6326,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7115 u111 111),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z706,(R (R (R Z4786 u32 32) u78 78) u96 96),Z706,Z706⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R Z5582 u120 120) u126 126),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R (R Z2344 u77 77) u111 111),(R Z6554 u46 46),(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,⟨Z3413,(R Z7280 u111 111),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3696,(R Z7457 u46 46),(R u68 Z160 68)⟩,⟨Z942,(R Z4957 u91 91),Z942,Z942⟩,⟨Z1788,(R (R Z5837 u126 126) u127 127),Z1788,Z1788⟩,⟨(R Z2692 u60 60),Z6788,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z330,Z3886,Z7688,Z330⟩,⟨Z1121,(R Z5134 u120 120),Z1121,Z1121⟩,⟨Z1962,Z6174,Z1962,Z1962⟩,⟨Z2878,Z6992,Z2878,Z2878⟩⟩,⟨⟨Z546,(R (R (R Z4432 u32 32) u96 96) u106 106),Z546,Z546⟩,⟨(R u121 Z1270 121),(R Z5423 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2159 u46 46),(R Z6386 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7158,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z723,(R (R (R Z4813 u32 32) u78 78) u96 96),Z723,Z723⟩,⟨Z1495,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1495,Z1495⟩,⟨(R Z2425 u48 48),Z6610,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3470,(R (R Z7316 u46 46) u77 77),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3540,(R (R Z7366 u46 46) u77 77),(R u1 Z17 1)⟩,⟨(R u112 Z791 112),(R Z4840 u78 78),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1564,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1564,Z1564⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6702 u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z193 1),Z3778,(R Z7509 u111 111),(R u1 Z193 1)⟩,⟨(R u68 Z999 68),(R Z5000 u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1831 4),Z5994,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2740 117),Z6851,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4107 u120 120),(R Z7764 u46 46),(R u68 Z373 68)⟩,⟨Z1157,(R (R Z5238 u32 32) u96 96),Z1157,Z1157⟩,⟨Z1995,(R Z6246 u77 77),Z1995,Z1995⟩,⟨(R u121 Z2934 121),(R Z7056 u77 77),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4468 u32 32) u96 96) u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1326,(R Z5475 u91 91),Z1326,Z1326⟩,⟨(R Z2236 u111 111),Z6455,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3234 u64 64),Z7192,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3586,Z7400,(R u4 (R u1 Z38 1) 4)⟩,⟨Z864,(R (R (R Z4864 u78 78) u106 106) u120 120),Z864,Z864⟩,⟨(R u1 Z1663 1),Z5719,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2609,Z6743,Z2609,Z2609⟩⟩,⟨⟨Z254,Z3823,Z7586,Z254⟩,⟨(R u117 Z1056 117),(R Z5025 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1865,Z6062,Z1865,Z1865⟩,⟨(R u53 Z2757 53),Z6907,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z440,Z4206,(R Z7819 u46 46),Z440⟩,⟨Z1179,(R (R Z5312 u126 126) u127 127),Z1179,Z1179⟩,⟨Z2030,Z6294,Z2030,Z2030⟩,⟨(R u57 Z2955 57),Z7077,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z655,(R Z4742 u78 78),Z655,Z655⟩,⟨Z1350,(R (R (R Z5520 u32 32) u96 96) u127 127),Z1350,Z1350⟩,⟨(R u124 Z2278 124),Z6526,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3359,(R Z7244 u46 46),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3644,Z7435,(R u4 Z144 4)⟩,⟨Z911,(R (R (R Z4899 u78 78) u120 120) u126 126),Z911,Z911⟩,⟨Z1735,(R (R Z5775 u106 106) u120 120),Z1735,Z1735⟩,⟨Z2661,(R Z6770 u77 77),Z2661,Z2661⟩⟩,⟨⟨Z306,Z3874,Z7647,Z306⟩,⟨Z1105,(R (R Z5075 u32 32) u96 96),Z1105,Z1105⟩,⟨(R u117 Z1917 117),Z6132,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2817 53),Z6937,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z517,(R (R Z4355 u91 91) u120 120),Z517,Z517⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5363 u106 106),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u57 Z2091 57),(R Z6338 u111 111),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u128 (R u124 Z3084 124) 128),(R Z7125 u111 111),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨Z710,(R (R Z4797 u78 78) u126 126),Z710,Z710⟩,⟨Z1447,(R (R Z5590 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u112 Z2376 112),Z6561,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3420,(R Z7290 u111 111),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3725,Z7474,(R u68 Z164 68)⟩,⟨(R Z964 u91 91),(R Z4975 u120 120),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1796,(R (R Z5868 u126 126) u127 127),Z1796,Z1796⟩,⟨(R u124 Z2701 124),Z6798,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z3990 u78 78) u91 91),(R Z7708 u46 46),(R u4 Z335 4)⟩,⟨Z1125,Z5196,Z1125,Z1125⟩,⟨Z1966,Z6194,Z1966,Z1966⟩,⟨(R u57 Z2914 57),(R Z7005 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4438 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1282 u91 91),(R (R (R Z5434 u32 32) u91 91) u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2190,Z6402,Z2190,Z2190⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7165,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z737,(R Z4820 u78 78),Z737,Z737⟩,⟨(R Z1499 u77 77),(R (R (R (R Z5615 u32 32) u96 96) u106 106) u126 126),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u128 (R u112 Z2494 112) 128),Z6630,(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,⟨Z3486,(R Z7333 u77 77),Z3486,Z3486⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R (R Z7349 u46 46) u77 77),(R u1 Z5 1)⟩,⟨(R (R Z755 u77 77) u111 111),(R (R (R Z4827 u32 32) u78 78) u96 96),(R (R Z755 u77 77) u111 111),(R (R Z755 u77 77) u111 111)⟩,⟨Z1509,(R (R (R Z5623 u32 32) u96 96) u126 126),Z1509,Z1509⟩,⟨(R u128 (R u112 Z2499 112) 128),Z6654,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩⟩,⟨⟨(R u68 Z169 68),Z3732,Z7481,(R u68 Z169 68)⟩,⟨Z970,(R (R Z4983 u32 32) u96 96),Z970,Z970⟩,⟨Z1805,Z5954,Z1805,Z1805⟩,⟨(R u53 Z2722 53),Z6819,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4011 u78 78) u106 106),Z7735,(R u4 Z346 4)⟩,⟨Z1130,(R Z5206 u126 126),Z1130,Z1130⟩,⟨Z1972,Z6210,Z1972,Z1972⟩,⟨(R u57 Z2921 57),Z7017,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4451 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1302,(R (R (R (R Z5441 u32 32) u91 91) u96 96) u126 126),Z1302,Z1302⟩,⟨Z2199,Z6418,Z2199,Z2199⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7175 u77 77),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3550,(R Z7383 u77 77),(R u65 Z25 65)⟩,⟨(R u1 Z819 1),(R (R Z4849 u78 78) u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1569,(R (R (R (R Z5652 u32 32) u96 96) u126 126) u127 127),Z1569,Z1569⟩,⟨Z2581,Z6726,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z214 65),Z3789,(R Z7535 u46 46),(R u65 Z214 65)⟩,⟨(R u68 Z1010 68),(R Z5010 u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1838 4),(R Z6014 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2745 117),(R Z6874 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z387,(R (R Z4137 u32 32) u96 96),(R Z7799 u46 46),Z387⟩,⟨Z1164,(R (R (R Z5245 u32 32) u96 96) u126 126),Z1164,Z1164⟩,⟨Z2009,(R Z6258 u77 77),Z2009,Z2009⟩,⟨(R u121 Z2939 121),(R Z7063 u77 77),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z608,(R Z4566 u106 106),Z608,Z608⟩,⟨Z1334,(R (R (R Z5504 u91 91) u120 120) u126 126),Z1334,Z1334⟩,⟨(R Z2241 u111 111),(R Z6480 u46 46),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3321,(R Z7199 u111 111),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3595,Z7413,(R u68 (R u65 Z65 65) 68)⟩,⟨Z887,(R Z4871 u78 78),Z887,Z887⟩,⟨(R u65 Z1694 65),(R Z5730 u126 126),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2634,Z6749,Z2634,Z2634⟩⟩,⟨⟨(R Z276 u78 78),Z3830,(R Z7608 u46 46),(R Z276 u78 78)⟩,⟨(R u117 Z1065 117),(R Z5032 u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1883 53),(R Z6085 u46 46),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2762 53),(R Z6918 u77 77),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z462,(R (R Z4264 u32 32) u96 96),(R Z7834 u111 111),Z462⟩,⟨Z1189,(R (R Z5327 u32 32) u96 96),Z1189,Z1189⟩,⟨(R Z2055 u48 48),Z6309,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2999,Z7087,Z2999,Z2999⟩⟩,⟨⟨Z664,(R (R Z4749 u78 78) u126 126),Z664,Z664⟩,⟨Z1367,Z5551,Z1367,Z1367⟩,⟨(R Z2316 u46 46),Z6541,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3382,Z7260,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3675,Z7447,(R u4 Z152 4)⟩,⟨Z917,(R (R Z4939 u32 32) u96 96),Z917,Z917⟩,⟨Z1761,(R Z5806 u127 127),Z1761,Z1761⟩,⟨Z2669,(R Z6777 u77 77),Z2669,Z2669⟩⟩,⟨⟨Z317,Z3879,(R Z7656 u46 46),Z317⟩,⟨Z1114,(R (R Z5116 u32 32) u96 96),Z1114,Z1114⟩,⟨(R Z1948 u46 46),Z6150,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2822 53),Z6961,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z526,(R (R Z4421 u32 32) u96 96),Z526,Z526⟩,⟨(R u57 Z1244 57),(R Z5393 u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2125 121),Z6358,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7133 u46 46),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z715,(R (R (R Z4803 u78 78) u91 91) u106 106),Z715,Z715⟩,⟨Z1469,(R (R Z5599 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2415,(R Z6586 u46 46),Z2415,Z2415⟩,⟨Z3428,(R Z7298 u77 77),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3503,(R Z7357 u77 77),(R u1 Z9 1)⟩,⟨Z759,(R (R (R Z4832 u32 32) u78 78) u96 96),Z759,Z759⟩,⟨Z1519,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1519,Z1519⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6674 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z173 68),Z3738,Z7490,(R u68 Z173 68)⟩,⟨(R u4 Z980 4),(R (R (R Z4989 u32 32) u96 96) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1815,Z5970,Z1815,Z1815⟩,⟨(R u53 Z2728 53),Z6829,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4071 u32 32) u96 96),(R Z7744 u46 46),(R u4 Z353 4)⟩,⟨Z1137,(R (R Z5220 u91 91) u126 126),Z1137,Z1137⟩,⟨Z1976,(R Z6222 u111 111),Z1976,Z1976⟩,⟨(R u57 Z2927 57),(R Z7028 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1313,(R (R Z5454 u91 91) u106 106),Z1313,Z1313⟩,⟨Z2217,(R Z6434 u46 46),Z2217,Z2217⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7182 u77 77),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3569,(R (R Z7389 u77 77) u111 111),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),(R Z4854 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1573,(R (R Z5668 u106 106) u120 120),Z1573,Z1573⟩,⟨Z2599,Z6735,Z2599,Z2599⟩⟩,⟨⟨Z237,Z3795,(R Z7557 u46 46),Z237⟩,⟨(R u68 Z1016 68),(R Z5015 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1854 68),Z6034,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2750 117),Z6891,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4167,(R Z7804 u46 46),(R u1 Z398 1)⟩,⟨Z1172,(R Z5267 u127 127),Z1172,Z1172⟩,⟨Z2022,(R Z6270 u77 77),Z2022,Z2022⟩,⟨(R u121 Z2944 121),Z7069,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z620,(R Z4735 u78 78),Z620,Z620⟩,⟨Z1338,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1338,Z1338⟩,⟨(R Z2266 u60 60),Z6494,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3337,(R Z7212 u111 111),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3632,Z7423,(R u4 (R u1 Z91 1) 4)⟩,⟨Z895,(R Z4878 u78 78),Z895,Z895⟩,⟨Z1712,(R Z5742 u127 127),Z1712,Z1712⟩,⟨Z2646,(R Z6760 u46 46),Z2646,Z2646⟩⟩,⟨⟨Z281,Z3837,Z7633,Z281⟩,⟨Z1076,(R Z5045 u126 126),Z1076,Z1076⟩,⟨(R u117 Z1903 117),Z6110,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2789 117),(R Z6927 u77 77),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z7840 u111 111),(R Z490 u106 106)⟩,⟨(R Z1208 u32 32),(R (R (R Z5342 u32 32) u96 96) u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u112 Z2065 112),Z6316,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z3013 57),(R Z7103 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4764 u78 78) u120 120),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1415 u32 32),Z5572,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2321,Z6549,Z2321,Z2321⟩,⟨Z3388,(R Z7269 u111 111),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3689,Z7451,(R u4 Z156 4)⟩,⟨Z938,(R Z4954 u91 91),Z938,Z938⟩,⟨Z1765,(R (R Z5816 u126 126) u127 127),Z1765,Z1765⟩,⟨Z2679,Z6783,Z2679,Z2679⟩⟩,⟨⟨Z327,Z3883,(R Z7674 u46 46),Z327⟩,⟨Z1118,(R (R (R Z5123 u32 32) u96 96) u120 120),Z1118,Z1118⟩,⟨Z1957,Z6162,Z1957,Z1957⟩,⟨(R (R Z2857 u120 120) u127 127),Z6976,(R (R Z2857 u120 120) u127 127),(R (R Z2857 u120 120) u127 127)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4426 u32 32) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u57 Z1254 57),(R (R Z5413 u120 120) u126 126),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2145,Z6370,Z2145,Z2145⟩,⟨(R u124 Z3093 124),Z7147,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z719,(R (R (R Z4809 u78 78) u91 91) u120 120),Z719,Z719⟩,⟨Z1473,(R (R (R Z5606 u32 32) u96 96) u126 126),Z1473,Z1473⟩,⟨Z2419,Z6594,Z2419,Z2419⟩,⟨Z3446,(R (R Z7304 u77 77) u111 111),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3531,(R Z7362 u77 77),(R u1 Z13 1)⟩,⟨(R (R Z781 u32 32) u48 48),(R (R (R (R Z4837 u32 32) u78 78) u96 96) u127 127),(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z5639 u32 32) u96 96) u120 120),(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6690 u46 46) u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z180 1),Z3756,Z7502,(R u1 Z180 1)⟩,⟨(R u4 Z987 4),Z4993,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1825 4),Z5986,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2736 53),(R Z6844 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4087,(R Z7759 u46 46),(R u68 Z367 68)⟩,⟨Z1151,(R (R Z5235 u32 32) u96 96),Z1151,Z1151⟩,⟨Z1984,(R Z6236 u77 77),Z1984,Z1984⟩,⟨(R u121 Z2931 121),(R Z7049 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4465 u32 32) u96 96) u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1317,(R (R Z5460 u91 91) u120 120),Z1317,Z1317⟩,⟨Z2225,Z6450,Z2225,Z2225⟩,⟨Z3231,(R Z7186 u77 77),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3582,(R (R Z7395 u77 77) u111 111),(R u65 Z34 65)⟩,⟨(R u65 Z851 65),(R (R Z4859 u78 78) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5708 u106 106),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2606,Z6739,Z2606,Z2606⟩⟩,⟨⟨Z249,Z3801,(R Z7574 u46 46),Z249⟩,⟨(R u53 Z1036 53),Z5021,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1862 68),Z6050,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2754 53),(R Z6901 u77 77),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4194 u91 91),Z7810,(R u65 Z427 65)⟩,⟨Z1176,(R Z5303 u120 120),Z1176,Z1176⟩,⟨(R Z2027 u111 111),(R (R Z6282 u77 77) u111 111),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2952 57),Z7073,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z625,(R Z4739 u78 78),Z625,Z625⟩,⟨Z1346,(R (R Z5516 u32 32) u96 96),Z1346,Z1346⟩,⟨(R u124 (R u112 Z2274 112) 124),Z6514,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨Z3353,Z7228,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3639,(R Z7430 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨Z903,(R (R Z4893 u78 78) u127 127),Z903,Z903⟩,⟨Z1726,(R Z5756 u106 106),Z1726,Z1726⟩,⟨Z2658,(R Z6767 u77 77),Z2658,Z2658⟩⟩,⟨⟨Z302,Z3866,Z7644,Z302⟩,⟨Z1100,(R (R Z5052 u120 120) u126 126),Z1100,Z1100⟩,⟨(R u117 Z1911 117),Z6126,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2808 53),Z6933,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z512,(R Z4335 u91 91),Z512,Z512⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R Z5350 u32 32) u96 96) u126 126),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2083,Z6330,Z2083,Z2083⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7118,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z707,(R (R Z4789 u78 78) u106 106),Z707,Z707⟩,⟨(R u124 Z1435 124),(R (R Z5587 u32 32) u96 96),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2345 u77 77) u111 111),(R Z6556 u46 46),(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,⟨Z3415,(R Z7283 u46 46),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3710,(R Z7458 u111 111),(R u68 Z161 68)⟩,⟨Z947,(R Z4960 u91 91),Z947,Z947⟩,⟨Z1789,(R Z5855 u126 126),Z1789,Z1789⟩,⟨(R u124 Z2694 124),(R Z6789 u46 46),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z332,(R Z3959 u120 120),(R Z7693 u46 46),Z332⟩,⟨Z1122,(R Z5149 u106 106),Z1122,Z1122⟩,⟨Z1963,Z6178,Z1963,Z1963⟩,⟨(R Z2880 u64 64),Z6996,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4433 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2161 u46 46),(R Z6388 u46 46),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u128 (R u124 Z3097 124) 128),(R Z7159 u46 46),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨Z724,(R Z4814 u78 78),Z724,Z724⟩,⟨(R Z1496 u77 77),(R (R (R Z5611 u32 32) u96 96) u106 106),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u112 Z2491 112),(R Z6614 u46 46),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3471,(R (R Z7317 u77 77) u111 111),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3545,(R (R Z7367 u77 77) u111 111),(R u1 Z18 1)⟩,⟨(R u112 Z793 112),(R Z4844 u78 78),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1565,(R (R (R Z5645 u32 32) u96 96) u126 126),Z1565,Z1565⟩,⟨Z2560,Z6714,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z202 65),Z3780,Z7510,(R u65 Z202 65)⟩,⟨(R u68 Z1002 68),Z5003,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1833 4),Z5998,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2741 117),(R Z6852 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4113 u126 126),(R Z7783 u46 46),(R u68 Z377 68)⟩,⟨Z1158,(R (R Z5239 u32 32) u96 96),Z1158,Z1158⟩,⟨Z1998,(R Z6250 u77 77),Z1998,Z1998⟩,⟨(R u121 Z2935 121),(R Z7057 u77 77),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z595,(R Z4474 u106 106),Z595,Z595⟩,⟨Z1328,(R Z5476 u91 91),Z1328,Z1328⟩,⟨(R Z2237 u111 111),Z6456,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3235 u64 64),Z7193,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3589,Z7401,(R u4 (R u1 Z39 1) 4)⟩,⟨Z873,(R (R (R Z4866 u78 78) u106 106) u126 126),Z873,Z873⟩,⟨(R u1 Z1666 1),(R Z5721 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2610,(R Z6744 u46 46),Z2610,Z2610⟩⟩,⟨⟨Z257,Z3826,Z7588,Z257⟩,⟨(R u117 Z1058 117),(R Z5027 u126 126),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1871,Z6068,Z1871,Z1871⟩,⟨(R u53 Z2758 53),Z6910,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z452,(R Z4214 u106 106),(R Z7823 u46 46),Z452⟩,⟨Z1180,(R Z5313 u91 91),Z1180,Z1180⟩,⟨Z2033,Z6298,Z2033,Z2033⟩,⟨(R u57 Z2956 57),(R Z7078 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z657,(R Z4743 u78 78),Z657,Z657⟩,⟨Z1353,Z5533,Z1353,Z1353⟩,⟨(R u124 (R u112 Z2285 112) 124),Z6533,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨Z3373,Z7248,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3645,Z7439,(R u4 Z145 4)⟩,⟨Z913,(R (R Z4908 u32 32) u96 96),Z913,Z913⟩,⟨Z1736,(R Z5792 u120 120),Z1736,Z1736⟩,⟨Z2663,(R Z6773 u77 77),Z2663,Z2663⟩⟩,⟨⟨Z307,Z3875,(R Z7648 u46 46),Z307⟩,⟨Z1107,Z5079,Z1107,Z1107⟩,⟨Z1924,Z6134,Z1924,Z1924⟩,⟨(R u53 Z2818 53),Z6940,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z518,(R (R Z4369 u32 32) u96 96),Z518,Z518⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5373 u106 106),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u57 Z2093 57),(R Z6340 u111 111),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7126,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z711,(R (R Z4799 u78 78) u91 91),Z711,Z711⟩,⟨Z1450,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1450,Z1450⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z6562,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨Z3422,(R Z7294 u77 77),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3726,(R Z7475 u46 46),(R u68 Z165 68)⟩,⟨Z966,(R (R Z4979 u32 32) u96 96),Z966,Z966⟩,⟨Z1797,Z5903,Z1797,Z1797⟩,⟨(R u124 Z2706 124),(R Z6802 u46 46),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u4 Z339 4),(R Z3994 u78 78),(R Z7719 u46 46),(R u4 Z339 4)⟩,⟨Z1126,Z5197,Z1126,Z1126⟩,⟨Z1968,Z6196,Z1968,Z1968⟩,⟨(R u57 Z2916 57),(R Z7006 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4446 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1288,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1288,Z1288⟩,⟨Z2194,Z6406,Z2194,Z2194⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7167 u46 46) u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z739,(R (R Z4822 u78 78) u120 120),Z739,Z739⟩,⟨Z1500,(R (R (R (R Z5616 u32 32) u96 96) u106 106) u127 127),Z1500,Z1500⟩,⟨(R u112 Z2495 112),Z6634,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3488,(R (R Z7339 u46 46) u77 77),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3498,(R (R Z7350 u77 77) u111 111),(R u1 Z6 1)⟩,⟨(R Z756 u111 111),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1510,(R (R (R Z5624 u32 32) u96 96) u127 127),Z1510,Z1510⟩,⟨(R u128 (R u112 Z2500 112) 128),(R Z6658 u46 46),(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩⟩,⟨⟨(R u68 Z170 68),Z3733,(R (R Z7483 u46 46) u111 111),(R u68 Z170 68)⟩,⟨(R u4 Z973 4),(R (R Z4985 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1808,Z5958,Z1808,Z1808⟩,⟨(R u53 Z2724 53),Z6823,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4035 u78 78) u120 120),Z7736,(R u4 Z347 4)⟩,⟨Z1134,(R Z5207 u127 127),Z1134,Z1134⟩,⟨Z1973,Z6214,Z1973,Z1973⟩,⟨(R u57 Z2922 57),(R Z7018 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4453 u32 32) u96 96) u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1305,(R (R (R (R Z5442 u32 32) u91 91) u96 96) u127 127),Z1305,Z1305⟩,⟨Z2200,Z6422,Z2200,Z2200⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7176 u77 77),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3555,(R (R Z7384 u46 46) u77 77),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),(R Z4850 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1570,Z5654,Z1570,Z1570⟩,⟨Z2582,(R Z6727 u46 46),Z2582,Z2582⟩⟩,⟨⟨(R Z225 u77 77),Z3792,(R Z7542 u46 46),(R Z225 u77 77)⟩,⟨(R u68 Z1012 68),(R Z5011 u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1848 68),(R Z6016 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2747 117),(R (R Z6878 u46 46) u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4138 u32 32) u96 96),(R Z7800 u111 111),(R u1 Z389 1)⟩,⟨Z1165,(R (R (R Z5246 u32 32) u96 96) u127 127),Z1165,Z1165⟩,⟨Z2010,(R Z6260 u77 77),Z2010,Z2010⟩,⟨(R u121 Z2940 121),(R (R Z7064 u46 46) u77 77),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z609,(R Z4679 u120 120),Z609,Z609⟩,⟨Z1335,(R (R (R Z5508 u91 91) u126 126) u127 127),Z1335,Z1335⟩,⟨Z2242,(R Z6481 u111 111),Z2242,Z2242⟩,⟨Z3323,Z7200,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z88,Z3596,Z7414,Z88⟩,⟨Z888,(R (R Z4872 u78 78) u120 120),Z888,Z888⟩,⟨(R u65 Z1698 65),(R Z5731 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,Z6751,Z2635,Z2635⟩⟩,⟨⟨Z277,Z3832,(R Z7619 u46 46),Z277⟩,⟨(R u117 Z1067 117),(R Z5035 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1885 53),(R Z6086 u46 46),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2763 53),(R Z6922 u77 77),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z464,(R Z4274 u106 106),Z7835,Z464⟩,⟨(R Z1203 u32 32),(R Z5336 u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2056 u48 48),Z6310,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z3010 57),Z7090,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z666,(R (R Z4750 u78 78) u127 127),Z666,Z666⟩,⟨Z1394,(R Z5555 u120 120),Z1394,Z1394⟩,⟨(R Z2318 u46 46),Z6542,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3384,(R Z7261 u46 46),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3677,Z7448,(R u4 Z153 4)⟩,⟨Z926,Z4946,Z926,Z926⟩,⟨(R Z1762 u106 106),(R Z5809 u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2672,Z6780,Z2672,Z2672⟩⟩,⟨⟨Z321,Z3880,(R Z7657 u111 111),Z321⟩,⟨Z1115,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1115,Z1115⟩,⟨(R Z1949 u46 46),(R Z6154 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2844 117),Z6964,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z532,(R (R Z4422 u32 32) u96 96),Z532,Z532⟩,⟨(R u57 Z1248 57),Z5403,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),Z6361,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7134 u111 111),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z716,(R (R Z4804 u78 78) u91 91),Z716,Z716⟩,⟨Z1470,(R (R Z5600 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2416,(R Z6588 u46 46),Z2416,Z2416⟩,⟨Z3430,(R Z7301 u77 77),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3505,(R (R Z7358 u46 46) u77 77),(R u1 Z10 1)⟩,⟨Z760,(R (R (R Z4833 u32 32) u78 78) u96 96),Z760,Z760⟩,⟨Z1520,(R (R (R Z5630 u32 32) u96 96) u126 126),Z1520,Z1520⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6676 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z174 68),Z3739,(R Z7497 u46 46),(R u68 Z174 68)⟩,⟨(R u4 Z982 4),(R (R (R Z4990 u32 32) u96 96) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1817,Z5974,Z1817,Z1817⟩,⟨(R u53 Z2729 53),Z6830,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4072 u32 32) u96 96),(R Z7745 u111 111),(R u68 Z361 68)⟩,⟨Z1141,(R (R Z5222 u32 32) u96 96),Z1141,Z1141⟩,⟨Z1977,(R Z6224 u111 111),Z1977,Z1977⟩,⟨(R u57 Z2928 57),(R (R Z7031 u46 46) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4461 u32 32) u96 96) u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1314,(R Z5455 u91 91),Z1314,Z1314⟩,⟨Z2219,(R Z6436 u46 46),Z2219,Z2219⟩,⟨(R Z3183 u46 46),(R Z7183 u77 77),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,(R Z7390 u77 77),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R (R Z4855 u78 78) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1593,Z5675,Z1593,Z1593⟩,⟨Z2600,Z6736,Z2600,Z2600⟩⟩,⟨⟨Z242,Z3797,(R (R Z7561 u46 46) u111 111),Z242⟩,⟨Z1018,(R (R Z5017 u106 106) u120 120),Z1018,Z1018⟩,⟨(R u68 Z1857 68),(R Z6038 u77 77),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2751 117),Z6894,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4171,(R Z7805 u111 111),(R u65 Z415 65)⟩,⟨Z1173,(R Z5283 u126 126),Z1173,Z1173⟩,⟨(R Z2024 u111 111),(R Z6274 u77 77),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2945 121),Z7070,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z621,(R (R Z4736 u78 78) u91 91),Z621,Z621⟩,⟨Z1339,(R (R Z5512 u32 32) u96 96),Z1339,Z1339⟩,⟨(R (R Z2267 u48 48) u60 60),Z6502,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3341,Z7220,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3633,Z7424,(R u4 (R u1 Z92 1) 4)⟩,⟨Z897,(R (R Z4881 u78 78) u126 126),Z897,Z897⟩,⟨Z1717,(R Z5746 u127 127),Z1717,Z1717⟩,⟨Z2647,(R Z6761 u111 111),Z2647,Z2647⟩⟩,⟨⟨Z289,Z3839,(R Z7639 u46 46),Z289⟩,⟨Z1088,(R Z5046 u127 127),Z1088,Z1088⟩,⟨(R u117 Z1905 117),Z6114,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2805 u120 120) u126 126),(R (R Z6928 u46 46) u77 77),(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z4319 u32 32) u91 91) u96 96),(R (R Z7843 u46 46) u111 111),(R (R Z491 u78 78) u106 106)⟩,⟨Z1209,(R (R Z5343 u32 32) u96 96),Z1209,Z1209⟩,⟨(R u112 Z2067 112),Z6318,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z3014 57),Z7108,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z677 u46 46),(R (R (R Z4771 u32 32) u78 78) u96 96),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1418 u60 60),(R Z5573 u120 120),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2326,Z6550,Z2326,Z2326⟩,⟨Z3390,(R Z7275 u111 111),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3690,Z7455,(R u4 Z157 4)⟩,⟨Z940,(R Z4955 u91 91),Z940,Z940⟩,⟨Z1782,Z5823,Z1782,Z1782⟩,⟨(R Z2690 u60 60),Z6784,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z328,Z3884,(R Z7678 u46 46),Z328⟩,⟨Z1119,(R (R (R Z5125 u32 32) u96 96) u126 126),Z1119,Z1119⟩,⟨Z1959,(R Z6170 u77 77),Z1959,Z1959⟩,⟨Z2865,(R Z6978 u46 46),Z2865,Z2865⟩⟩,⟨⟨(R Z544 u91 91),(R (R (R Z4429 u32 32) u96 96) u106 106),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1256,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1256,Z1256⟩,⟨Z2151,Z6374,Z2151,Z2151⟩,⟨(R u124 Z3094 124),(R Z7148 u46 46),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z720,(R (R (R Z4811 u78 78) u91 91) u126 126),Z720,Z720⟩,⟨Z1474,(R (R (R Z5607 u32 32) u96 96) u127 127),Z1474,Z1474⟩,⟨Z2420,Z6602,Z2420,Z2420⟩,⟨Z3456,(R Z7305 u77 77),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3534,(R Z7364 u77 77),(R u1 Z15 1)⟩,⟨(R (R Z783 u32 32) u48 48),(R Z4838 u78 78),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z5641 u32 32) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6692 u46 46) u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z186 1),Z3763,Z7507,(R u1 Z186 1)⟩,⟨(R u4 Z989 4),Z4996,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1827 4),Z5989,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),(R Z6845 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4088,(R Z7760 u111 111),(R u68 Z371 68)⟩,⟨Z1152,(R (R Z5236 u32 32) u96 96),Z1152,Z1152⟩,⟨Z1986,(R Z6238 u77 77),Z1986,Z1986⟩,⟨(R u121 Z2932 121),(R Z7053 u77 77),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4466 u32 32) u96 96) u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1320,(R (R Z5464 u91 91) u106 106),Z1320,Z1320⟩,⟨Z2230,Z6453,Z2230,Z2230⟩,⟨(R Z3232 u64 64),Z7189,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3583,Z7398,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z854 65),(R (R Z4862 u78 78) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R Z5709 u106 106),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨Z2607,Z6740,Z2607,Z2607⟩⟩,⟨⟨Z250,Z3806,Z7576,Z250⟩,⟨(R u53 Z1038 53),Z5023,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1863 68),Z6054,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2755 53),Z6902,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4198,(R (R Z7812 u46 46) u111 111),(R u65 Z428 65)⟩,⟨Z1177,(R Z5305 u126 126),Z1177,Z1177⟩,⟨(R Z2028 u111 111),(R (R Z6284 u77 77) u111 111),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2953 57),Z7074,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z653,(R Z4740 u78 78),Z653,Z653⟩,⟨Z1347,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1347,Z1347⟩,⟨(R u112 Z2275 112),(R Z6518 u46 46),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3355,(R Z7234 u46 46),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3641,(R Z7431 u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨Z905,(R (R Z4894 u78 78) u120 120),Z905,Z905⟩,⟨Z1729,(R Z5762 u106 106),Z1729,Z1729⟩,⟨Z2659,(R Z6768 u77 77),Z2659,Z2659⟩⟩,⟨⟨Z303,Z3868,Z7645,Z303⟩,⟨Z1103,(R (R Z5053 u120 120) u127 127),Z1103,Z1103⟩,⟨(R u117 Z1913 117),Z6129,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2809 53),Z6934,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z514,(R Z4346 u91 91),Z514,Z514⟩,⟨(R Z1231 u120 120),(R (R (R Z5351 u32 32) u96 96) u127 127),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u57 Z2086 57),(R Z6334 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3039 121),Z7123,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z708,(R Z4793 u78 78),Z708,Z708⟩,⟨(R u124 Z1436 124),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2346 u77 77),(R Z6557 u111 111),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3417,(R (R Z7287 u46 46) u111 111),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3712,(R Z7464 u46 46),(R u68 Z162 68)⟩,⟨Z950,(R Z4961 u91 91),Z950,Z950⟩,⟨Z1790,(R Z5856 u127 127),Z1790,Z1790⟩,⟨Z2696,(R Z6790 u111 111),Z2696,Z2696⟩⟩,⟨⟨Z333,(R Z3975 u78 78),Z7700,Z333⟩,⟨Z1123,(R Z5168 u120 120),Z1123,Z1123⟩,⟨Z1964,Z6182,Z1964,Z1964⟩,⟨(R Z2881 u64 64),(R Z6997 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4434 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2162 u46 46),(R Z6390 u111 111),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u124 Z3098 124),(R Z7160 u111 111),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z725,(R Z4815 u78 78),Z725,Z725⟩,⟨(R Z1497 u77 77),(R (R (R Z5612 u32 32) u96 96) u106 106),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R u128 (R u112 Z2492 112) 128),(R Z6618 u111 111),(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,⟨Z3472,(R Z7323 u77 77),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,(R (R Z7373 u46 46) u77 77),(R u65 Z21 65)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R Z4845 u78 78) u120 120),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1566,(R (R (R Z5646 u32 32) u96 96) u127 127),Z1566,Z1566⟩,⟨Z2576,Z6716,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z207 65),Z3782,(R Z7518 u46 46),(R u65 Z207 65)⟩,⟨(R u68 Z1004 68),Z5006,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1834 4),Z6002,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2742 117),(R Z6859 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4116 u126 126),(R Z7787 u46 46),(R u68 Z378 68)⟩,⟨Z1160,(R (R Z5241 u32 32) u96 96),Z1160,Z1160⟩,⟨Z2003,(R Z6253 u77 77),Z2003,Z2003⟩,⟨(R u121 Z2936 121),(R Z7058 u77 77),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z602,(R Z4499 u120 120),Z602,Z602⟩,⟨Z1329,(R Z5483 u91 91),Z1329,Z1329⟩,⟨(R Z2238 u111 111),Z6462,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3237,Z7196,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3591,(R Z7407 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨Z879,(R (R (R Z4867 u78 78) u106 106) u127 127),Z879,Z879⟩,⟨(R u1 Z1674 1),(R Z5723 u126 126),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2611,(R Z6745 u111 111),Z2611,Z2611⟩⟩,⟨⟨Z264,Z3827,Z7595,Z264⟩,⟨(R u117 Z1059 117),(R Z5028 u127 127),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1874 53),Z6070,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2759 53),(R Z6913 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z453,(R Z4254 u91 91),(R Z7824 u111 111),Z453⟩,⟨Z1181,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1181,Z1181⟩,⟨Z2042,Z6301,Z2042,Z2042⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7079 u111 111),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z658,(R Z4745 u78 78),Z658,Z658⟩,⟨Z1355,(R Z5545 u106 106),Z1355,Z1355⟩,⟨(R u124 (R u112 Z2287 112) 124),Z6534,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨Z3375,(R Z7253 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3647,(R Z7440 u46 46),(R u4 Z146 4)⟩,⟨Z914,(R Z4919 u126 126),Z914,Z914⟩,⟨Z1738,(R Z5794 u126 126),Z1738,Z1738⟩,⟨Z2665,(R Z6774 u77 77),Z2665,Z2665⟩⟩,⟨⟨Z311,Z3876,(R Z7649 u111 111),Z311⟩,⟨Z1108,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1108,Z1108⟩,⟨Z1928,Z6138,Z1928,Z1928⟩,⟨(R u53 Z2819 53),(R Z6942 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z519,(R (R Z4370 u32 32) u96 96),Z519,Z519⟩,⟨Z1235,(R Z5376 u106 106),Z1235,Z1235⟩,⟨(R u57 Z2095 57),Z6342,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 Z3086 124),Z7128,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z712,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z712,Z712⟩,⟨Z1458,(R (R (R Z5596 u32 32) u96 96) u126 126),Z1458,Z1458⟩,⟨Z2412,Z6570,Z2412,Z2412⟩,⟨Z3424,(R Z7295 u77 77),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3727,(R Z7476 u111 111),(R u68 Z166 68)⟩,⟨(R Z967 u91 91),(R (R Z4980 u32 32) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1799,Z5914,Z1799,Z1799⟩,⟨(R u124 Z2707 124),Z6804,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z3997 u32 32) u78 78) u96 96),(R Z7723 u46 46),(R u4 Z340 4)⟩,⟨Z1127,(R Z5198 u106 106),Z1127,Z1127⟩,⟨Z1969,Z6200,Z1969,Z1969⟩,⟨(R u57 Z2917 57),Z7009,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4447 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1296,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1296,Z1296⟩,⟨Z2195,Z6409,Z2195,Z2195⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7168 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z748,(R (R Z4824 u78 78) u126 126),Z748,Z748⟩,⟨Z1506,(R (R Z5617 u32 32) u96 96),Z1506,Z1506⟩,⟨(R u128 (R u112 Z2496 112) 128),(R Z6638 u46 46),(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,⟨Z3489,(R (R Z7340 u77 77) u111 111),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3500,(R Z7353 u77 77),(R u1 Z7 1)⟩,⟨(R (R Z757 u77 77) u111 111),(R (R (R Z4829 u32 32) u78 78) u96 96),(R (R Z757 u77 77) u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨Z1517,(R (R Z5626 u32 32) u96 96),Z1517,Z1517⟩,⟨(R u112 (R Z2502 u111 111) 112),(R Z6662 u111 111),(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩⟩,⟨⟨(R u68 Z171 68),Z3735,(R Z7484 u46 46),(R u68 Z171 68)⟩,⟨(R u4 Z976 4),(R (R Z4986 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1813,Z5962,Z1813,Z1813⟩,⟨(R u53 Z2725 53),(R Z6825 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4069 u32 32) u96 96),(R Z7737 u46 46),(R u4 Z351 4)⟩,⟨Z1135,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1135,Z1135⟩,⟨Z1974,(R Z6218 u46 46),Z1974,Z1974⟩,⟨(R u57 Z2925 57),(R Z7023 u46 46),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1306,(R Z5443 u91 91),Z1306,Z1306⟩,⟨Z2204,Z6426,Z2204,Z2204⟩,⟨(R Z3180 u64 64),(R Z7178 u77 77),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3563,(R (R Z7385 u77 77) u111 111),(R u65 Z28 65)⟩,⟨(R u1 Z825 1),(R Z4851 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1571,(R Z5659 u120 120),Z1571,Z1571⟩,⟨Z2585,(R Z6732 u77 77),Z2585,Z2585⟩⟩,⟨⟨Z228,Z3793,Z7552,Z228⟩,⟨(R u68 Z1013 68),(R Z5012 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1851 68),(R Z6018 u111 111),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2748 117),(R Z6879 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4140 u32 32) u96 96),Z7801,(R u1 Z392 1)⟩,⟨Z1167,(R Z5256 u126 126),Z1167,Z1167⟩,⟨Z2013,(R Z6262 u77 77),Z2013,Z2013⟩,⟨(R u121 Z2942 121),(R (R Z7065 u77 77) u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z615,(R Z4695 u120 120),Z615,Z615⟩,⟨Z1336,(R (R Z5509 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2246,Z6486,Z2246,Z2246⟩,⟨Z3327,Z7205,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3613,Z7416,(R u4 (R u1 Z89 1) 4)⟩,⟨Z889,(R (R Z4874 u78 78) u126 126),Z889,Z889⟩,⟨(R u65 Z1700 65),Z5738,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2639,Z6754,Z2639,Z2639⟩⟩,⟨⟨(R Z279 u78 78),Z3833,(R Z7623 u46 46),(R Z279 u78 78)⟩,⟨(R u117 Z1069 117),Z5042,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1887 53),Z6094,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2785 117),(R Z6923 u77 77),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z469,(R Z4309 u127 127),(R (R Z7837 u46 46) u111 111),Z469⟩,⟨Z1205,(R (R Z5340 u32 32) u96 96),Z1205,Z1205⟩,⟨(R u112 Z2058 112),Z6312,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z3011 57),(R Z7091 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z669,(R (R (R Z4755 u32 32) u78 78) u96 96),Z669,Z669⟩,⟨Z1396,(R Z5562 u120 120),Z1396,Z1396⟩,⟨(R Z2319 u46 46),Z6545,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3385,(R Z7262 u111 111),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3683,(R Z7449 u46 46),(R u4 Z154 4)⟩,⟨Z930,(R Z4948 u120 120),Z930,Z930⟩,⟨(R Z1763 u106 106),(R (R Z5812 u120 120) u126 126),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2673,Z6781,Z2673,Z2673⟩⟩,⟨⟨Z322,Z3881,Z7662,Z322⟩,⟨Z1116,(R (R Z5118 u32 32) u96 96),Z1116,Z1116⟩,⟨(R Z1950 u46 46),(R Z6156 u46 46),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2845 117),(R Z6967 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4423 u32 32) u96 96),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u57 Z1250 57),(R Z5407 u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2128 121),Z6362,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7135,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z717,(R (R Z4807 u78 78) u91 91),Z717,Z717⟩,⟨Z1471,(R (R Z5602 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2417,(R Z6590 u111 111),Z2417,Z2417⟩,⟨Z3441,(R Z7302 u77 77),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3506,(R (R Z7359 u77 77) u111 111),(R u1 Z11 1)⟩,⟨(R Z779 u32 32),(R (R (R (R Z4834 u32 32) u78 78) u96 96) u120 120),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1531,(R (R (R Z5631 u32 32) u96 96) u127 127),Z1531,Z1531⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6678 u111 111),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z175,Z3741,Z7499,Z175⟩,⟨(R u4 Z984 4),Z4991,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1818,Z5978,Z1818,Z1818⟩,⟨(R u53 Z2732 53),(R Z6835 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4080,(R Z7755 u46 46),(R u68 Z365 68)⟩,⟨Z1146,(R Z5225 u106 106),Z1146,Z1146⟩,⟨Z1981,Z6226,Z1981,Z1981⟩,⟨(R u57 Z2929 57),Z7042,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4462 u32 32) u96 96) u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1315,(R Z5456 u91 91),Z1315,Z1315⟩,⟨Z2223,(R Z6438 u111 111),Z2223,Z2223⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R Z7184 u46 46) u77 77),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,(R (R (R Z7392 u46 46) u77 77) u111 111),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),(R (R Z4857 u78 78) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z5678 u126 126),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨Z2601,Z6737,Z2601,Z2601⟩⟩,⟨⟨Z243,Z3799,Z7567,Z243⟩,⟨(R u53 Z1027 53),(R (R Z5019 u106 106) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1859 68),(R Z6040 u77 77),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2752 117),Z6896,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4175 u120 120),Z7806,(R u65 Z421 65)⟩,⟨Z1174,(R Z5290 u126 126),Z1174,Z1174⟩,⟨(R Z2025 u111 111),(R (R Z6278 u46 46) u77 77),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2946,Z7071,Z2946,Z2946⟩⟩,⟨⟨Z622,(R Z4737 u78 78),Z622,Z622⟩,⟨Z1340,(R (R Z5513 u32 32) u96 96),Z1340,Z1340⟩,⟨(R (R Z2268 u48 48) u60 60),Z6506,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3351,(R Z7223 u46 46),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3635,Z7428,(R u68 (R u65 Z115 65) 68)⟩,⟨Z899,(R (R Z4882 u78 78) u127 127),Z899,Z899⟩,⟨Z1723,(R (R Z5752 u126 126) u127 127),Z1723,Z1723⟩,⟨Z2648,(R Z6764 u77 77),Z2648,Z2648⟩⟩,⟨⟨Z290,Z3854,Z7641,Z290⟩,⟨Z1090,(R Z5049 u126 126),Z1090,Z1090⟩,⟨(R u117 Z1907 117),Z6118,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2806,(R (R Z6929 u77 77) u111 111),Z2806,Z2806⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4322 u91 91),(R Z7844 u46 46),(R (R Z492 u78 78) u106 106)⟩,⟨Z1211,(R (R Z5344 u32 32) u96 96),Z1211,Z1211⟩,⟨(R u112 Z2071 112),Z6322,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z3015 57),(R Z7114 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z705,(R (R Z4784 u78 78) u91 91),Z705,Z705⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5576 u127 127),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R Z2342 u111 111),(R Z6553 u46 46),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3412,(R Z7279 u46 46),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3691,Z7456,(R u4 Z158 4)⟩,⟨Z941,(R (R Z4956 u91 91) u106 106),Z941,Z941⟩,⟨Z1787,(R (R Z5834 u120 120) u127 127),Z1787,Z1787⟩,⟨(R Z2691 u60 60),Z6787,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z329,Z3885,(R (R Z7682 u46 46) u111 111),Z329⟩,⟨Z1120,(R (R (R Z5126 u32 32) u96 96) u127 127),Z1120,Z1120⟩,⟨Z1961,(R Z6172 u77 77),Z1961,Z1961⟩,⟨Z2869,(R Z6988 u46 46),Z2869,Z2869⟩⟩,⟨⟨(R Z545 u91 91),(R (R (R Z4430 u32 32) u96 96) u106 106),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u121 Z1268 121),(R Z5422 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2157 u46 46),Z6378,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7154 u46 46),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z721,(R (R (R Z4812 u78 78) u91 91) u127 127),Z721,Z721⟩,⟨Z1475,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1475,Z1475⟩,⟨Z2421,Z6606,Z2421,Z2421⟩,⟨Z3469,(R Z7309 u77 77),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3538,(R Z7365 u77 77),(R u1 Z16 1)⟩,⟨(R (R Z784 u32 32) u48 48),(R (R Z4839 u78 78) u106 106),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨Z1553,(R (R (R Z5642 u32 32) u96 96) u127 127),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6694 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z192 1),Z3776,(R Z7508 u46 46),(R u1 Z192 1)⟩,⟨(R u4 Z990 4),(R Z4998 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1828 4),Z5990,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2738 117),Z6850,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4097,(R (R Z7763 u46 46) u111 111),(R u68 Z372 68)⟩,⟨Z1155,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1155,Z1155⟩,⟨Z1988,(R Z6242 u77 77),Z1988,Z1988⟩,⟨(R u121 Z2933 121),(R Z7055 u77 77),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4467 u32 32) u96 96) u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1325,(R Z5473 u91 91),Z1325,Z1325⟩,⟨Z2235,Z6454,Z2235,Z2235⟩,⟨(R Z3233 u64 64),Z7190,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3585,Z7399,(R u4 (R u1 Z37 1) 4)⟩,⟨Z859,(R (R Z4863 u78 78) u106 106),Z859,Z859⟩,⟨Z1659,(R (R Z5715 u106 106) u126 126),Z1659,Z1659⟩,⟨Z2608,Z6742,Z2608,Z2608⟩⟩,⟨⟨Z251,Z3809,(R Z7584 u46 46),Z251⟩,⟨(R u117 Z1053 117),Z5024,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1864 68),Z6061,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2756 53),Z6904,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z436 u77 77),(R (R Z4202 u32 32) u96 96),(R Z7813 u46 46),(R Z436 u77 77)⟩,⟨Z1178,(R (R Z5308 u120 120) u126 126),Z1178,Z1178⟩,⟨(R Z2029 u111 111),(R Z6286 u77 77),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2954 57),Z7076,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z654,(R (R Z4741 u78 78) u106 106),Z654,Z654⟩,⟨Z1349,(R (R (R Z5519 u32 32) u96 96) u126 126),Z1349,Z1349⟩,⟨(R u124 Z2276 124),(R Z6520 u46 46),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3357,(R Z7235 u111 111),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3642,Z7434,(R u4 Z143 4)⟩,⟨Z908,(R (R Z4896 u78 78) u126 126),Z908,Z908⟩,⟨Z1734,(R (R Z5764 u106 106) u120 120),Z1734,Z1734⟩,⟨Z2660,(R Z6769 u77 77),Z2660,Z2660⟩⟩,⟨⟨Z304,Z3873,Z7646,Z304⟩,⟨Z1104,(R (R Z5060 u32 32) u96 96),Z1104,Z1104⟩,⟨(R u117 Z1914 117),Z6130,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2810 53),Z6936,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z515,(R Z4350 u91 91),Z515,Z515⟩,⟨(R (R Z1232 u96 96) u120 120),Z5355,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u57 Z2089 57),(R Z6336 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7124 u46 46),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z709,(R (R Z4795 u78 78) u120 120),Z709,Z709⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5589 u32 32) u96 96),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R Z2347 u77 77) u111 111),(R Z6558 u111 111),(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,⟨Z3418,(R Z7288 u46 46),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3713,(R Z7470 u46 46),(R u68 Z163 68)⟩,⟨Z956,(R (R Z4966 u32 32) u96 96),Z956,Z956⟩,⟨Z1791,(R (R Z5862 u126 126) u127 127),Z1791,Z1791⟩,⟨(R u124 Z2700 124),Z6791,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z334,(R Z3987 u78 78),(R Z7701 u46 46),Z334⟩,⟨Z1124,(R (R Z5195 u32 32) u96 96),Z1124,Z1124⟩,⟨Z1965,Z6193,Z1965,Z1965⟩,⟨(R Z2883 u64 64),Z7004,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4437 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u121 Z1280 121),(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,Z6394,Z2189,Z2189⟩,⟨(R u124 Z3102 124),(R Z7163 u46 46),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z736,(R (R Z4816 u78 78) u106 106),Z736,Z736⟩,⟨(R Z1498 u77 77),(R (R (R (R Z5613 u32 32) u96 96) u106 106) u120 120),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R u112 Z2493 112),Z6622,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3475,(R (R Z7328 u46 46) u77 77),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,(R (R Z7374 u77 77) u111 111),(R u65 Z22 65)⟩,⟨Z811,(R (R Z4847 u78 78) u126 126),Z811,Z811⟩,⟨Z1567,(R (R (R (R Z5648 u32 32) u96 96) u120 120) u126 126),Z1567,Z1567⟩,⟨Z2579,Z6724,Z2579,Z2579⟩⟩,⟨⟨(R u65 Z208 65),Z3784,Z7520,(R u65 Z208 65)⟩,⟨(R u68 Z1006 68),Z5007,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1836 4),Z6006,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2743 117),(R Z6865 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4118 u127 127),(R (R Z7791 u46 46) u111 111),(R u68 Z379 68)⟩,⟨Z1161,(R (R Z5242 u32 32) u96 96),Z1161,Z1161⟩,⟨Z2004,(R Z6254 u77 77),Z2004,Z2004⟩,⟨(R u121 Z2937 121),(R Z7059 u77 77),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z603,Z4519,Z603,Z603⟩,⟨Z1330,(R Z5494 u91 91),Z1330,Z1330⟩,⟨Z2239,Z6470,Z2239,Z2239⟩,⟨Z3317,Z7197,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3593,Z7409,(R u68 (R u65 Z63 65) 68)⟩,⟨Z882,(R Z4868 u78 78),Z882,Z882⟩,⟨(R u65 Z1689 65),(R Z5724 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z6746,Z2613,Z2613⟩⟩,⟨⟨Z270,Z3828,Z7600,Z270⟩,⟨(R u117 Z1062 117),Z5030,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1877 53),Z6078,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2760 53),(R Z6914 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z459,(R (R Z4261 u32 32) u96 96),(R (R Z7827 u46 46) u111 111),Z459⟩,⟨Z1182,(R Z5316 u91 91),Z1182,Z1182⟩,⟨Z2046,Z6302,Z2046,Z2046⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7080,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z660,(R Z4746 u78 78),Z660,Z660⟩,⟨Z1358,(R (R Z5547 u106 106) u120 120),Z1358,Z1358⟩,⟨Z2295,Z6537,Z2295,Z2295⟩,⟨Z3376,(R Z7254 u111 111),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3649,Z7444,(R u4 Z147 4)⟩,⟨Z915,(R (R Z4924 u32 32) u96 96),Z915,Z915⟩,⟨Z1750,(R Z5795 u127 127),Z1750,Z1750⟩,⟨Z2666,(R (R Z6775 u46 46) u77 77),Z2666,Z2666⟩⟩,⟨⟨Z315,Z3877,Z7650,Z315⟩,⟨Z1110,(R Z5093 u91 91),Z1110,Z1110⟩,⟨Z1937,Z6142,Z1937,Z1937⟩,⟨(R u53 Z2820 53),(R Z6943 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z520,(R Z4382 u106 106),Z520,Z520⟩,⟨(R u57 Z1239 57),(R (R Z5378 u106 106) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2121 121),Z6350,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 Z3087 124),Z7131,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z713,(R (R Z4801 u78 78) u91 91),Z713,Z713⟩,⟨Z1459,(R (R (R Z5597 u32 32) u96 96) u127 127),Z1459,Z1459⟩,⟨Z2413,Z6578,Z2413,Z2413⟩,⟨Z3425,(R Z7296 u77 77),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3729,(R Z7479 u46 46),(R u68 Z167 68)⟩,⟨(R Z968 u91 91),(R (R (R Z4981 u32 32) u96 96) u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1802,Z5923,Z1802,Z1802⟩,⟨(R Z2715 u120 120),Z6809,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4000 u32 32) u78 78) u96 96),(R (R Z7727 u46 46) u111 111),(R u4 Z341 4)⟩,⟨Z1128,Z5200,Z1128,Z1128⟩,⟨Z1970,Z6202,Z1970,Z1970⟩,⟨(R u57 Z2918 57),Z7010,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4449 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1299,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1299,Z1299⟩,⟨Z2196,Z6410,Z2196,Z2196⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7170 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z753 u77 77) u111 111),(R (R Z4825 u78 78) u127 127),(R (R Z753 u77 77) u111 111),(R (R Z753 u77 77) u111 111)⟩,⟨Z1507,(R (R Z5619 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u128 (R u112 Z2497 112) 128),(R Z6642 u111 111),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,⟨Z3491,(R Z7343 u77 77),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34132 ok34132)
