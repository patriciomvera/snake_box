import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s35939 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473723) (lf 1153018271696814102) (lf 90117)) (node (lf 1297089471455625232) (lf 14362591318) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 69823216705583) (lf 17046683744) (lf 69823216705583) (lf 69823216705583)) (node (lf 1117020816129196200) (lf 6493893502061884063756) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1384593) (lf 3408241) (lf 936852087323983904) (lf 1384593)) (node (lf 12416524453) (lf 94566322225196) (lf 12416524453) (lf 12416524453)) (node (lf 6107537483) (lf 7517012064) (lf 6107537483) (lf 6107537483)) (node (lf 958563) (lf 8560172032700990390284) (lf 958563) (lf 958563))) (node (node (lf 11879587985) (lf 963865986829303854) (lf 999913477626380326) (lf 11879587985)) (node (lf 105015240155279) (lf 12080382004) (lf 105015240155279) (lf 105015240155279)) (node (lf 14564237461) (lf 1022408384944848918) (lf 14564237461) (lf 14564237461)) (node (lf 136905641238713) (lf 1153018271159943182) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 50031738707987) (lf 1106032) (lf 1153030369411907652) (lf 50031738707987)) (node (lf 9002857885867424759972) (lf 7516979254) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825364451407) (lf 1022424879364341808) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195149) (lf 1153012774004375572) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597573) (lf 3260743) (lf 1044949472826425366) (lf 1597573)) (node (lf 55528894308389) (lf 117658348159062) (lf 55528894308389) (lf 55528894308389)) (node (lf 13356277955) (lf 113255738097740) (lf 13356277955) (lf 13356277955)) (node (lf 1941707) (lf 7969660049559096819724) (lf 1941707) (lf 1941707))) (node (node (lf 10403029131) (lf 3219847) (lf 999913477223727136) (lf 10403029131)) (node (lf 11745452195) (lf 95663551856686) (lf 11745452195) (lf 11745452195)) (node (lf 12322920488879339945998) (lf 1022408384273760268) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2056403) (lf 7010429358823966933006) (lf 2056403) (lf 2056403))) (node (node (lf 14161240211) (lf 1144013269854748677) (lf 1153029268558086192) (lf 14161240211)) (node (lf 62125695688745) (lf 963869282344288308) (lf 62125695688745) (lf 62125695688745)) (node (lf 103367511432038939215151126) (lf 1022421579353014298) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089211) (lf 972891878251495438) (lf 2089211) (lf 2089211))) (node (node (lf 1319067) (lf 963883578881130574) (lf 1153049062854688862) (lf 1319067)) (node (lf 31339772813353) (lf 139650460008506) (lf 31339772813353) (lf 31339772813353)) (node (lf 1859683) (lf 124808529903672) (lf 1859683) (lf 1859683)) (node (lf 3326229) (lf 8560117993903508357140) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1155205) (lf 3227993) (lf 8560117997202043240474) (lf 1155205)) (node (lf 30239724199971) (lf 136350046060664) (lf 30239724199971) (lf 30239724199971)) (node (lf 98531217821732469624815622) (lf 9371909873022863589454) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389501029) (lf 6936696424625011425292) (lf 8389501029) (lf 8389501029))) (node (node (lf 1171471) (lf 95668115922990) (lf 8560118002699601379364) (lf 1171471)) (node (lf 95119232770189) (lf 95663954690094) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297862) (lf 1022407284896333838) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023543) (lf 1153003977508569102) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546404981246148614) (lf 12482723847) (lf 1153025970560024632) (lf 84023517546404981246148614)) (node (lf 3691421747) (lf 98963563511860) (lf 3691421747) (lf 3691421747)) (node (lf 9076770979996205891734) (lf 124808529707040) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304358953151) (lf 7969669061156398088212) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 846764701211852940) (lf 117656804884566) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1116994424494424216) (lf 819276) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 108203214782563847118798886) (lf 140754334220348) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195173) (lf 999913476418420756) (lf 3195173) (lf 3195173)))) (node (node (node (lf 204817) (lf 3424613) (lf 936839992695898144) (lf 204817)) (node (lf 1384489) (lf 113261241024556) (lf 1384489) (lf 1384489)) (node (lf 7047028807) (lf 1144031961552732246) (lf 7047028807) (lf 7047028807)) (node (lf 8523735087) (lf 6789194529629104635916) (lf 8523735087) (lf 8523735087))) (node (node (lf 7600842271574581174406) (lf 11543085063) (lf 6789194543922755797030) (lf 7600842271574581174406)) (node (lf 26941189349415) (lf 1035923578652721198) (lf 26941189349415) (lf 26941189349415)) (node (lf 6107586579) (lf 1022408384810631188) (lf 6107586579) (lf 6107586579)) (node (lf 16577781975) (lf 936838891976294414) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972893717) (lf 14362402902) (lf 1153030368875036732) (lf 5972893717)) (node (lf 31339638464533) (lf 15435874358) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711885001) (lf 1044959919126413348) (lf 16711885001) (lf 16711885001)) (node (lf 2105592) (lf 7305631310497920057364) (lf 2105592) (lf 2105592))) (node (node (lf 122608365592731) (lf 126452897808486) (lf 122608365592731) (lf 122608365592731)) (node (lf 9224227823600260169882) (lf 14362116182) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 62129454243881) (lf 124809066971224) (lf 62129454243881) (lf 62129454243881)) (node (lf 3244337) (lf 936836693489877014) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286727) (lf 3309885) (lf 1153022669743390742) (lf 286727)) (node (lf 88521290481808) (lf 15436333158) (lf 88521290481808) (lf 88521290481808)) (node (lf 105015911243935) (lf 1015908) (lf 105015911243935) (lf 105015911243935)) (node (lf 893027) (lf 8559928838321111941132) (lf 893027) (lf 893027))) (node (node (lf 1646761) (lf 3506545) (lf 936853186835628064) (lf 1646761)) (node (lf 15637881001) (lf 1144008871808827436) (lf 15637881001) (lf 15637881001)) (node (lf 113263322349706) (lf 126452159529060) (lf 113263322349706) (lf 113263322349706)) (node (lf 811091) (lf 1153030365653811212) (lf 811091) (lf 811091))) (node (node (lf 1204243) (lf 95666572230702) (lf 1153040263003439142) (lf 1204243)) (node (lf 96218744414351) (lf 136351522422836) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443285653) (lf 1022424877619511318) (lf 16443285653) (lf 16443285653)) (node (lf 141303956054201) (lf 1153022669206519822) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1270064576834265106) (lf 1015813) (lf 1153049061109858372) (lf 1270064576834265106)) (node (lf 9002857885867424645268) (lf 1117019159478976566) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 140202699579551) (lf 114361021456432) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326221) (lf 7231916391796985692180) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597575) (lf 3391821) (lf 1153043560464629782) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 10603987034) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8338874188302428700867) (lf 117656066375756) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958091) (lf 6493929530858903093260) (lf 1958091) (lf 1958091))) (node (node (lf 11476787339) (lf 3441021) (lf 1153040262600785952) (lf 11476787339)) (node (lf 12550758539) (lf 102266258800686) (lf 12550758539) (lf 12550758539)) (node (lf 114912858300559) (lf 1022421578413490188) (lf 114912858300559) (lf 114912858300559)) (node (lf 1728691) (lf 8191020979543525720078) (lf 1728691) (lf 1728691))) (node (node (lf 1243006692703223812) (lf 1089590) (lf 999913478297468976) (lf 1243006692703223812)) (node (lf 11215841098488869093392) (lf 963869284625989684) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804653084887) (lf 1022439171539320858) (lf 135804653084887) (lf 135804653084887)) (node (lf 1711436586065756220) (lf 1153043559927758862) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12684845197) (lf 113258758144078) (lf 12684845197) (lf 12684845197)) (node (lf 66524279119913) (lf 102262098313274) (lf 66524279119913) (lf 66524279119913)) (node (lf 1892579) (lf 140749837197368) (lf 1892579) (lf 1892579)) (node (lf 3277079) (lf 8560136008302017871892) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1105927) (lf 3391835) (lf 972891879056801818) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 95669054717996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211393151171) (lf 113257214640206) (lf 118211393151171) (lf 118211393151171)) (node (lf 8389500973) (lf 7969714092754625363980) (lf 8389500973) (lf 8389500973))) (node (node (lf 9961593105863934074886) (lf 1294343) (lf 1153025969217847332) (lf 9961593105863934074886)) (node (lf 103915728511117) (lf 927837187461464110) (lf 103915728511117) (lf 103915728511117)) (node (lf 8781650092566125265038) (lf 1022420479036063758) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121147447) (lf 1153006176531857422) (lf 8121147447) (lf 8121147447))) (node (node (lf 711652314142883974) (lf 1116994970222804999) (lf 972891881070067768) (lf 711652314142883974)) (node (lf 12550840499) (lf 1035926877858742324) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769431) (lf 140754333990944) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204310257855) (lf 6493947549655459119124) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 122606352326811) (lf 9060614234) (lf 122606352326811) (lf 122606352326811)) (node (lf 34638576115739) (lf 17046683724) (lf 34638576115739) (lf 34638576115739)) (node (lf 131407143297191) (lf 140752723623998) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162407) (lf 1153040261795479572) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598041) (lf 3424615) (lf 6789194540624220913696) (lf 598041)) (node (lf 7046766631) (lf 11543543852) (lf 7046766631) (lf 7046766631)) (node (lf 13490512069) (lf 1035945568885309526) (lf 13490512069) (lf 13490512069)) (node (lf 16040911023) (lf 7969786150348663422988) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731791) (lf 1116987273641295879) (lf 8560081975002093977638) (lf 2214731791)) (node (lf 26941189316623) (lf 12080037940) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134467) (lf 1022421578950361108) (lf 14430134467) (lf 14430134467)) (node (lf 13872496543863466164312) (lf 6936723447322287325198) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10268893333) (lf 1106010) (lf 140751448539196) (lf 10268893333)) (node (lf 93091568025198314593337364) (lf 17046683702) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12765696389844703002698) (lf 1022418281623388198) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260675) (lf 1153009475469443092) (lf 3260675) (lf 3260675))) (node (node (lf 122608365592719) (lf 1144050653250650119) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570860077) (lf 14362312790) (lf 68723570860077) (lf 68723570860077)) (node (lf 62129454227497) (lf 17181573219) (lf 62129454227497) (lf 62129454227497)) (node (lf 3408183) (lf 936838892513165334) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548875) (lf 3547567) (lf 936853186164539414) (lf 548875)) (node (lf 11476967587) (lf 17046945918) (lf 11476967587) (lf 11476967587)) (node (lf 105015844126878) (lf 15436054630) (lf 105015844126878) (lf 105015844126878)) (node (lf 909387) (lf 5903624713299868942348) (lf 909387) (lf 909387))) (node (node (lf 1812045835) (lf 3473779) (lf 936856485370560544) (lf 1812045835)) (node (lf 3959791659) (lf 7896017207143898185774) (lf 3959791659) (lf 3959791659)) (node (lf 1495254455082893324) (lf 1144050653250683000) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 2007267) (lf 140751448145932) (lf 2007267) (lf 2007267))) (node (node (lf 3422740499) (lf 12080021509) (lf 7231952435987167510576) (lf 3422740499)) (node (lf 7010555477762724118670) (lf 98962086920244) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48934106587159) (lf 1022439171270885398) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445854497302812229816) (lf 936853185627668494) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12550660251) (lf 17046683653) (lf 1153040265150922822) (lf 12550660251)) (node (lf 34638441930775) (lf 117660227125306) (lf 34638441930775) (lf 34638441930775)) (node (lf 139652943757470) (lf 140749300326448) (lf 139652943757470) (lf 139652943757470)) (node (lf 3260687) (lf 8191147083631627206676) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335443) (lf 3408207) (lf 936836693758312474) (lf 1335443)) (node (lf 6641602578041397330052) (lf 139648580960346) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490495683) (lf 8322285644) (lf 13490495683) (lf 13490495683)) (node (lf 2056395) (lf 8559964867118130970636) (lf 2056395) (lf 2056395))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 936839992964333604) (lf 7453250302387237781643)) (node (lf 33538393350181) (lf 11677679662) (lf 33538393350181) (lf 33538393350181)) (node (lf 122609573945487) (lf 1022435872064864268) (lf 122609573945487) (lf 122609573945487)) (node (lf 8121131109) (lf 5903633721598635327502) (lf 8121131109) (lf 8121131109))) (node (node (lf 12147925139) (lf 117656670355510) (lf 1153040263674527792) (lf 12147925139)) (node (lf 97318524526737) (lf 98963563429940) (lf 97318524526737) (lf 97318524526737)) (node (lf 122609976631447) (lf 1022407286104293408) (lf 122609976631447) (lf 122609976631447)) (node (lf 69826975096895) (lf 6051207677487115059220) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1319061) (lf 1117005965339246599) (lf 1319061) (lf 1319061)) (node (lf 11511308765289616048152) (lf 102262098362426) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 57731139018789) (lf 1022424880169648188) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195163) (lf 1153025968144105492) (lf 3195163) (lf 3195163)))) (node (node (node (lf 581639) (lf 3539291) (lf 6125057710773940551712) (lf 581639)) (node (lf 127004935774371) (lf 810742497637990444) (lf 127004935774371) (lf 127004935774371)) (node (lf 7896134315035445444742) (lf 1117005965339426894) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584211047) (lf 7231862344203410636812) (lf 7584211047) (lf 7584211047))) (node (node (lf 113811198713999) (lf 113260301967438) (lf 1153030367264423972) (lf 113811198713999)) (node (lf 130303739076749) (lf 963865983809404974) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912791167120) (lf 124808529559566) (lf 114912791167120) (lf 114912791167120)) (node (lf 7986798679) (lf 6789122473134578204686) (lf 7986798679) (lf 7986798679))) (node (node (lf 963857191810515078) (lf 622599) (lf 1153040264211398712) (lf 963857191810515078)) (node (lf 12550824083) (lf 12482723894) (lf 12550824083) (lf 12550824083)) (node (lf 12691792317210438467608) (lf 1022420480512458788) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9445881521099733975230) (lf 1153006176934510612) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 105014166282383) (lf 8926298208) (lf 105014166282383) (lf 105014166282383)) (node (lf 105016045559987) (lf 13825245262) (lf 105016045559987) (lf 105016045559987)) (node (lf 8781695141208057757862) (lf 1022439174357893188) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309863) (lf 5903651740395191353366) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1253511) (lf 3211625) (lf 7969786161343779700768) (lf 1253511)) (node (lf 3825606697) (lf 11543740460) (lf 3825606697) (lf 3825606697)) (node (lf 14027399365) (lf 7516979290) (lf 14027399365) (lf 14027399365)) (node (lf 62129856913457) (lf 936849886958518284) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288604689) (lf 95666437537838) (lf 1153022670817132582) (lf 3288604689)) (node (lf 91277957943850287122169894) (lf 1035926877187260468) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14564352149) (lf 1022435872601735188) (lf 14564352149) (lf 14564352149)) (node (lf 141303956299993) (lf 1153012773601722382) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10805780629) (lf 1106016) (lf 936856487383826494) (lf 10805780629)) (node (lf 101716973740181) (lf 113257214492726) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332690034775) (lf 1022425978204897318) (lf 53332690034775) (lf 53332690034775)) (node (lf 3547567) (lf 7305649324896429572116) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140627843104910) (lf 95668115439662) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 103916399665325) (lf 917594) (lf 103916399665325) (lf 103916399665325)) (node (lf 66528037642281) (lf 1022439175700070488) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178809) (lf 8560036930209727168534) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 8560172038198548529174) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 1035941174596911182) (lf 12013887651) (lf 12013887651)) (node (lf 139650795946142) (lf 17046683760) (lf 139650795946142) (lf 139650795946142)) (node (lf 109412288176133264657432618) (lf 6789068428839538032652) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2885804043) (lf 3408249) (lf 7969885240535582031904) (lf 2885804043)) (node (lf 11745468587) (lf 810743597954924590) (lf 11745468587) (lf 11745468587)) (node (lf 52232104501263) (lf 1022399588180606988) (lf 52232104501263) (lf 52232104501263)) (node (lf 2023651) (lf 5903624714399380570126) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 98962757812231) (lf 936852088397725744) (lf 10403111059)) (node (lf 8781505959783715618958) (lf 1116991671688069172) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232641470535) (lf 1022407285701640218) (lf 52232641470535) (lf 52232641470535)) (node (lf 1024123) (lf 1153029266276384782) (lf 1024123) (lf 1024123))) (node (node (lf 102815008776331) (lf 8926298188) (lf 140751985573976) (lf 102815008776331)) (node (lf 93696104730989123407855638) (lf 126456320278586) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1585320401457315872) (lf 1022420481854636088) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3195157) (lf 7010591491709087449108) (lf 3195157) (lf 3195157)))) (node (node (node (lf 106501) (lf 3424599) (lf 8560036932408750424090) (lf 106501)) (node (lf 810742502202318980) (lf 136350046027876) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 56630687899719) (lf 963883575995449422) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584194661) (lf 6051252709085342334988) (lf 7584194661) (lf 7584194661))) (node (node (lf 9731940491) (lf 3473791) (lf 936845490522554404) (lf 9731940491)) (node (lf 59927477723173) (lf 11677859886) (lf 59927477723173) (lf 59927477723173)) (node (lf 122609439694991) (lf 140754333827084) (lf 122609439694991) (lf 122609439694991)) (node (lf 7852564533) (lf 7231799294908138962958) (lf 7852564533) (lf 7852564533))) (node (node (lf 1482901) (lf 136347495350279) (lf 8560136028093227171896) (lf 1482901)) (node (lf 97318457409680) (lf 98962758172724) (lf 97318457409680) (lf 97318457409680)) (node (lf 135804116066455) (lf 1022420480244023328) (lf 135804116066455) (lf 135804116066455)) (node (lf 14093884496544902398014) (lf 6936651393026784149524) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12684796045) (lf 117656670470230) (lf 12684796045) (lf 12684796045)) (node (lf 136351858458792) (lf 13825065036) (lf 136351858458792) (lf 136351858458792)) (node (lf 107598678058756990325784612) (lf 1022439173821022268) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3211553) (lf 936857584076898324) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1630343) (lf 3473761) (lf 1153011675298037792) (lf 1630343)) (node (lf 8486285992611741450374) (lf 1144008871808253996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489704943750) (lf 117654455795798) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8523735143) (lf 6494001588452941152268) (lf 8523735143) (lf 8523735143))) (node (node (lf 113811198828687) (lf 10604290160) (lf 140751448342564) (lf 113811198828687)) (node (lf 8707709976289488486540) (lf 1035923578652672046) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728595) (lf 140754333843470) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 7969714093854136991758) (lf 16712130791) (lf 16712130791))) (node (node (lf 3825410071) (lf 13825531982) (lf 1153025970828460092) (lf 3825410071)) (node (lf 33538661834789) (lf 14362001462) (lf 33538661834789) (lf 33538661834789)) (node (lf 14564384969) (lf 114360215953444) (lf 14564384969) (lf 14564384969)) (node (lf 17249059064) (lf 6789122476433113088020) (lf 17249059064) (lf 17249059064))) (node (node (lf 105014032031895) (lf 126452897726564) (lf 105014032031895) (lf 105014032031895)) (node (lf 9224227824150620029098) (lf 13825441870) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 62129454243941) (lf 1022435875957178438) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457327) (lf 6493974572352735019030) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1253509) (lf 3457387) (lf 7231952427191074488352) (lf 1253509)) (node (lf 11879653543) (lf 927836087949836332) (lf 11879653543) (lf 11879653543)) (node (lf 15638077641) (lf 139646433362010) (lf 15638077641) (lf 15638077641)) (node (lf 1657386792662171696) (lf 8560136003903971360780) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14026940559) (lf 11677319175) (lf 8560145025396877279270) (lf 14026940559)) (node (lf 97318524510351) (lf 12080218164) (lf 97318524510351) (lf 97318524510351)) (node (lf 1777861) (lf 140752723279892) (lf 1777861) (lf 1777861)) (node (lf 136905775325369) (lf 7305703364793423233038) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14563942553) (lf 15436128358) (lf 140751448555582) (lf 14563942553)) (node (lf 101716973625493) (lf 117656066375734) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825498701911) (lf 1044959919260631078) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227913) (lf 6494001592850987663380) (lf 3227913) (lf 3227913))) (node (node (lf 158331889188880) (lf 10603823158) (lf 158331889188880) (lf 158331889188880)) (node (lf 103916332548268) (lf 15435874400) (lf 103916332548268) (lf 103916332548268)) (node (lf 136904835915945) (lf 140754334580840) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309881) (lf 7231916392896497319958) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 548869) (lf 3522875) (lf 7231952421693516349462) (lf 548869)) (node (lf 1297089471455625232) (lf 1294426) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 69823216672815) (lf 15435874404) (lf 69823216672815) (lf 69823216672815)) (node (lf 1117020816129196200) (lf 6789041407241773760524) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1646737) (lf 3441009) (lf 7969840204539308245024) (lf 1646737)) (node (lf 15637749925) (lf 94565516967980) (lf 15637749925) (lf 15637749925)) (node (lf 6107553867) (lf 126451354222688) (lf 6107553867) (lf 6107553867)) (node (lf 958547) (lf 1153029266142167052) (lf 958547) (lf 958547))) (node (node (lf 14027071633) (lf 95666572050478) (lf 1044949473900167206) (lf 14027071633)) (node (lf 131404458762415) (lf 12080414772) (lf 131404458762415) (lf 131404458762415)) (node (lf 16443449493) (lf 1022413882503069718) (lf 16443449493) (lf 16443449493)) (node (lf 136905641107641) (lf 7231952417295469838350) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 50031738707979) (lf 16643981317) (lf 972891881875374148) (lf 50031738707979)) (node (lf 9002857885867424759956) (lf 8322285622) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 69825364418639) (lf 1022425978875985968) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244301) (lf 6789194534027151147028) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1138823) (lf 3293511) (lf 140751448227862) (lf 1138823)) (node (lf 55528894341157) (lf 117658348191830) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 113256140750924) (lf 13624713411) (lf 13624713411)) (node (lf 1941675) (lf 8559955859918876213260) (lf 1941675) (lf 1941675))) (node (node (lf 11476770955) (lf 3375485) (lf 1044949473497514016) (lf 11476770955)) (node (lf 12550791339) (lf 95663954509870) (lf 12550791339) (lf 12550791339)) (node (lf 100949364644899552838074382) (lf 1022413881831981068) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056371) (lf 7231790287708884205582) (lf 2056371) (lf 2056371))) (node (node (lf 7748434236364146507923) (lf 1144013270325116980) (lf 936857585955946544) (lf 7748434236364146507923)) (node (lf 62125695688721) (lf 963869282746941492) (lf 62125695688721) (lf 62125695688721)) (node (lf 103367511432038389123694614) (lf 1022424877887946778) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056379) (lf 1044949472289554446) (lf 2056379) (lf 2056379))) (node (node (lf 10403094669) (lf 963883579015348302) (lf 10403094669) (lf 10403094669)) (node (lf 31339772813337) (lf 927843784531230778) (lf 31339772813337) (lf 31339772813337)) (node (lf 827491) (lf 1022435875017654328) (lf 827491) (lf 827491)) (node (lf 3162391) (lf 1153022669609173012) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1220741) (lf 3277145) (lf 1153022670011826202) (lf 1220741)) (node (lf 56628540137507) (lf 1144050655398183032) (lf 56628540137507) (lf 56628540137507)) (node (lf 98531217821735768226848774) (lf 113256140849230) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315693645) (lf 7231844329804901122060) (lf 7315693645) (lf 7315693645))) (node (node (lf 9961448974183116652550) (lf 10604306486) (lf 936852087592419364) (lf 9961448974183116652550)) (node (lf 103915728511141) (lf 7896134300734210031662) (lf 103915728511141) (lf 103915728511141)) (node (lf 8191291231262545068174) (lf 1022408384407977998) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523817079) (lf 5903651735997144842254) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256777044238889312262) (lf 12483354682) (lf 936856486981173304) (lf 10256777044238889312262)) (node (lf 3959857203) (lf 1116991671688265780) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061472918) (lf 1022435873407041568) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304358887647) (lf 8559964871516177481748) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88521357615255) (lf 1144031962157006934) (lf 88521357615255) (lf 88521357615255)) (node (lf 1531963) (lf 917580) (lf 1531963) (lf 1531963)) (node (lf 108203214782563297027211302) (lf 1022424880303865918) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227941) (lf 1044949472692207636) (lf 3227941) (lf 3227941)))) (node (node (node (lf 335889) (lf 3457381) (lf 8191102054232423186464) (lf 335889)) (node (lf 2751782949) (lf 117659287601196) (lf 2751782949) (lf 2751782949)) (node (lf 5973286981) (lf 117655261151318) (lf 5973286981) (lf 5973286981)) (node (lf 7449731119) (lf 7231916387398939181068) (lf 7449731119) (lf 7449731119))) (node (node (lf 7600842271574514024582) (lf 11543830572) (lf 6936768496512700645414) (lf 7600842271574514024582)) (node (lf 34637904994347) (lf 95665028595758) (lf 34637904994347) (lf 34637904994347)) (node (lf 1761491) (lf 1022413882368851988) (lf 1761491) (lf 1761491)) (node (lf 1144050661371723990) (lf 8560027918612425900046) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 3825475609) (lf 737285) (lf 972891881338503228) (lf 3825475609)) (node (lf 33538661720085) (lf 917558) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711884953) (lf 140752723410980) (lf 16711884953) (lf 16711884953)) (node (lf 3162371) (lf 936836693355659284) (lf 3162371) (lf 3162371))) (node (node (lf 105014031999119) (lf 1117019160351539302) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548349) (lf 126458199326806) (lf 1548349) (lf 1548349)) (node (lf 66527500754985) (lf 122059750137950) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260721) (lf 7969714098252183502870) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548871) (lf 3244351) (lf 936852086652895254) (lf 548871)) (node (lf 1335331) (lf 1294448) (lf 1335331) (lf 1335331)) (node (lf 140200551866543) (lf 17046683748) (lf 140200551866543) (lf 140200551866543)) (node (lf 893003) (lf 1152999579327774732) (lf 893003) (lf 893003))) (node (node (lf 7379454317793767374980) (lf 3359091) (lf 8560145022098342395936) (lf 7379454317793767374980)) (node (lf 8560118009301034123428) (lf 810743594062610478) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 42336231399437) (lf 136347764326500) (lf 42336231399437) (lf 42336231399437)) (node (lf 111830139851395718072385586) (lf 972891878117277708) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1543675923) (lf 1116988374025961518) (lf 1153043561538371622) (lf 1543675923)) (node (lf 105015105904783) (lf 12080611380) (lf 105015105904783) (lf 105015105904783)) (node (lf 1098997070428668052) (lf 1022425977131155478) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 136904835801273) (lf 936852086116024334) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1270064576834265098) (lf 1089660) (lf 999913479773864006) (lf 1270064576834265098)) (node (lf 31339772796967) (lf 139646433361974) (lf 31339772796967) (lf 31339772796967)) (node (lf 140202699514015) (lf 1022435874480783408) (lf 140202699514015) (lf 140202699514015)) (node (lf 3162383) (lf 7305703368091958116372) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1204363) (lf 3457357) (lf 1153049058022850582) (lf 1204363)) (node (lf 88255274414894044227608580) (lf 10604019802) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1613893) (lf 6443188300) (lf 1613893) (lf 1613893)) (node (lf 1958059) (lf 6789077436038792790028) (lf 1958059) (lf 1958059))) (node (node (lf 13624270987) (lf 3473789) (lf 8560289137286418513952) (lf 13624270987)) (node (lf 6862972516324592599178) (lf 11677564974) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 122609573945543) (lf 1022424876948422668) (lf 122609573945543) (lf 122609573945543)) (node (lf 9224480056518695862450) (lf 8559955861018387841038) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10182836929063844724740) (lf 1105974) (lf 1044949474571255856) (lf 10182836929063844724740)) (node (lf 11216124826914795094032) (lf 9371909858729212428340) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610110881943) (lf 1044959918455324698) (lf 122610110881943) (lf 122610110881943)) (node (lf 1711436586065690684) (lf 1153049057485979662) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1269901) (lf 1035941173053407310) (lf 1269901) (lf 1269901)) (node (lf 11511025036863824265240) (lf 1116994970223067194) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1859779) (lf 140752723574840) (lf 1859779) (lf 1859779)) (node (lf 3293463) (lf 1153024868632461332) (lf 3293463) (lf 3293463)))) (node (node (node (lf 122887) (lf 3440987) (lf 1044949473094860826) (lf 122887)) (node (lf 88859811120682653817520134) (lf 8486285994806401679404) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127007486173379) (lf 113258019946574) (lf 127007486173379) (lf 127007486173379)) (node (lf 7315497005) (lf 8191075021639542636556) (lf 7315497005) (lf 7315497005))) (node (node (lf 9961593105863866925062) (lf 1294471) (lf 936856485638996004) (lf 9961593105863866925062)) (node (lf 130304812916909) (lf 8486430111093989425198) (lf 130304812916909) (lf 130304812916909)) (node (lf 8781650092016033906830) (lf 1022424877082640398) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523800679) (lf 6051252710184853962766) (lf 8523800679) (lf 8523800679))) (node (node (lf 7895918115861830975622) (lf 1144016568994218042) (lf 999913478834339896) (lf 7895918115861830975622)) (node (lf 12148170915) (lf 1035926878664048692) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348761) (lf 1022408385884373028) (lf 53332287348761) (lf 53332287348761)) (node (lf 140203773386943) (lf 7305604288900155785236) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88521357582479) (lf 136348368306266) (lf 88521357582479) (lf 88521357582479)) (node (lf 34638576050203) (lf 117661569302606) (lf 34638576050203) (lf 34638576050203)) (node (lf 135805189808295) (lf 1022425980218163268) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211559) (lf 8560289130689348747284) (lf 3211559) (lf 3211559)))) (node (node (node (lf 598057) (lf 3457383) (lf 7231916398394055458848) (lf 598057)) (node (lf 3288670245) (lf 126455380754476) (lf 3288670245) (lf 3288670245)) (node (lf 14027399367) (lf 117656066490454) (lf 14027399367) (lf 14027399367)) (node (lf 17114718415) (lf 8560081960708442816524) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288473615) (lf 94566926483500) (lf 1153018272770555942) (lf 3288473615)) (node (lf 34637904994319) (lf 927840484519755828) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134419) (lf 1022424877485293588) (lf 14430134419) (lf 14430134419)) (node (lf 13872496543863466164280) (lf 7305658328797149446158) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805780631) (lf 786437) (lf 1153040264479834172) (lf 10805780631)) (node (lf 93091568007182266614972436) (lf 117653516156982) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12765696389844703002650) (lf 1022420480646676518) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326211) (lf 6493992585651732906004) (lf 3326211) (lf 3326211))) (node (node (lf 7010483411371519295630) (lf 139647037456508) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570810925) (lf 139652339056726) (lf 68723570810925) (lf 68723570810925)) (node (lf 66527500738633) (lf 17181728976) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424567) (lf 1153011674626949142) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286739) (lf 3178821) (lf 1153025968278323222) (lf 286739)) (node (lf 12013838499) (lf 10604216396) (lf 12013838499) (lf 12013838499)) (node (lf 139650796044462) (lf 139653412798566) (lf 139650796044462) (lf 139650796044462)) (node (lf 909355) (lf 6051198665889813790732) (lf 909355) (lf 909355))) (node (node (lf 2885787659) (lf 3506547) (lf 8560172043696106668064) (lf 2885787659)) (node (lf 3020251147) (lf 810743596478529582) (lf 3020251147) (lf 3020251147)) (node (lf 12249124496039062568972) (lf 127558583541864) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007251) (lf 1153043559793541132) (lf 2007251) (lf 2007251))) (node (node (lf 5570256915) (lf 12080685108) (lf 936849889374437424) (lf 5570256915)) (node (lf 8781505959783715651750) (lf 98962489573428) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232775721031) (lf 1044959918186889238) (lf 52232775721031) (lf 52232775721031)) (node (lf 9187586568371679461560) (lf 8560145012202737745934) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12550627475) (lf 17046741118) (lf 1153049061244076102) (lf 12550627475)) (node (lf 31339772698647) (lf 12482986042) (lf 31339772698647) (lf 31339772698647)) (node (lf 139652943691934) (lf 140752723509296) (lf 139652943691934) (lf 139652943691934)) (node (lf 3293455) (lf 8560081965106489327636) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597587) (lf 3440975) (lf 8560009910810986151962) (lf 1597587)) (node (lf 774711505958748292) (lf 10604019808) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 109964384813188) (lf 8322318412) (lf 109964384813188) (lf 109964384813188)) (node (lf 1663147) (lf 5903651734897633214476) (lf 1663147) (lf 1663147))) (node (node (lf 1155085) (lf 3383707) (lf 1153012775078117412) (lf 1155085)) (node (lf 26941055082509) (lf 11677728814) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405666967695) (lf 1022439170599796748) (lf 131405666967695) (lf 131405666967695)) (node (lf 8121131061) (lf 6493929531958414721038) (lf 8121131061) (lf 8121131061))) (node (node (lf 1220755) (lf 8926265398) (lf 1153043562209460272) (lf 1220755)) (node (lf 797232803100295312) (lf 1116991671688183860) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 118211661586583) (lf 1022408385615937568) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826438225983) (lf 6124994653782087483412) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12684894349) (lf 117656670388310) (lf 12684894349) (lf 12684894349)) (node (lf 136901614280873) (lf 102262903668794) (lf 136901614280873) (lf 136901614280873)) (node (lf 64328208785445) (lf 1022425979681292348) (lf 64328208785445) (lf 64328208785445)) (node (lf 3244315) (lf 936856484565254164) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1171591) (lf 3318163) (lf 7231862355198526914592) (lf 1171591)) (node (lf 127005338443943) (lf 8486313016404165951532) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486430125394151096454) (lf 113258019979342) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523751535) (lf 936838891842076684) (lf 8523751535) (lf 8523751535))) (node (node (lf 96217938911371) (lf 10604290138) (lf 972891879727890468) (lf 96217938911371)) (node (lf 6936768500368374268044) (lf 963865984212058158) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027440272) (lf 1022435872199081998) (lf 14027440272) (lf 14027440272)) (node (lf 7986798647) (lf 7231844330904412749838) (lf 7986798647) (lf 7986798647))) (node (node (lf 1253401) (lf 1105996) (lf 1153043562746331192) (lf 1253401)) (node (lf 837768498751226002) (lf 102262903357494) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12691900403601495359512) (lf 1022421580024102948) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9445881521099197104318) (lf 6051252713483388846100) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 122606352326799) (lf 136347495694343) (lf 122606352326799) (lf 122606352326799)) (node (lf 105016045559963) (lf 126457662455886) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076843046387410583718) (lf 1044959921273897028) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326247) (lf 936833394954944534) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1384583) (lf 3309929) (lf 8560081971703559094304) (lf 1384583)) (node (lf 7046832169) (lf 139649520484396) (lf 7046832169) (lf 7046832169)) (node (lf 14564270277) (lf 8322285658) (lf 14564270277) (lf 14564270277)) (node (lf 62129722695729) (lf 8560117989505461846028) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9731956877) (lf 95666571755566) (lf 936852087726637094) (lf 9731956877)) (node (lf 91277957943849737030778894) (lf 98963563135028) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1728709) (lf 1022439171136667668) (lf 1728709) (lf 1728709)) (node (lf 141303956299961) (lf 6789194530728616263694) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12416393365) (lf 1089636) (lf 936857586895470654) (lf 12416393365)) (node (lf 103915996995749) (lf 117653784674358) (lf 103915996995749) (lf 103915996995749)) (node (lf 53332690034767) (lf 114360350171174) (lf 53332690034767) (lf 53332690034767)) (node (lf 3383707) (lf 936838892378947604) (lf 3383707) (lf 3383707))) (node (node (lf 8191210140627843072142) (lf 837768497341087796) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12685107381) (lf 16643981402) (lf 12685107381) (lf 12685107381)) (node (lf 108807751456828358694338600) (lf 1044959923018727518) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211577) (lf 1153012774138593302) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 936857584211116054) (lf 1138821)) (node (lf 8338730055520019054755) (lf 113260301779022) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1597507) (lf 16644014200) (lf 1597507) (lf 1597507)) (node (lf 1958125) (lf 7231790286609372577804) (lf 1958125) (lf 1958125))) (node (node (lf 2885902347) (lf 3424633) (lf 8560181050895361425440) (lf 2885902347)) (node (lf 11611234467) (lf 11677384750) (lf 11611234467) (lf 11611234467)) (node (lf 12322920488879339946054) (lf 1022401787203895308) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2023635) (lf 6124985643284297842702) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 98965107015732) (lf 1153024870511509552) (lf 12013723795)) (node (lf 8781505959233624260750) (lf 8486430114392524308532) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 47834326425623) (lf 1022408385213284378) (lf 47834326425623) (lf 47834326425623)) (node (lf 1040507) (lf 936857583674245134) (lf 1040507) (lf 1040507))) (node (node (lf 837756402512576650) (lf 9060614220) (lf 140752388227166) (lf 837756402512576650)) (node (lf 93696104703966975552176150) (lf 12483166266) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 193520556818464) (lf 1022421581366280248) (lf 193520556818464) (lf 193520556818464)) (node (lf 3227925) (lf 7231952420594004721684) (lf 3227925) (lf 3227925)))) (node (node (node (lf 172037) (lf 3490135) (lf 936845489851465754) (lf 172037)) (node (lf 1368103) (lf 1117019162029260902) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 963883576398102606) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389533805) (lf 6125039685380314759180) (lf 8389533805) (lf 8389533805))) (node (node (lf 11610988683) (lf 3506559) (lf 8560081973902582349860) (lf 11610988683)) (node (lf 97318390292645) (lf 136351119769646) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609439662223) (lf 1022398488803180558) (lf 122609439662223) (lf 122609439662223)) (node (lf 2040053) (lf 7305586271203111387150) (lf 2040053) (lf 2040053))) (node (node (lf 1237015) (lf 8926494774) (lf 1153024871048380472) (lf 1237015)) (node (lf 97318457376912) (lf 98963563479092) (lf 97318457376912) (lf 97318457376912)) (node (lf 9076798002144061571270) (lf 1022421579755667488) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14093884496544365527102) (lf 7231799298206673846292) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1220749) (lf 117656804786262) (lf 1220749) (lf 1220749)) (node (lf 136351858458776) (lf 14362001484) (lf 136351858458776) (lf 136351858458776)) (node (lf 1892455) (lf 1044938474623098940) (lf 1892455) (lf 1892455)) (node (lf 3244321) (lf 7969885233938512265236) (lf 3244321) (lf 3244321)))) (node (node (node (lf 139271) (lf 3490145) (lf 6789149504627947126816) (lf 139271)) (node (lf 1035920284480454790) (lf 102266124582956) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1646665) (lf 117655261102166) (lf 1646665) (lf 1646665)) (node (lf 7449927759) (lf 7231871351402665394188) (lf 7449927759) (lf 7449927759))) (node (node (lf 6420178585566483398790) (lf 10604306544) (lf 1153040262869221412) (lf 6420178585566483398790)) (node (lf 8707709974640019669132) (lf 1116988373153300526) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107619411) (lf 1022405086275698708) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 8560009904213916385294) (lf 16712130775) (lf 16712130775))) (node (node (lf 5972893719) (lf 14362001413) (lf 936856487249608764) (lf 5972893719)) (node (lf 29140480991253) (lf 737334) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711885015) (lf 124808529739812) (lf 16711885015) (lf 16711885015)) (node (lf 17249059064) (lf 6936696429023057936404) (lf 17249059064) (lf 17249059064))) (node (node (lf 122606218076311) (lf 8926396516) (lf 122606218076311) (lf 122606218076311)) (node (lf 9224227824150620029082) (lf 139651802185806) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66527500755045) (lf 1022439174492110918) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522863) (lf 6789122477532624715798) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1384581) (lf 3506539) (lf 936849888300695584) (lf 1384581)) (node (lf 12416524455) (lf 927836089560449068) (lf 12416524455) (lf 12416524455)) (node (lf 15638143177) (lf 136347764326490) (lf 15638143177) (lf 15638143177)) (node (lf 1657386792662138928) (lf 1153024868095590412) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10805715085) (lf 11678048302) (lf 1153025969352065062) (lf 10805715085)) (node (lf 105015240155303) (lf 113261777895476) (lf 105015240155303) (lf 105015240155303)) (node (lf 2007257) (lf 140754333892628) (lf 2007257) (lf 2007257)) (node (lf 141303956283609) (lf 936845489046159374) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14564139161) (lf 15436144742) (lf 1153040264614051902) (lf 14564139161)) (node (lf 134702591025317) (lf 126450683035702) (lf 134702591025317) (lf 134702591025317)) (node (lf 69825498701903) (lf 140752723427366) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260681) (lf 6936723450620822208532) (lf 3260681) (lf 3260681))) (node (node (lf 1297089471455625232) (lf 12483543098) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1564735) (lf 917600) (lf 1564735) (lf 1564735)) (node (lf 136355080093896) (lf 5460875833932270125068) (lf 136355080093896) (lf 136355080093896)) (node (lf 3359035) (lf 936845489583030294) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90119) (lf 3244349) (lf 936849887629606934) (lf 90119)) (node (lf 10805829785) (lf 1294432) (lf 10805829785) (lf 10805829785)) (node (lf 1432179320012849198) (lf 917604) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 136355079848104) (lf 7231763265011608305676) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 1384601) (lf 3457393) (lf 8560136014899087638560) (lf 1384601)) (node (lf 12416589993) (lf 94566322274348) (lf 12416589993) (lf 12416589993)) (node (lf 13893198019) (lf 139646433362016) (lf 13893198019) (lf 13893198019)) (node (lf 958515) (lf 936857583540027404) (lf 958515) (lf 958515))) (node (node (lf 14027202705) (lf 95666437914670) (lf 140751448358950) (lf 14027202705)) (node (lf 131403519221903) (lf 126455917625396) (lf 131403519221903) (lf 131403519221903)) (node (lf 1613973) (lf 1022418280549646358) (lf 1613973) (lf 1613973)) (node (lf 141303956185305) (lf 936849887092736014) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1270046982567772170) (lf 16644087928) (lf 1044949475913433156) (lf 1270046982567772170)) (node (lf 9002839869819446395028) (lf 126450683117622) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 140202699579599) (lf 114361021259824) (lf 140202699579599) (lf 140202699579599)) (node (lf 3260685) (lf 6936768486617095995412) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204359) (lf 3342663) (lf 8560262110191096102934) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 117658348388438) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624729795) (lf 117654455763020) (lf 13624729795) (lf 13624729795)) (node (lf 1958115) (lf 1153002877862707212) (lf 1958115) (lf 1958115))) (node (node (lf 13624254603) (lf 3391869) (lf 140751448309792) (lf 13624254603)) (node (lf 11745452171) (lf 1035923578652377134) (lf 11745452171) (lf 11745452171)) (node (lf 114912858300615) (lf 1022418279878557708) (lf 114912858300615) (lf 114912858300615)) (node (lf 1859795) (lf 936830095883141134) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 1144013270459334708) (lf 1153030368069730352) (lf 1220629)) (node (lf 62125695672361) (lf 963869283015376948) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441748119) (lf 1022425977399590938) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711436586065756268) (lf 140751448162318) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12684845205) (lf 113258623877198) (lf 12684845205) (lf 12684845205)) (node (lf 66524279136309) (lf 927843786141843514) (lf 66524279136309) (lf 66524279136309)) (node (lf 843875) (lf 1044959920468590648) (lf 843875) (lf 843875)) (node (lf 3211543) (lf 7010609506107596963860) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1351813) (lf 3342681) (lf 1153024869035114522) (lf 1351813)) (node (lf 56628540203047) (lf 783720896786710572) (lf 56628540203047) (lf 56628540203047)) (node (lf 127007083520195) (lf 113258019897422) (lf 127007083520195) (lf 127007083520195)) (node (lf 7315693613) (lf 7305631306099873546252) (lf 7315693613) (lf 7315693613))) (node (node (lf 9961593089371192508422) (lf 1294341) (lf 1153024869706203172) (lf 9961593089371192508422)) (node (lf 97318390243469) (lf 927837186790375470) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781587041621250719886) (lf 1022413881966198798) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8121147495) (lf 6493947546356924235790) (lf 8121147495) (lf 8121147495))) (node (node (lf 118208171548823) (lf 102263507779642) (lf 936857586492817464) (lf 118208171548823)) (node (lf 3557187603) (lf 98964368818228) (lf 3557187603) (lf 3557187603)) (node (lf 9076798001593970114710) (lf 1044959918857977888) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304358887615) (lf 1153003977911222292) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88521357615247) (lf 8926265434) (lf 88521357615247) (lf 88521357615247)) (node (lf 34638710399019) (lf 16643981388) (lf 34638710399019) (lf 34638710399019)) (node (lf 131407277777063) (lf 124808529952830) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260709) (lf 140751448211476) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598033) (lf 3359079) (lf 8560036935707285307424) (lf 598033)) (node (lf 3288670247) (lf 11543461932) (lf 3288670247) (lf 3288670247)) (node (lf 7047028805) (lf 117656066457686) (lf 7047028805) (lf 7047028805)) (node (lf 17114718439) (lf 7305703363693911605260) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187857) (lf 94566926286892) (lf 936845490656772134) (lf 1187857)) (node (lf 26941189349391) (lf 95665833902126) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728707) (lf 1022418280415428628) (lf 1728707) (lf 1728707)) (node (lf 2039929) (lf 1153011674090078222) (lf 2039929) (lf 2039929))) (node (node (lf 5972959257) (lf 1089626) (lf 999913479102775356) (lf 5972959257)) (node (lf 64324987297813) (lf 16643981366) (lf 64324987297813) (lf 64324987297813)) (node (lf 1117012018962432152) (lf 140754334023716) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3195139) (lf 7969714097152671875092) (lf 3195139) (lf 3195139))) (node (node (lf 122606218043535) (lf 1117019159478976519) (lf 122606218043535) (lf 122606218043535)) (node (lf 33539064504365) (lf 14362214486) (lf 33539064504365) (lf 33539064504365)) (node (lf 66528037642341) (lf 124809469624414) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309873) (lf 8560009908611962896406) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 155659) (lf 3309887) (lf 8560136009401529499670) (lf 155659)) (node (lf 2617548835) (lf 16644292728) (lf 2617548835) (lf 2617548835)) (node (lf 140200551866527) (lf 15435956326) (lf 140200551866527) (lf 140200551866527)) (node (lf 892971) (lf 5534689831825006821388) (lf 892971) (lf 892971))) (node (node (lf 1138699) (lf 3391859) (lf 1153025968949411872) (lf 1138699)) (node (lf 1400875) (lf 98967723868206) (lf 1400875) (lf 1400875)) (node (lf 1495254455082893380) (lf 1117019159747559526) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 2023669) (lf 999913475881549836) (lf 2023669) (lf 2023669))) (node (node (lf 1812111379) (lf 1116988374160179246) (lf 1153049059096592422) (lf 1812111379)) (node (lf 105015105872015) (lf 139650057355316) (lf 105015105872015) (lf 105015105872015)) (node (lf 1761367) (lf 124808529625110) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812360920) (lf 8560136005003482988558) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10671579283) (lf 1015815) (lf 1044949476047650886) (lf 10671579283)) (node (lf 31339772796951) (lf 12482871354) (lf 31339772796951) (lf 31339772796951)) (node (lf 139652943757518) (lf 1022439173015715888) (lf 139652943757518) (lf 139652943757518)) (node (lf 3211535) (lf 936845489448812564) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335435) (lf 3490125) (lf 6125039693076896153626) (lf 1335435)) (node (lf 99517413499043) (lf 10604118106) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953832472922519257092) (lf 7516930124) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1859787) (lf 7231799293808627335180) (lf 1859787) (lf 1859787))) (node (node (lf 11476885643) (lf 3506557) (lf 1153043561135718432) (lf 11476885643)) (node (lf 1417261) (lf 113261375242286) (lf 1417261) (lf 1417261)) (node (lf 114912858267791) (lf 1022425976460066828) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007157) (lf 1153002877996924942) (lf 2007157) (lf 2007157))) (node (node (lf 1243022085866012676) (lf 8926101558) (lf 140751448440880) (lf 1243022085866012676)) (node (lf 11216124826914660876304) (lf 98962489688116) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 119311441649815) (lf 140752723329050) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088513050675347516) (lf 5682272796012252938260) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1548443) (lf 113258758275150) (lf 1548443) (lf 1548443)) (node (lf 94300641405253634983526424) (lf 102262903619642) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1859747) (lf 140754334187576) (lf 1859747) (lf 1859747)) (node (lf 3326231) (lf 936853186030321684) (lf 3326231) (lf 3326231)))) (node (node (node (lf 188423) (lf 3473755) (lf 140751448260634) (lf 188423)) (node (lf 88859811120685952419553286) (lf 9371729710346070769708) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 127008023044291) (lf 1144027563506270286) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941676) (lf 8560009903114404757516) (lf 1941676) (lf 1941676))) (node (node (lf 96217938927759) (lf 10604290124) (lf 1153029267752779812) (lf 96217938927759)) (node (lf 130304007577741) (lf 927837188266770478) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027440328) (lf 1022425976594284558) (lf 14027440328) (lf 14027440328)) (node (lf 8523800663) (lf 6125039686479826386958) (lf 8523800663) (lf 8523800663))) (node (node (lf 963853893275631750) (lf 622597) (lf 1044949475108126776) (lf 963853893275631750)) (node (lf 12148170899) (lf 9371981916323250487348) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769417) (lf 1022413883442593828) (lf 66526963769417) (lf 66526963769417)) (node (lf 9445881521099734106334) (lf 936833394820726804) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 105014166282391) (lf 8926494810) (lf 105014166282391) (lf 105014166282391)) (node (lf 94905178124558541550665770) (lf 13825163342) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076870068535266394310) (lf 124808530001988) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227943) (lf 1153043560330412052) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79791760605869320014184452) (lf 3506535) (lf 7305703374689027883040) (lf 79791760605869320014184452)) (node (lf 3825541157) (lf 11543642156) (lf 3825541157) (lf 3825541157)) (node (lf 14564270279) (lf 1144031961552912470) (lf 14564270279) (lf 14564270279)) (node (lf 17114718383) (lf 1153018271025725452) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214731789) (lf 1144008872278605868) (lf 936849888703348774) (lf 2214731789)) (node (lf 34637770743823) (lf 963869282075590708) (lf 34637770743823) (lf 34637770743823)) (node (lf 1777875) (lf 1022425976996937748) (lf 1777875) (lf 1777875)) (node (lf 13872496543863466033208) (lf 936839991487938574) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12416393367) (lf 1089632) (lf 1153043563014766652) (lf 12416393367)) (node (lf 103916265447603) (lf 136347495530550) (lf 103916265447603) (lf 103916265447603)) (node (lf 12765696389844702937114) (lf 1022421580158320678) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3416479) (lf 6789140490831622602772) (lf 3416479) (lf 3416479))) (node (node (lf 8191075032088930599054) (lf 11544018988) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1423171021246464044) (lf 786522) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 66527500738601) (lf 17181573243) (lf 66527500738601) (lf 66527500738601)) (node (lf 3473719) (lf 7305658333195195957270) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 548883) (lf 3195205) (lf 7305793441184017317910) (lf 548883)) (node (lf 11476983971) (lf 113260301598798) (lf 11476983971) (lf 11476983971)) (node (lf 139650796044446) (lf 16643981424) (lf 139650796044446) (lf 139650796044446)) (node (lf 811083) (lf 6124985642184786214924) (lf 811083) (lf 811083))) (node (node (lf 5033271307) (lf 3252619) (lf 1153029267484344352) (lf 5033271307)) (node (lf 3154468899) (lf 810743597149618222) (lf 3154468899) (lf 3154468899)) (node (lf 1495254455082844172) (lf 1022395190134030348) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 2007219) (lf 1153049057351761932) (lf 2007219) (lf 2007219))) (node (node (lf 10134659219) (lf 12080021511) (lf 8560118009296671146032) (lf 10134659219)) (node (lf 8781442908838841073806) (lf 98962758008884) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232775720983) (lf 140752723296278) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445854497302006923448) (lf 1153025967741452302) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12550627467) (lf 17046683655) (lf 999917878491463768) (lf 12550627467)) (node (lf 34638307581975) (lf 12483035194) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690018337) (lf 140749300523056) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326223) (lf 1153018271562596372) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597603) (lf 3457359) (lf 1153009475872096282) (lf 1597603)) (node (lf 810740302977712260) (lf 139648580960352) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1630279) (lf 139646433361996) (lf 1630279) (lf 1630279)) (node (lf 9224444023323630321834) (lf 936833394283855884) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9887652990688889487364) (lf 3408255) (lf 6789194542823244169252) (lf 9887652990688889487364)) (node (lf 33538393350157) (lf 11677761582) (lf 33538393350157) (lf 33538393350157)) (node (lf 122609439695047) (lf 1044959917515800588) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389566565) (lf 6789077437138304417806) (lf 8389566565) (lf 8389566565))) (node (node (lf 12147925139) (lf 8926396470) (lf 1153049059767681072) (lf 12147925139)) (node (lf 97318457409704) (lf 98964368736308) (lf 97318457409704) (lf 97318457409704)) (node (lf 122609976533143) (lf 1022413883174158368) (lf 122609976533143) (lf 122609976533143)) (node (lf 14093884496544902529118) (lf 6493929535256949604372) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1319053) (lf 117656804606038) (lf 1319053) (lf 1319053)) (node (lf 136901614280857) (lf 1035930175722520634) (lf 136901614280857) (lf 136901614280857)) (node (lf 107598678076773038304280644) (lf 124808529936444) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277083) (lf 7969876226739257507860) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1237127) (lf 3375457) (lf 936838893184253984) (lf 1237127)) (node (lf 127005338427555) (lf 837764092583657516) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466154191170060422) (lf 9150621001731984375886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211023) (lf 8560027917512914272268) (lf 7584211023) (lf 7584211023))) (node (node (lf 113810124955787) (lf 10604290144) (lf 999913477492162596) (lf 113810124955787)) (node (lf 8707709976289488486564) (lf 963865986091106350) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912791167120) (lf 1044959917650018318) (lf 114912791167120) (lf 114912791167120)) (node (lf 7986667575) (lf 7305631307199385174030) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910037) (lf 13825064965) (lf 1153049060304551992) (lf 1677910037)) (node (lf 1482805) (lf 622646) (lf 1482805) (lf 1482805)) (node (lf 103972048137830297584074776) (lf 1022424878559035428) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 9408965512754617893054) (lf 6125039689778361270292) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 122608365609119) (lf 139647037456480) (lf 122608365609119) (lf 122608365609119)) (node (lf 103916399648923) (lf 13825343566) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076870067985174806694) (lf 140752723673156) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408175) (lf 1153006177068728342) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1646727) (lf 3359083) (lf 1153018272367902752) (lf 1646727)) (node (lf 7046897705) (lf 1116987273641558060) (lf 7046897705) (lf 7046897705)) (node (lf 15638012101) (lf 139646433230938) (lf 15638012101) (lf 15638012101)) (node (lf 1657386792662171752) (lf 1153022669072302092) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10805715087) (lf 11677319173) (lf 1153024869840420902) (lf 10805715087)) (node (lf 97318524510375) (lf 102266661453876) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728661) (lf 1044959918052671508) (lf 1728661) (lf 1728661)) (node (lf 136905775456473) (lf 6936768483318561112078) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14563877013) (lf 1106020) (lf 1153030369009254462) (lf 14563877013)) (node (lf 103916265447589) (lf 117654187327542) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825498701915) (lf 124808529756198) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178761) (lf 8560027921910960783380) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140077751713934) (lf 12080889908) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685107373) (lf 1015898) (lf 12685107373) (lf 12685107373)) (node (lf 108807751488355205353373736) (lf 140754334498910) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3227961) (lf 6789194535126662774806) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 972891878788366358) (lf 1204357)) (node (lf 1351717) (lf 1144027565653999694) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 139654620758136) (lf 4765294659) (lf 4765294659)) (node (lf 1941731) (lf 7305577262904345001996) (lf 1941731) (lf 1941731))) (node (node (lf 5033385995) (lf 3449251) (lf 1153030366995988512) (lf 5033385995)) (node (lf 12550774955) (lf 927837185984872494) (lf 12550774955) (lf 12550774955)) (node (lf 12322848423038629232654) (lf 1022405085738827788) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 2023603) (lf 6493920524759159963662) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 1035926879402246196) (lf 1153025970023153712) (lf 14161207443)) (node (lf 1450033) (lf 927840486801653812) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 1022413882771505178) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007707) (lf 8560181040999756775438) (lf 1007707) (lf 1007707))) (node (node (lf 10805797013) (lf 8926494796) (lf 140753059315816) (lf 10805797013)) (node (lf 93696104730988573316399126) (lf 136351925076026) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1585320401457315872) (lf 1022424879901212728) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277077) (lf 936849887495389204) (lf 3277077) (lf 3277077)))) (node (node (node (lf 303109) (lf 3178841) (lf 1153018271965249562) (lf 303109)) (node (lf 30239724216359) (lf 126454441410662) (lf 30239724216359) (lf 30239724216359)) (node (lf 98530627489893313900199942) (lf 963883576666538062) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584194637) (lf 6493974566855176880140) (lf 7584194637) (lf 7584194637))) (node (node (lf 11611021453) (lf 3539327) (lf 1153018272636338212) (lf 11611021453)) (node (lf 103915728511147) (lf 11677958190) (lf 103915728511147) (lf 103915728511147)) (node (lf 131405532684431) (lf 1022399588314824718) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712114357) (lf 936831195394785294) (lf 16712114357) (lf 16712114357))) (node (node (lf 10256632912558071889926) (lf 12482723845) (lf 936853188446240824) (lf 10256632912558071889926)) (node (lf 97318323159184) (lf 1144013269855109172) (lf 97318323159184) (lf 97318323159184)) (node (lf 8191327264458147414166) (lf 1022424878290599968) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 115457101795695841518534718) (lf 7305586274501646270484) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1548437) (lf 1117010364258517078) (lf 1548437) (lf 1548437)) (node (lf 1116994424494424216) (lf 737356) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 57731273252903) (lf 1044959920737026108) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277089) (lf 1153030366190682132) (lf 3277089) (lf 3277089)))) (node (node (node (lf 204807) (lf 3514795) (lf 7231871362397781671968) (lf 204807)) (node (lf 1035923583082487942) (lf 9371783753541599313964) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 4899528773) (lf 1117010363385856086) (lf 4899528773) (lf 4899528773)) (node (lf 7449927727) (lf 936839991353720844) (lf 7449927727) (lf 7449927727))) (node (node (lf 7600770206283894702214) (lf 136350046134392) (lf 1153043561404153892) (lf 7600770206283894702214)) (node (lf 8707709976289488437388) (lf 95665833852974) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839151123) (lf 1130491477332590612) (lf 5839151123) (lf 5839151123)) (node (lf 17114783975) (lf 1153009475066789902) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214797333) (lf 14362386518) (lf 1153029269363392572) (lf 2214797333)) (node (lf 33538930286629) (lf 786486) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564384921) (lf 1022435873675477028) (lf 14564384921) (lf 14564384921)) (node (lf 2105598) (lf 7010483405318030360596) (lf 2105598) (lf 2105598))) (node (node (lf 105014032031887) (lf 136348368306276) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227824150619963546) (lf 14362034262) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 57731273498697) (lf 1044959921408114758) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178801) (lf 7231844335302459260950) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1646725) (lf 3285391) (lf 8560118000500578123808) (lf 1646725)) (node (lf 15637749927) (lf 963864886579478572) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 139646433460314) (lf 1663051) (lf 1663051)) (node (lf 1657386792527921200) (lf 936853185493450764) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 11879456909) (lf 95666437718062) (lf 936856485773213734) (lf 11879456909)) (node (lf 97318524477583) (lf 117659824472116) (lf 97318524477583) (lf 97318524477583)) (node (lf 1777813) (lf 1022401787874983958) (lf 1777813) (lf 1777813)) (node (lf 141303956283577) (lf 7969786151448175050766) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 7969822190145161576596) (lf 917509) (lf 1153049060707205182) (lf 7969822190145161576596)) (node (lf 103915996881045) (lf 7516930102) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232909938767) (lf 1022418282294476848) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293449) (lf 936839991890591764) (lf 3293449) (lf 3293449))) (node (node (lf 158336117121048) (lf 1294412) (lf 158336117121048) (lf 158336117121048)) (node (lf 34638576148527) (lf 16643981408) (lf 34638576148527) (lf 34638576148527)) (node (lf 136355080093864) (lf 5534662810227242549260) (lf 136355080093864) (lf 136355080093864)) (node (lf 3391803) (lf 7969786155846221561878) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155655) (lf 3277117) (lf 8560117995003019984918) (lf 155655)) (node (lf 10805829777) (lf 1294436) (lf 10805829777) (lf 10805829777)) (node (lf 1432213954964701230) (lf 16643981412) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 909421) (lf 936826797213990924) (lf 909421) (lf 909421))) (node (node (lf 1646745) (lf 3482023) (lf 1153024869437767712) (lf 1646745)) (node (lf 15637815465) (lf 1035922480617537580) (lf 15637815465) (lf 15637815465)) (node (lf 13893197963) (lf 1117019159478976612) (lf 13893197963) (lf 13893197963)) (node (lf 974931) (lf 8560181039900245147660) (lf 974931) (lf 974931))) (node (node (lf 7674638256168252850316) (lf 1035923580867362862) (lf 8560262118987189125158) (lf 7674638256168252850316)) (node (lf 105015105904807) (lf 12080513076) (lf 105015105904807) (lf 105015105904807)) (node (lf 2007189) (lf 1022420479572934678) (lf 2007189) (lf 2007189)) (node (lf 141303956185273) (lf 8560117990604973473806) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1270064574753816586) (lf 16643981319) (lf 140751448604740) (lf 1270064574753816586)) (node (lf 9002857884217955877012) (lf 136347495727158) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976598687) (lf 124808529838128) (lf 122609976598687) (lf 122609976598687)) (node (lf 3293453) (lf 7010555462912068419604) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335431) (lf 3375437) (lf 1153040261929697302) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 1144031963700510806) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161600707) (lf 1117010363385823308) (lf 14161600707) (lf 14161600707)) (node (lf 2056431) (lf 5903633720499123699724) (lf 2056431) (lf 2056431))) (node (node (lf 10403045515) (lf 3416479) (lf 8560262115688654241824) (lf 10403045515)) (node (lf 12550758563) (lf 95665833558062) (lf 12550758563) (lf 12550758563)) (node (lf 122609573945547) (lf 1022420478901846028) (lf 122609573945547) (lf 122609573945547)) (node (lf 1859763) (lf 7969660050658608447502) (lf 1859763) (lf 1859763))) (node (node (lf 10182836929063844724740) (lf 102263507337270) (lf 972891880533196848) (lf 10182836929063844724740)) (node (lf 62125695672337) (lf 963869283820683316) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610110881991) (lf 124808529657882) (lf 122610110881991) (lf 122610110881991)) (node (lf 14020088513050675347516) (lf 1153040261392826382) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1269909) (lf 113258623926350) (lf 1269909) (lf 1269909)) (node (lf 66524279136281) (lf 963872583160873018) (lf 66524279136281) (lf 66524279136281)) (node (lf 811075) (lf 1130531062167699512) (lf 811075) (lf 811075)) (node (lf 3227927) (lf 936852086518677524) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1613957) (lf 3359067) (lf 8560145018799807512602) (lf 1613957)) (node (lf 88858040197222780681601030) (lf 6862972516317008347180) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023060679) (lf 1144027563506221134) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389501005) (lf 936836692818788364) (lf 8389501005) (lf 8389501005))) (node (node (lf 81605370723237347941498886) (lf 1294469) (lf 936853187104063524) (lf 81605370723237347941498886)) (node (lf 130304007577765) (lf 927837187193028654) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125297806) (lf 1022418280012775438) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121147479) (lf 936833394418073614) (lf 8121147479) (lf 8121147479))) (node (node (lf 118208171532435) (lf 1116994971095728186) (lf 1153030368606601272) (lf 118208171532435)) (node (lf 3959873587) (lf 1144013269855141940) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 140752723378208) (lf 1777753) (lf 1777753)) (node (lf 141304358756543) (lf 5903651739295679725588) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 105014166282395) (lf 9060483162) (lf 105014166282395) (lf 105014166282395)) (node (lf 34638710399003) (lf 1015884) (lf 34638710399003) (lf 34638710399003)) (node (lf 128108608413863) (lf 1044959920871243838) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309861) (lf 8560262109091584475156) (lf 3309861) (lf 3309861)))) (node (node (node (lf 335897) (lf 3408231) (lf 1153012774809681952) (lf 335897)) (node (lf 3825541159) (lf 11543511084) (lf 3825541159) (lf 3825541159)) (node (lf 7047159881) (lf 1144031961552781398) (lf 7047159881) (lf 7047159881)) (node (lf 16040911055) (lf 936845488911941644) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140973581) (lf 94566926385196) (lf 7969786164642314584102) (lf 1140973581)) (node (lf 34637904994343) (lf 1035923580129165358) (lf 34637904994343) (lf 34637904994343)) (node (lf 1728659) (lf 1022420479438716948) (lf 1728659) (lf 1728659)) (node (lf 66527500640313) (lf 6494001589552452780046) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5973155865) (lf 737287) (lf 1044949475376562236) (lf 5973155865)) (node (lf 93091568025198314593337380) (lf 1015862) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232909905947) (lf 1022413883576811558) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227907) (lf 8560009907512451268628) (lf 3227907) (lf 3227907))) (node (node (lf 122608365592727) (lf 8926494832) (lf 122608365592727) (lf 122608365592727)) (node (lf 68723570860085) (lf 136353804124246) (lf 68723570860085) (lf 68723570860085)) (node (lf 62129454227529) (lf 127558584238184) (lf 62129454227529) (lf 62129454227529)) (node (lf 3424565) (lf 1153009475603660822) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286731) (lf 3350935) (lf 1153024868766679062) (lf 286731)) (node (lf 11208532131) (lf 1294460) (lf 11208532131) (lf 11208532131)) (node (lf 140200551768223) (lf 136354877866086) (lf 140200551768223) (lf 140200551768223)) (node (lf 909411) (lf 5682263784414951669772) (lf 909411) (lf 909411))) (node (node (lf 1006739467) (lf 3424627) (lf 7305793446681575456800) (lf 1006739467)) (node (lf 3154485291) (lf 7600869301964008489006) (lf 3154485291) (lf 3154485291)) (node (lf 1495237412451287052) (lf 1144050653250650224) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056437) (lf 1044949472155336716) (lf 2056437) (lf 2056437))) (node (node (lf 1812127763) (lf 98965106638900) (lf 6936804530807277813808) (lf 1812127763)) (node (lf 131403384938639) (lf 963869282075770932) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106587207) (lf 1022435872735952918) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854497302812360888) (lf 1153024868229808142) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10671579275) (lf 1106044) (lf 140751448621126) (lf 10671579275)) (node (lf 34638441930791) (lf 113262180548666) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609909481630) (lf 1044959919931719728) (lf 122609909481630) (lf 122609909481630)) (node (lf 3244303) (lf 7969786154746709934100) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597579) (lf 3359055) (lf 6789122479731647971354) (lf 1597579)) (node (lf 99517413531813) (lf 10604216410) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953940559313576148996) (lf 136347495645260) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1859755) (lf 936831195260567564) (lf 1859755) (lf 1859755))) (node (node (lf 13624369291) (lf 3539325) (lf 1153049058693939232) (lf 13624369291)) (node (lf 26941055131661) (lf 117659421818926) (lf 26941055131661) (lf 26941055131661)) (node (lf 131406606508239) (lf 124808529543180) (lf 131406606508239) (lf 131406606508239)) (node (lf 8389599349) (lf 5682272792713718054926) (lf 8389599349) (lf 8389599349))) (node (node (lf 1243022086067363844) (lf 117653515976709) (lf 8560262124484747264048) (lf 1243022086067363844)) (node (lf 97318524526761) (lf 98962758123572) (lf 97318524526761) (lf 97318524526761)) (node (lf 135804250415255) (lf 140754333941786) (lf 135804250415255) (lf 135804250415255)) (node (lf 2089087) (lf 5903633724897170210836) (lf 2089087) (lf 2089087))) (node (node (lf 12684894357) (lf 1117005966212005966) (lf 12684894357) (lf 12684894357)) (node (lf 11511308765289750265880) (lf 1144016568389943354) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 59930430971973) (lf 1022421581634715708) (lf 59930430971973) (lf 59930430971973)) (node (lf 3162395) (lf 8560145015501272629268) (lf 3162395) (lf 3162395)))) (node (node (node (lf 319495) (lf 3490139) (lf 1153049058291286042) (lf 319495)) (node (lf 96218610196643) (lf 98967589650476) (lf 96218610196643) (lf 96218610196643)) (node (lf 127008023109831) (lf 1035941170838798414) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 1153009474932572172) (lf 1957999) (lf 1957999))) (node (node (lf 113810124972175) (lf 113260301951054) (lf 936857585150640164) (lf 113810124972175)) (node (lf 103915460010125) (lf 927837189072076846) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912791167120) (lf 114358739558414) (lf 114912791167120) (lf 114912791167120)) (node (lf 8523800631) (lf 6493974567954688507918) (lf 8523800631) (lf 8523800631))) (node (node (lf 963857191877664902) (lf 1089612) (lf 140751448506424) (lf 963857191877664902)) (node (lf 12550824099) (lf 98964368916532) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769369) (lf 1022418281489170468) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445881521099734106302) (lf 8559982885914686996500) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 122606352326807) (lf 139647037456474) (lf 122606352326807) (lf 122606352326807)) (node (lf 94905178124557991190806554) (lf 13825212494) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076870068535266394278) (lf 1022435875822960708) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260711) (lf 1153049057888632852) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1187975) (lf 3539303) (lf 936845490254118944) (lf 1187975)) (node (lf 7046766629) (lf 136350985551916) (lf 7046766629) (lf 7046766629)) (node (lf 15638012103) (lf 6711672922) (lf 15638012103) (lf 15638012103)) (node (lf 16040714415) (lf 7231952416195958210572) (lf 16040714415) (lf 16040714415))) (node (node (lf 3288473613) (lf 1144008872412823596) (lf 8560118003799113007142) (lf 3288473613)) (node (lf 34637770711055) (lf 98962086740020) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564352197) (lf 124808529608724) (lf 14564352197) (lf 14564352197)) (node (lf 141303956300009) (lf 8560036925811680657422) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14563877015) (lf 786439) (lf 1153049060572987452) (lf 14563877015)) (node (lf 101716973740197) (lf 113255738097718) (lf 101716973740197) (lf 101716973740197)) (node (lf 1826911) (lf 1022424878693253158) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 7231862348601457147924) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140627843104918) (lf 11678236718) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1423205656064114732) (lf 819290) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 66528037642313) (lf 17181925584) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522871) (lf 936839992024809494) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548899) (lf 3260741) (lf 936856484699471894) (lf 548899)) (node (lf 12013854883) (lf 113260301647950) (lf 12013854883) (lf 12013854883)) (node (lf 1144019321196232862) (lf 1015920) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 614443) (lf 6493920523659648335884) (lf 614443) (lf 614443))) (node (node (lf 1812062219) (lf 3375481) (lf 936857584882204704) (lf 1812062219)) (node (lf 3959808043) (lf 8486313017503677579310) (lf 3959808043) (lf 3959808043)) (node (lf 1695823) (lf 1022398488668962828) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 5534689832924518449166) (lf 2056439) (lf 2056439))) (node (node (lf 10403094675) (lf 98965106819124) (lf 1153022671488221232) (lf 10403094675)) (node (lf 8781505959783715651726) (lf 98963563315252) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48934106488855) (lf 1022405086678351898) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445854496202495295672) (lf 936856484162600974) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 102815008776339) (lf 17046757502) (lf 1044953874765250648) (lf 102815008776339)) (node (lf 93696104730989123407855654) (lf 12483067962) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 193520556818520) (lf 140754334122032) (lf 193520556818520) (lf 193520556818520)) (node (lf 3178773) (lf 6936804515414115024916) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3490127) (lf 1153011674895384602) (lf 7158066364012550996100)) (node (lf 810742502000967812) (lf 126454441230436) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 47834058006599) (lf 136347764326476) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941613) (lf 8559982881516640485388) (lf 1941613) (lf 1941613))) (node (node (lf 9887797105876965343236) (lf 3441023) (lf 6936768495413189017636) (lf 9887797105876965343236)) (node (lf 33538124849165) (lf 126455514972206) (lf 33538124849165) (lf 33538124849165)) (node (lf 113813078204559) (lf 140752723214348) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389566517) (lf 6936651389728249266190) (lf 8389566517) (lf 8389566517))) (node (node (lf 1253525) (lf 136348368306230) (lf 936852088934596664) (lf 1253525)) (node (lf 797232803100295312) (lf 1144013269855060020) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 135804653068439) (lf 1022418281220735008) (lf 135804653068439) (lf 135804653068439)) (node (lf 14093884496544902529086) (lf 6789077440436839301140) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1548449) (lf 117656670437462) (lf 1548449) (lf 1548449)) (node (lf 101716906541208) (lf 1144016568390123578) (lf 101716906541208) (lf 101716906541208)) (node (lf 107598678076773038304280612) (lf 1022435875286089788) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178785) (lf 1153029266679037972) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1368199) (lf 3408225) (lf 8560027928508030550048) (lf 1368199)) (node (lf 783718705347707014) (lf 11543167020) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8486466157489772093574) (lf 117654187360342) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7584210991) (lf 1153011673955860492) (lf 7584210991) (lf 7584210991))) (node (node (lf 113811198697611) (lf 126454441500774) (lf 1044949473765949476) (lf 113811198697611)) (node (lf 8707655931444491223180) (lf 95663954804782) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027391120) (lf 140752723230734) (lf 14027391120) (lf 14027391120)) (node (lf 17114800375) (lf 936836692953006094) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214797335) (lf 13825515598) (lf 936853188714676284) (lf 2214797335)) (node (lf 31339638579237) (lf 13825065014) (lf 31339638579237) (lf 31339638579237)) (node (lf 12691900407449987383320) (lf 1022425978070679588) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 17249059064) (lf 6493974571253223391252) (lf 17249059064) (lf 17249059064))) (node (node (lf 87421577519247) (lf 126452763508836) (lf 87421577519247) (lf 87421577519247)) (node (lf 105015911276699) (lf 136353267253326) (lf 105015911276699) (lf 105015911276699)) (node (lf 1908841) (lf 124808530018374) (lf 1908841) (lf 1908841)) (node (lf 3440943) (lf 6125039690877872898070) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1187973) (lf 3391851) (lf 7010591498306157215776) (lf 1187973)) (node (lf 11342766245) (lf 94566322110508) (lf 11342766245) (lf 11342766245)) (node (lf 14564335817) (lf 126450683117658) (lf 14564335817) (lf 14564335817)) (node (lf 13577312605488510992432) (lf 936852085981806604) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879456911) (lf 11678031918) (lf 936853187238281254) (lf 11879456911)) (node (lf 105015240155307) (lf 837768494254080052) (lf 105015240155307) (lf 105015240155307)) (node (lf 14161584277) (lf 1130531059751780372) (lf 14161584277) (lf 14161584277)) (node (lf 136905775456441) (lf 7231916388498450808846) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416458905) (lf 15435874309) (lf 1044949475510779966) (lf 12416458905)) (node (lf 103916265447573) (lf 1035945568885194806) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332690001999) (lf 1022439172344627238) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211529) (lf 1153011674492731412) (lf 3211529) (lf 3211529))) (node (node (lf 1318945) (lf 1294390) (lf 1318945) (lf 1318945)) (node (lf 12685058221) (lf 17046683738) (lf 12685058221) (lf 12685058221)) (node (lf 136904835915977) (lf 140753059471464) (lf 136904835915977) (lf 136904835915977)) (node (lf 3277113) (lf 6936768487716607623190) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 999913476552638486) (lf 1335429)) (node (lf 29140078338083) (lf 117658348109910) (lf 29140078338083) (lf 29140078338083)) (node (lf 5033746499) (lf 17046683772) (lf 5033746499) (lf 5033746499)) (node (lf 2056429) (lf 936830095748923404) (lf 2056429) (lf 2056429))) (node (node (lf 9597722763) (lf 3187075) (lf 972891879459455008) (lf 9597722763)) (node (lf 11611234443) (lf 963865983540707374) (lf 11611234443) (lf 11611234443)) (node (lf 12322920480632667160590) (lf 1022407284762116108) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2056419) (lf 6789068429939049660430) (lf 2056419) (lf 2056419))) (node (node (lf 12013756563) (lf 1116991671687872519) (lf 936856486444302384) (lf 12013756563)) (node (lf 62125695688749) (lf 927840487606960180) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038939215151174) (lf 1022420479841370138) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007675) (lf 1153030365788028942) (lf 1007675) (lf 1007675))) (node (node (lf 10805797005) (lf 139647037456460) (lf 1153049062452035672) (lf 10805797005)) (node (lf 1515577) (lf 12483264570) (lf 1515577) (lf 1515577)) (node (lf 193520556769312) (lf 1022425979412856888) (lf 193520556769312) (lf 193520556769312)) (node (lf 3293461) (lf 7969822183543728963604) (lf 3293461) (lf 3293461)))) (node (node (node (lf 565253) (lf 3211609) (lf 936849887898042394) (lf 565253)) (node (lf 56628003282983) (lf 10604216432) (lf 56628003282983) (lf 56628003282983)) (node (lf 98531217785703672605851654) (lf 963883578277150798) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194605) (lf 6789122472035066576908) (lf 7584194605) (lf 7584194605))) (node (node (lf 774698310208405636) (lf 94568603549701) (lf 936849888569131044) (lf 774698310208405636)) (node (lf 97318390292621) (lf 139649654702126) (lf 97318390292621) (lf 97318390292621)) (node (lf 131406606491791) (lf 1022405085873045518) (lf 131406606491791) (lf 131406606491791)) (node (lf 2007221) (lf 8559964868217642598414) (lf 2007221) (lf 2007221))) (node (node (lf 10256777027746147745798) (lf 12483338298) (lf 8560145035292481929272) (lf 10256777027746147745798)) (node (lf 1466419) (lf 1035926877187637300) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 1022425977802244128) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304358953183) (lf 936831195797438484) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1548429) (lf 117656670666838) (lf 1548429) (lf 1548429)) (node (lf 136351858360472) (lf 786508) (lf 136351858360472) (lf 136351858360472)) (node (lf 108203214782563847118798918) (lf 140752723607612) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178789) (lf 972891878654148628) (lf 3178789) (lf 3178789)))) (node (node (node (lf 598023) (lf 3391845) (lf 7305658338692754096160) (lf 598023)) (node (lf 1035923583015338118) (lf 11543347244) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973286983) (lf 117656066408534) (lf 5973286983) (lf 5973286983)) (node (lf 8523735119) (lf 8560036924712169029644) (lf 8523735119) (lf 8523735119))) (node (node (lf 7600842263877932630150) (lf 11543814188) (lf 1153049058962374692) (lf 7600842263877932630150)) (node (lf 1433647) (lf 95664223289390) (lf 1433647) (lf 1433647)) (node (lf 6107586627) (lf 1022407285298987028) (lf 6107586627) (lf 6107586627)) (node (lf 17114783959) (lf 6493992582353198022670) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825410069) (lf 14362001415) (lf 936857586761252924) (lf 3825410069)) (node (lf 33538930286613) (lf 819254) (lf 33538930286613) (lf 33538930286613)) (node (lf 136903762043033) (lf 1022439172210409508) (lf 136903762043033) (lf 136903762043033)) (node (lf 17249059064) (lf 7231844334202947633172) (lf 17249059064) (lf 17249059064))) (node (node (lf 122606218076303) (lf 136347495727111) (lf 122606218076303) (lf 122606218076303)) (node (lf 9224218816401005428890) (lf 14362083414) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66528037642343) (lf 140752723689542) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211569) (lf 7305631311597431685142) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1253521) (lf 3375473) (lf 1153022670414479392) (lf 1253521)) (node (lf 11879653541) (lf 94565516918828) (lf 11879653541) (lf 11879653541)) (node (lf 5302231115) (lf 126450683117664) (lf 5302231115) (lf 5302231115)) (node (lf 974965) (lf 936856484028383244) (lf 974965) (lf 974965))) (node (node (lf 14026940557) (lf 927837189810274350) (lf 1153030367398641702) (lf 14026940557)) (node (lf 131403519221927) (lf 12080332852) (lf 131403519221927) (lf 131403519221927)) (node (lf 16443449541) (lf 1022405086409916438) (lf 16443449541) (lf 16443449541)) (node (lf 136905641238745) (lf 8560081961807954444302) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1269787) (lf 1089648) (lf 936857587298123844) (lf 1269787)) (node (lf 6936804533563976614036) (lf 8322236470) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 69825364451415) (lf 1022420481317765168) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326217) (lf 8560036929110215540756) (lf 3326217) (lf 3326217))) (node (node (lf 158336117121040) (lf 13825720398) (lf 158336117121040) (lf 158336117121040)) (node (lf 69823216705591) (lf 1015904) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108541313192) (lf 5903597691702104670220) (lf 128108541313192) (lf 128108541313192)) (node (lf 3440955) (lf 8560081966206000955414) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p35939 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b3e2ad853a90c7221c4314d659b2e35941598cb8a4af15d492b478b8096227c3c580c48ef322543bc806ca54b01b49528224a59b1ad432085a3070a0e0c10e83e30b6e1c9c965c861113a22a2964c08f00960314963c78b113e4b163db9202a58705b404552b185f609622aac20125621552960c83d0f47227c3d152ab82ee4aaa446c8a7111a1a2a4d1c51713454afe95f8a5b07ce293a95fc3e907d62bd23bdc77b00d94af6174851712011e66450879898cf01b405a8c61a55e1dda62bc7bb040531363f288530f253106085813e987730ec2b885730aea310261dcc3b189a15f46334c3b8afe160461d4c439886160c62b4c4798c215dc6234c398af215ec61c478182de05220c5c18b0f014aee45b87eb913a1faa95cc6b9111f2274447868a9083225442052b78f6e4ad644f878aa56707ec958c841112a1eea954d2a9173d4abe4508780a55b05e4955c10101154aa61ff8b66a54f040c0454c3d8afe160461e52a58f821dda3bdc77b025221f43ce52a38aae482e036920b10851f0e44a87c2a54303e4045529f837e0b5a94ec17b01154a6e0818209010e135294cc19123570fd48d552558e4219b492a51c38e421b74332874e90b71c7c1ff885a908f166c8e18846a52f04041045273a4e61d3a41cc89d107121de8c385b121b1186632a861910ee126a41bc85d106d4a56082808a9007204440152938fda21ae443886aa44f18649138800a44b1c7c1ff9224a523471c451528f89b615c42b4528d81120cf2945c8a710ad4a26451882f916620ba916c5a52459196636586590e694a1e07b80dca50b10ec2df5283850a0f02940c475011549fe0c287b70f5f227c3d7527d8f7a49ee905806ca4f31eec3fac8950fe921de43b88a710611fe642987f8a4ef136c29052758e46102c3a952738d3a0f62938c6530e6921e643c8618a4df1b7c3a6476d8eda229291cc71d0902191c91c526d854618d2935c7230546102c33687550d3a0f82922c0d9098d1dce38e88490ee64912934c7230546102c33683d90d3a1d523b9c8470e6a1dcc33f88a30e49499e4598846a48b1c742b6856b0c22491239dc71b0e7522c642b859a90b71b3c39c48498e3222c445a87730eda228c42492668edf1dbc42d520d80da48341d852678ada15ac30586830e49499608c8150a4c7194c3678734a4c30fd419a52578c92495c39a525f89ca139c01b45438e4610343aa4339819e0cca19ac33901020cd2127c24f063514f62a1869b0a791cde330871b0d9e100c39b525d890e121401b525b8e361b2c32c87368b8716942e152598b52199c22786e10ba9495e3ed872aa4ab102c3a752538b5216b412c52518922487c413868910eb1dcc43a8618909f1dbc427524f8c8e49362c0871b24961c944518773108e22c48db524b8b02120c32f871b0cfe1a0c39a84d30ad14926453884889a7134c42452478bb21702922c6870e69490e2d585ad006d490636685830e6920ae443882aa47f19dc91ec8a5114e220291dc4810e3648e645a876d109222c43b988a30e4a1a0c2b452378e361cda90cc723243148d610b825ea46703641518409062d485615183168fb7485445847718ee21f6a918c89d10d148be14b82f087770eec30c522d8876170a915c0fd067548a630c884d244f221c43c5225868e0f32911c60d0c2e19e417284a0a4430a5c1a383ce8e6b1c6c39a521f8ad2124490ec8471166209a90dc17b078148660c883e0a42f211c90ac8b311451f6644387d8a427095c334825aa423015c12b866923a5483e1d7806d241b1fdc905c87d0ef54826210845285ff015c2e282ff04b10e260228277041e08d21bfc37f0d2a0e22903c05704f20bec12b412782ba043409381fd240b1e640c5c8a10f7106260c5800d0311480e07681f8a4030d241ec51ff8d3a1aa429d5097a12e427a834d1ff20d209d483951ff84e209cc83e51fda13e119c851509788be425a8fdc04302e6022a8fcc5c708de47a22e4c5a90b9218d28fbc20f046547d613c827705a9424e8fa90a2a11f423c84d845d2125423e2308465211d12d625a842508a147d62329090a3e71c8c14e8634a3cb0a648f25051a0a241941319056a0a309a41379050a3e309941399064a3d3015c8f451ef80ae09ec04551ed882219b420a51eb84e20eaa8f4c25b006a11528f3c46b095613528f2c6690629478e164833ca3c316a439086dd0d55477e1df83b70d7a0e1a8eec70723b70efc0438602a3b311e438386028f8322843e051d180ae47428e9c27723a5475e0078001044a191411451d582ee08228e9c057041e096a8e7c2fb239d474612d801f0115473e02b827904b947360088005000201b421e8775103b227c40e472d8ee6228c39651cb88f2022a43dc82d0c321dbc43d51c98cde132a8e3c8b30ff5471638d83470d9e0f3c8d88736a36b46d42cb51c391662152269c76d11691336266808309a5470623f8490a37f112401b51bd86920e1a8ddc1ef060207b28dcc7a7112a1e3a8dbc71b0cbe120c39a86870ad146d68d38854a3671adc32483eb0e4d46c645a87fd914e1ff28d7c343079946b638d884710921dcc3b688a3116a1c943038734a3570a741ee43bb914e21da1dcc3bb010a0ee28d4c6af0c8e1c9a8d3c8b3116146962128458a34715dc23f843b093517f603f8085067917ee2fd80890bf9) (ReplayFast.packedGroup 6 0xa9c9bec2a924bd4dee07c84d6a35b1b74332874c8c2346b42b4860b0c221c943ed8734a6f3215c42a876d234e1c943038734a6ef469c2b486110e694dd62eb870ca6e7175c21a85cca6e31f6c393536f8cd217329b6c21304614dae3268634a6d31084228483ba6364b4c456468b90761a2a9b3c6650dba11b423d85cca6cb199436e85d50b9a4d8e13e8604a6c309f412b535f82e60eda9aec21704ad4d6e9248568a6b31c3435e83b6912f208444b435986b216da9abc2a306354d561cf8380a6a7213c3455351814e036a9a7c11502914d363b68898a69704649a4c16d02914d1e14485fea68b1ac42ed86eaa6870a741ef534187e60f7a99fc62b07b94cf62fe933b850a0eda99cc31706320a8412d47e58fca1dda99bc2690ef14cd615183d8a6674cb42b640e3814e038a998c7770fca0caa997d0130a2e45ea996d2170e4d4cae3248726a6531e8c3b55327814e0372992c66d26471b5c3a653218902221298fc66d24dd4c763368752a637191c39253198d5e4c5e32392cd262b485c392531381f20382988c83510994c3e335926ea617149c2b252d38ede165a966c4db256312042b452ab850e17fa947c4830ad14a1608c8148a4e71ddc3f2832ca4af15243745251850e180a91dc6d7244719ac3a64833906620e428f5221851e21e2261c6290985487e2108454a3c71c7492851dd8e324b3230cc47f0c3147163319222a36f1c7490f51af80a64c2a8d1c71924ad3106368928491671c8493948a78c7648ea450c28523b9227e2c091b6913b0ffc8e2489b8cb6468a44ac72325a5224e38f91ae91230134620488b80ae4ac2443c2852555221638e928e90fb05b41db424f8542093a432c3fd2441217e07e91e28b6b168c2da45bf8b4a16fa113c03d044d08a601e8228844b00f4112442d807e10b2217c03f085d02d601c80b4816f00e405b4141809a050209fc04d027d050e0268142827b013409e412b807604aa061c04b0185031e02580c6818b012c06240cb8096032a064c04b0191092602782488497013c1254247809e091a097c03b025d08ae01e822a849b013c126412d807604b2094c03b025110fe028843e88830144220443d80a210f2221c05108851ce638d87388b8316942e04829914e20a242ec8a710bd1df6459877c904322cc432476990fa1da240bc87d102d1f3e43e87ce8f8b21f43e2478590fa1e123f1c87d0fc51e4643e8790902321f44104767912a1d9a3e6c8950f991e9e44a87a68f3722543cd47ef90221fba41dc85d107520b642e882c90f3221c43c4873910e2212430c89d11351f9e44e87e690372274430480f901e206a422c80f10892096407882490a7214c439480d90a62032404c85310111f9642987e48fa3214c3e847c790a61f1a3b2c8a10ec9205645088148f6322843d84763913e1d8a3e4c89f0f911a2e449868a8eff2244345477d91161a2a036c77f00d91dde3be806c8eeb1ddc036476b8eea01b200cc76b00311da63b480188ecf1d9c00c47658eca0062923c6510b4a491a1e6c71f07990f3e38f83ce8e4b1c64392472b8e321caa8d4c71923511cf638d873c8adb1c742b645698e3a15a22b5c71d0ad516de2d185b68b73168c2dc478180aa1e02943c053250d46ae39191aaa5331c8c94c52758cda49d2937c72124dd48d602b923485ff09e417f521184ee4842909c0572425482602c9208a46719bc919526580aa4992920c65f248148063919200896b016425a51f784ee47da8fcc27d23f1476614491d884af015c12b425980ae096212dc05704b5097e02b825e88ab016422a445980b21162229c05908a5114602c845088af016422b51a580b246923a8c7210ea11d3e390874e8ea71c843a9474d8e421d323aac7210ea9097602b825c8467011411943e18e460f8210dc5ad043510a62d5842881bf014c06f40e380a6038a2eac5a90ba9052e02a814a829b01540a6415180aa05420a7c055029d038602980e081b7014c06d40dd80a6037205fc041017d052602a81488ba716a42e945d18b5217422e7c5a90b9d17362d485cc846301141184239808a08e211ac045046908de02282368867011c21943d98e460f621edc72307b50f7639183dc87bf1c8c1ef51b38e3246ca97fc05325fd4bee38c92fa98fb1c6463e52e9808a4ba2929c05724a5395e15a82b11cad1d8e3b18018a61b03c483d530b81b602a4984c0ab0c694c1e60b8abd063e29c2982c4550b56109c35544eb8d56048c98144e989d213ac01b53038c5e18b40589242a5ff03e425492fea6031a4434c870ca5ff02ac06e52fd80a6015c18a52fb8e3a1c7c5d64c7d8e3a1c6c63e52f980b214f297bc47f09414bd635d85630e213c5678a82e921f54bce36d86bb25e3156c388471789c6142a38ac7150d1a1c5a06ac48701aa02c2977c70d0e1e4bb60bd83b6a5d71aec27986aaa5d301cc0138234a5cf1aec2b0870c8e5b1c64396528b8b4a197436992e68b3f167c452d28b11494b9e12285c0a5cb057c90752e38d6a1904393c7190e4d4b8636b9254a5bf43147d5836122751ca638c8728a35f0a5c8d752dd857a18d241ac88710691fee2bf87348e5b1cb43fd52db86a61aaa96cc71f052e0ff41e652d7808601141a483f3070d20063ec8800a5ab098c6bc4c6198c201b2969c2f906020f82968c8550b2d21a6434889d1065)) (q (ReplayFast.packedGroup 6 0x16c02e805f029a143429a852d03f23ca479387bb0b2a21042a8551f841e08c2a8ec2ef21c5174e13c82870ba550d626d9434aa371adc35a8a94aa330d3c15383d8aa2f17549b085cc8b6b1ac42da551580aa014c0fa55138d9e48da9f4c4e327d14cb636684db0c214b3699692ccaa234dc439a550f89b6485a620c5a5188154361d29150a42f1c9490b928eaa1719ac2c58542a69b1c949a686e88efb0d0436a877caa13113c9f394fd0a8a17543c0827d2a0f00c412b550582da053aa81c5a50bbe1bac44b8c40aa03208445154ff915621cc33a54fd889e1b8429d47fb8d9a1fea62bc77918ad53ee2eb8674a9f3179437454f7900622f491b47df81de0ca405a92af0fbd53d691b8613079953ce37594f190c2220aa77c6e10b9953b623a8432a9d710ec9208583117253a641a849aa9cf4a3ca72c84f115a1caa416c82d1111538e329863d0ce9538614883cca6fb1aa4a5c937d07bd4d5645c88b710c621842db86eb043a4d5242ec85d110116d62f285b4a9bf05e4a6ec1030411536e8d39236a9b3194c2ba88a70e69535e1a681310705535616e82d9045a0a7c01b54d38d6e0f9c39354d1a5160914a67c86f0fde0e729aec5f926ba1752a66c4cd09ae03e426554cb82360474a64c6ff0dea1aaaa63c0e903f153161b08224a98705b438186f929830534a5fc11d02361aaaa5ec43d0f2b20943ca54bb821604aa9ddc5ff27761812a5cc34f054e0f7aa5bc12b296b0eaca59c7f90f3d10b622e841d0252203c21654b18b7a09221dec16d04f60ef23e9c5bd0492110c41287d2a95f1e8c09e54ad81da00e4026810b0ef552ae0bb80f5250151a623c84d6a5674acc2a8481588f651a2110c8150f3201ac0338129025e0054110842e8f5b20943d644c9824a142a261c4c3099152a63328754a94f180ca52c0850ac94d6623c84770112021c9ac83bea947041426b54a180fe1592a4fc0ff09a94fee04293faa93b04f40098246a9370a1419d549988de115aa4bc66d081e1d4a407c80f0f4152560bc856495a306c47ca4ac3958615c42bb8ac495872b442b98ac2a927022404084d4a47f18ec91f549188c21de2a47c08906755236310863305a94d3e0b4934ea91709b401e804d02b249eaa44c28908f61c2c30244ff8aca1aec36c86aa89df13bc27f86aaa90f05540858129290b51f40625483895a037aa40c86b0efd50e60799438a8ff0234063547d8f361e3aa3dc11f0d5551e625684d4a8ef042c09454758216516aa39c6f50c021b842b25471842608d2a37c27704ad1e1e034806500d608943e3879f0f0e51b6095800d0169518e0348065001e004ca31546b8a5a0532a34c70b0c05519e04085fea8cb1e0c05a5463816a4ff40945461842208caa2fc10d02515176255853508a1516e44894598f4a515e3cc8128a8ab1f243df54538f8e1e7aa28c393041a092aa10c08f2841513e957878ca81704aca05813ea89b023c063544b80ca01ac15a8328a8430314a10878ca893043c0c3813f0f4e1ecaa10d2af016d46fe04f80f301b946c691b91b1079913a627494210a76051c8df544784fe08d291fd23f0e49502692e9408a88b0a04119544383aa510608091d4a87f055ca14810f0f1e1e9c09f5281808e4a02a1ed2bf161650ee53883e5173d50e604f80bea86f104c06c8414a71315fc9c454358d8e15242b8851ea8671afc92f850a98df15e42bf8c6ea863181c91b542fa59616d2a16c10f027950ae07580e920dd50a604b80c49edf00ec01f803d1edd509e0b98386a84b1f1c3bb45f58eee214c2fa542382da0efaa10c4e90a7d507e0918036a83b01fc1df521f88d2487aa0dc861116d50661068224a82f0b141195415860203dc19954138c921caa35ec72306921af41ef862f0d55504614e83dca81f05ac0a7540d8256502e3cc87a4a813199c31a54078fce0da29e5c40b27954f6615193d8a80b09bc93d54038d5e1ca2a00c3db07ba1a74315874ea7ff02d49fec7850f394fee03f833aa7f30a8c1f044938902124a640d27b27f12a0e59d8c8104462a0a9cfc40b273d4fe64218552a7ef191c39553f58232052a9e4c2a327924cd29f9c29d07ea0f629f8c8bb115a1cec39c86070cfe1c929f7cd470d554fb631583e0a7d710443a753e98d7e1aaa9f3c6670dc2113c2e653e588f618129f1c2230d7216da9f0c3e711254f7e362888ea7bb0a6416c53db85320c5a9ecc3f324014f5e0d381a11eb94f561f993b2a7a704e49cd53d184fe0cea9e7c68326354f3633285d4a7970a8c92a939f0d3a4f260d683e08fc31f843fa83b0a78f1c943ed8738a78b18542b453c387c206b41ec53c18dae1d429dfc09f006d4ef63248724a7771b642ea4c8f8d9e1b2464753b98c8e1c9a996c64726594ede37085cea5274a4c1cb53b5834e0f7a9d9c34907b521264248738a443198c91053b18d7e04e428553af85520f72402c8050f3604aa9d6c15124ca046c1ed53ab8efa228a93ed27d03f14ea63bc878ea74f1abc98d53a58c660b629d1c16f029d4e8613d825ca73f19b415188b2a73b020c104539b8d7e0e0a9ccc177077d4e5e03f84d6a72b0d241c1533fa67e1d529a1c3f526854e4e0b58148a7231e643ba538f8cde18d29c6c29d07b14e2e1a486aaa7131b0c3578610a70f22d49c2c76d0e494e0e32086b50e494e0614e9200a6ff) (q (ReplayFast.packedGroup 6 0x42caf6c1292bd71e64af4c7b903f1579e2368450abcb04540f1814aabc719ac3a955e188ee1592a48c0512921577e00e8025011557761098352abb7006c011808a86f70dec1b786aaab83076cae054b3a96604baaecc07f01020db41db55d7809a49f2aeac4772ba7040c26755d1884610caae7c47709a9573636d86d908a9572e2fe829927f557261b78234ab8f108490f84512b8b199c2e755c382ba517a052c0a3014a18d2ae0c52b2b6956fe01d82030f721eec3cc8779000e04a2adec2ef0185547e13b951eab771eec0fc477b80761deaadcc41d0b7a10faadbc1dd26a156d60b793f4ab67138c2a255b1808203ec04544a9895212ce2598634ab5f11dc26b55ad8cd61d52987c40f04ad12f62c2930e896f12dc25e8634ab570be41828634ab53076c9fa55a78a2e04faad2c0ff014a02faad1c10d06c204aaab6c2672ad9568623a8604ab3f05bc295814a8eef1ddc3fc83aaab3b013c23085bd0eee566e3e8824aab3300f40ad804d08ce5012acbc1190f01565622b8459010600bc06f5593897611429ced39d29295646131820d0451563e271855b0d76142aa3ac15528e9000e408927b000610f2ac6c1fb240a04a28e5c1052395562e17e8259005a037aac4c03f08c649eaac3c097018556160539242ab07145ca1fc0e9287d55d63179574ab03014c037831b067555fe5ca957d87fe2d72abdccdf1a9e36641b18ce4aaf303a466855778c5e06d4abac2db288e0b62ab9c35f02be04aaab8c1552adf042c09e556d871e0eaaab5c5df180555a623b94a2aaab21cc4265551aaa2379a96ad55525aa3582ab3c013044955961b19418aac747d412d556181e6027c06d555fa4f61b9caaec7f70761556e0769559812202d2a23c5ad288d555e0758cd099cf074c18d4cdfaaae339c1ae8cdeaaaf0d7c1b08d50a84f0ee4a1383beaaab09bc1348d4aaaa700fc01e8d54aaa311946e652a5841a4a92aa6d54d0ee9553e0768caea8db1de43ba87830f3251b2aa6c799025d552e07495498ef21e3c0625547807600fc675554586020ceaaa1c379130d550604f80dea9e353c433b553faa7e363c1328d78aa7f09cc1348d66a4b711b492d553d9bc216546f2553b8f5204faa9cc08701120f02960c15b0a2a04fc9608550aa6f17646074b498bb62d22a9ac0e724f554ce95a80c2831703b404880b5031607eaa98d4af0f6d261e2d68986aa5b12b422955258b6234f2a91c157027d5486028804d1a15530e34c86a50b5216ac2a0853f0956114aa35c5a90b5a096a98fc5ad050608d295dc4b1237d15ae2b884db0ad5496e2d485ab0a4e1152905d2af016947e62388432a3d30e4c67f45cb8086172a6f8cd6119ea0d846d24c4388e2277a4f4c5a900ea01cc2ff49e59a9e16c46ce49df81fe135a4d8c17b01160a144d849d387120c4a4d8c28105ad261e1408234923f1cbc61d8c429233376c6f885171a2123a614483b68b97045c05092428aab11e408284d48a73194c361923689ef013427b8ec08a67482c2a845098c36188c18b44f799b2335c028804f1e3e3bc429985c70b96142427b870d0e1e14b4a6144f78a72013c77883bd1e12335c66c80511e3e14cc2e58509297e171c79583891dca246479385550dce247c4ef836106ba088c7568f0f11d213dc1fa86ab1293085c1a94919809e3bc466b8cd900a23c7c29985cb0a1252fc49c450980a23c7c0278ef10a66171c79585cb0a72336466b86950d760ef41c48f091dca142479384ef0a063c6448c8eac8aab3cac78c952d1dc914ce0278ef100a23c7c66c8cd70aaa096c0188217129214cc8f4814c9293014478f804f1de2155412d803112723c9c8e98ee50a721aec1de8f090a123cac23786008a131aeca9686e71e32247c28483611d5924e60b7946a8aab013c77891d31dca014478f8089010a1554793852d08aa00cc0a64555809e3bc413d8f0904fa3cac04285390a8e1b9c38a891f06c20d747568f0f022a06bca908edc8a73013c77880511e3e04ec66c8cd70d7e47e44c385350a5a14cc793833f042e0d2429c825b04be09f413d931f1e563c243738939129227a44f286cf07fe0e7495d925a8a73014478f8987009e3bc42968f270a6a3ca48fc85c7089e46b4795853904f63c2437389b113d215ec4e9453980a23c7c0278ef10b8e3cac4c386bf0a5a3c9c8fc85551dba14e4a914987809e3bc40288f1f130e54940b6816f23d23c2479385c70dce3caaa92d5310d7e013c77880511e3e336466b9524930f261c8fcd5310d7e0d540278ef100a23c7c003805d19b2335c37295331d5a04ac3d088452a6a47e4a92816d02de1c52a9ac0511e3e017402f850d0a5a154c7935533822a05a40a686bf0a660dc497955318272014478f846d08d2021c35f850b2a5f138c273814caa5b1b9c2d889deaa57205c421491986c216c448c5525829a00cca5f85cb08a914e60278ef102d6014478f8cd919ae14cc10b825b2a4a0efa299c5330a721aaaa91cf090dce261a2aac0511e3e335c66c85390a661aac2868f272a46013c778800700b601742e395251e5615543738f09077a0d541b88ead040308043dc87990255155602d805d00be15528f4c087010a47a2a94c27b04b5549e08a8169029954962e385cb0e19548e0288f1f0b2a3c94794846b28ba14d4019814d00fe479aa90c0511e3e) (ReplayFast.packedGroup 6 0xfcc99a56f583d61d1c0f6540d82160554a0656f3881e5bc62c595aca66b102c99a56ef8cca173243dc87b2c615b06b60813eadc31b7c33696e090b321cc42c56ed8b121d52b70c5892dc15bae20693d4add307dc0e056e78dbe14eab72c40d25315b8e33696e1881e1d52a78c65729e15b7e10e837ea7bf16949ef56dd832210629eac19127a9214e42985f2a6830d249a056db88120f72b6cc6d30b7d5b5e36c85ccadab1a5434e8712ada711fc43c56d18cc621e2b67c05700b21752b66c48109215b2e10782588b8319442ef86c50b814ade95b81faa81b503409e56c9821a04aa100c10d02ba0802b63d20503f55b160868184ad87177c36286eaa5b700cc01a92daad831da43d456bf891218d2b5ec6550ce95aee33784c0ad73179433a480d901a1eaa42ec85d0ce959ee2fe96a0a9e318e42f294f12cf50a6e1a5829aad0b199436e85ce85370a6cb4256b78c4218cc16d56b58542095410d56b3808a01040124c338c7a18e461956b18066066ab57c12103355ab620493d8ad5703f405f56a98c9621e2b53c42309114e061f89380ad4b195433c4897848a225aa0ec08128395a8e20582a307b932362f28c8ca7f3102c9fc56a1850a0efab4fc6d90b9d5a3e204968ead3b09ec12c569b850e0cf2b4cc10506791e068ff87810a895a5e0c883dc912f1b1432885df0b82225c37543c182da0f02b4ac0f7067949163379244ad270a8c20483e0a6b71fec26d857f26b622d23ecc39705e21f643f6569182da052ab47c2a324015a3608a814aad17184c91b56898c821ad42db5687806e0164b365685845a086ab41c41908265a060c8967f86924d0ab3ec2890c0959ee35c85e52ce14cce2409332a9e753cc33b5371a6e248da949c6d3048a4a4cb3c53e1a9a64a449f056798bb24a2aa70c34307ca5382b38c3a50d921baaabbc61d2aed56fe0ae95be89ff16a427f54098b525022274c58709d1478e24091e2aa2718c4a8953878c764e1ab0ec63b2ce157fe04495fe907f058441f559d82b25872ac6c2692b39560603995808007014400154e782ba5632a5bc57329cd51ce0af94b68fa711843e9535d8d3a4d72239c47328e54c1602c93048c3318f430c51b7890246daa7bc6cf29ed54ae22f952aaca7119cb2956238d86588aa56c157295959d60b194c6a9d7197ca75481585122052a53c47b294d534636994d0824f00ec0935673868e59d2b36c6652ce5598e0b796628283056c0a0564f82be593ab23c4712c8d4a9e02a92a6ab47057cad155b988ca56e2ae3c4692b8d569e0ad95a6aacb098cab2558b81ee562ab35c15d025150860739420a9570a24a5554b184d252c2a62c26d29894d163629344accf1b74b36560981fa59aaaf2c16f2ccd4c4e2589312826b05e4af0401d826a0072ae4c2812b9156860b495e4aaeb0a0cad0553384fa5822a0cc263283116d631c85b4a8bb1874aba4c418cb63102a26c46b28b9505e073944c912309fca0b488b82aa2242432c2791115217e38f88648fbb0a1442f432b81d60caca9987dc89ef012c27b554181e65502a54c6dd29514da62349368a423083c908520988d248228fbc04523ed59de33780d9063553de1ff94f7244959d614883ff079959ce36e9516aa270484057819aa70f4e1ca89563d869a58f2b38d3712a251cf640188af0e51081610382050115134e2b684d30e7959be303860d236159b62c494a8a53b0a1494e45d18cd21742b35c27f058a0cf2b34c27f046154ae0ad841d0a2e10bca958552accf14bc0a65665a9720f7c1518256acc714940a6566188d612ac22b41418a2e043c0a0531383ca4c4ab2fc089010e095cb2ec0310299596e026815b0ef1596613485b1041a089ab2bc089010619bc19d55ff810e11acaff85cc861f0a941879308a64f03e425881df264d595633784c4aca709d40b38778aca303dc9a854638c5618cc2654787a8c61e1ab27c361025d1e2e3db800d0f15593603f84d4ac970ba4ac35365a6ca17eab24c61b0c560b52b23c04701fe022c0148432ac8b1f8c3de564381fe02fa8e5c2872395590605780ad0c6958fe08184d6ac7b0d2c01b563b806a08caa37c20f28dd58e6323848109194a9e0b592a6a7171c8c9c556378cda103c3a7563586960d3492e51f3a68647ccb19c1950326490ab18c47f091958be91e8678ac5b1a4c34d8710ac5711ac22954a1a56a1e8c062800d02790c6604194a086230c643158310ac5316943288874ac4f03d499356258c76534ab11c6af2a21227614b889ca8b3042ca2c547782aa51dab10c2ad046d587e0428081041158761d694af0fe157162d88b02a8f71144ae2845482430484a3d561b811e039c05b561988ca49eab0bc20d048d5856236808aac27055caeb5611839e082295dc1e52575583e23584ad08a156c602593a928514bfe232927c896746fc97f84b28df71bec37894bea867023ca4342dd8ff20ec2169c47b2b610096169862305b900760158025003a00c4a19560d8282582e3d68440ab6305e4ad8483f8aa6515c41f56098b8e096ab03c17b077d58162378454ac0711ec2b25531aa6207e2b00d5eb025557fe36c83beabfb19b48e19529062557ee36f85852b5957e6144808aabef05e407a8208aadf05e4104545982aa5164ab755f584f60eda9fac1c327e957ce0e48208abe3023c07380c4abdf)))) (q (q (ReplayFast.packedGroup 6 0x5b6c14996a90caa3062b6dc7690f6a0612b44c24917422844a70c2a303225b6a44ecbc90dd609245d083f3113a5384b478a10a9c30d2423f86470e322afc44c8a732442168c605489d97921abc455931a91334fccb6e93428dd72f6c357824917421b245e4931b1152218460c88990dd60e7c9ca46eb98321abc37596c30bae304c9f3889d17d5226635786c92e7a1bac37696c30bae304c44c93e717d54e561f98139271f1afc9ca52cd85464e3a965c4db0afa4a3a40dd68925964e0a39ec4632c7116d6630955a8a2315f496644dda40a04ba124c18104925d343578abf09ba206c539864907d2538439344dd87fa0604357873d16190e6e085877a86d3120443c424985be06041a3871f07861b2437285b52e9a1abc3ac96fd07725cf4b318da922760fe41568b0d17d63064b1288a90fce1fac430888f06ce0da4b3786ed09ba14440b081290be20e6c124879eadfb5d3435785b503022fac60c863b103629cc1f487271146499c6008bc926422fda44ec6af0dda22662a48c0090375d340c08c190c7604e435783f718161f1c44c839f06fe08742db881b1152227244cc63b0d5e1b2444c86ea8fff29cc1118b0c8b6b5d342da87ff0302302a3ffc1812cc65cf435786c925c622a443087feacc70f9c58645b58302302cba681390d7e138c35781810d92227445588a910c621842da842b0a16151c3098c188b6b06042da8c18a65b15d499653e38dbe5bf2619c63b1865191632293e2823b0474b3154ab80a652aaae4c2132b91552e025954aa6ab1ac49aa574d8302307a416c82d2d995d2e0ae877aa44f0a5c9138c34ae9302acb53574787fa27bab9ec3a516195bbe36e96eea3db1d348f68750ae4b085412f487b88fe21eaa7cc8570b2d53869488c34a903194433a51ff8e421b7c355854523fe05bc51fd4bf029128f651e85df147d50c6555831f14bd502e5838a8d063e293a96cc3a5151930d61a392d8913b1c9498d863b18691ffe37587c79816179460c45b98216502a2b3c2970799153e31e96a483030ffc0c0885b0a722fec2ba8bf0879f2f342ba8bce86d718cc3e3418183021abc1ff86c9068e0dac2b3943117810dae0c0943117dd090e210843283032ffc5fa818117d222d49249321178d06065ff836b17ea138c0c08c090aea22dc45d876f10c222e443187ff0d6216e20c0c8b517ea0dac09c89890dca1cbc3ad85750a1a0d1c36483ff116e1faca40924910c20f0c1cc82430302104c55e8bc71f622274958810b03061a0c26f94f8848722dc43086ed0d6230220c0c8b70fd60ffc1a386c9072e08ec1cc88b517ea26242ba850d29021ff492488610a9e2f1c1e792b10306060434184df027e1bac3d285d70eca5cf41218c1086d71b94397875b17ea15d428683ff07725c94585872f0786105445a87fd116e21843f587e707fe1b241a3871f074a1acca7091531b52223c0f084df09c2410c0c1836a99cf075467357258dca0ee4b928b0aae8718f433c573f8ca619d2b6fc0ed24f959c631e8a768b7304e41cf96df2e865cfc2a385b908564ec21b5c6c929020e94b388399072e1bb40ad813f04d21eac3d2879902520dac01e94f904915d0e36486e90dda5cfe3738596a6f34de42cb5645ac8a07e2b69c575278d5206027804d0739182632396d28acf191c9e3931b0c12159c45191a7238e5202b60c58729f959be3599670a9f31b241cb83990dda09040ad96c0917b1c7c148863f10f1184e35894f889a703c493e43cf879e184c30b84d28fff0f8cb3788bd0ffe59ca3e3c66f0f8d59ceb9f8b0a917b0f8cba1966f2ce6200c45e885b236315d45fa47ff87c60ffc1a386c90ffe21843f587e723620e94359967106d20d9c1cc839704d209243cf94768493083412457458a92165aba1c3e32cde2ffaba0c4670ef15cfe1fb8a70acdf1b24b375391a72204aab37c6af24494d162ba92b08f8f036418a42498fa21f1c1249345044d4dc62bd8596963b197c58e5225868e0ffcb378727244a4dc2b9ec6e10cd2173ab45c2bb058e18d2a40d68b079d4a2e2d2948125152276330889ca6e359bc9b852259146184c8e39224a9df0a5c39654db8cd253baa18c7db27051cb639683cc8c1350c4304860f29b61c92b0ec6532c395cee2109654ae730f7431596f8ae6f07fcb9ac63b0e495cce14291faae63168c9d59382ae5f015402981eaa80f501c45453c588fe4dce33a9373093507fe45488a3111e499c9e241fd83fa01840ff5385a97e054244cd38511315cb60b6814cae5711e426753878ca64e1ab94c2972e395aa623f96a8ae4f09f412e5725874a4502a18c719111a223c45a88a928615c8e3619270ae43194c3fd571f8bf637da8d8c4010cc20a5c8d8571d8cc611fc43a56d189065b42b8dc74f0ea219ac2c757198c560b62a18d4310e495c5eaa081f0ae2b15fc5104c7f8bca31fa39ec3e70e795c4e31c8878ae231d848e1558b84f2562ab25c0eb2c955c3e10986aaae1b45ac8b786e722755c2e36f86aaae130dcc35557078ec21d42b46c1692d195c1622786e10cce545ab81c69d0ea95c0606c8310a9eb469c29c54dba9b6228a3ffc7ff116e53d2449c1f303de029c06f473d8e7a224a50bca351452160450b56ff84f20cca936c7210cda49b2a47c083291d5bf62c48750adf71d1c1f056f98dbe16242a156f78692) (ReplayFast.packedGroup 6 0x60660a481d9039a078c68f8d39199203a4c0bd58723d34ad44a5c7b703f1249602a8057302d23b68ed91e930324ba4492957b13d60fac1f388ed129560668f491f3a3e6307abf8c6510ced47a68ed86a70d2204e41c14d6d9a02344c2de8d0a8fff47a469942938b5216b416f825f0526104cbf88d6c85270b7c31786a7303660641ef97c30b5216b412f8c0b0526352c1f993430ffd606e2d485ad05be097c4cb899305265fcc20c8d6cb0330b7c2d497f10b5216b416f825f1ace5f1c3538898b02f341c1c98d6ab02b0ec493cd27903f14eae26d86d52755604e0438089076d5b7635a96dcaf8f5f1c60c580db01a375ac05d80b1a7d60462348432b01f379c2338de0a3f316ac8fc580d9bce16f46ba580b9a6616f46a2580983c20c6a6efcddf1bed601e23284671b9d60166aa95911add0dde0b98376b00705ec38483beb00316a42d69528afff372c2d88d569bbf35ec2de8ddea3b7476cbfed7fb0eba37dabfdd7c518315fe61429698afef37dc6ea85b11ac55fd6a928d44afe7065c0cc9242983b026460e57f185262afa476c62f0d4e18741ef81a311d95f8631786a72fc10a4e1498b68afdf07448ea57db97420ff45b451dba3b61c1cbed51db8b520a248ed57c18b5a5f02477cc9d1a6a0acc69848ed85b623bc4769632afdb1a9431786a70c3a16b42d582d7037202ec0d4941ea3e72c344c986250c5a1a9c30e966307d62e848f98a72afd7354c6cd836119d15fa66a685b11b015f9e2d485ab0a5a1152bf2cd4b0b6235babf1d63307c15f86b1983deaa4b54946984b4d8b522d32befc47b27752d365a385d916995f7603e80750d321a94353869f0d2206c40d084ea8447088c53957db8b524d1c23c8deaafb3358c6c982b3196d5f5e0e68208afab358c6d5836119f15f4e0de8380afa31a6435286a70d3e1a440e681c709d55f3e2d494678106519abe6c5a918255f2e1d6977328315f260d083deaf8b16a4be28c0aaf8f2afc18f8a72af8b176460957c38b5a0b0cbe0c27f04651f1e6fb87c7183916d669e8cab1a4603b40ae85b4af7f1c4423d92aaab0b0464ac2460188f21802bdec0ed2f7705740fc57b99f623e541758eaca54311dc95057b78c764932bdad0591c9e0acc83a57b395620c7c53257b1a25a5ebe86c82b31d21501ea038726af5b156c386437786ee0edabd5c89b10d231029c4c4db27115ea6a7f931aaf4f3c9424c918e8d8b1abc36257a58ae65a26a7c93cfa4921db49e792b0a48b197cb444e5d8cca1b74b674339a48a0ce2638c46d127214b4019845098c73974738827b04ad316e62d85790afe31c262dcc630aea316abd1c05500b215123c0c69d0f0146bead591aeac2b0164b0a57a182da56a22abc8410aad5e2e116978aa99f533c2e142f18cba0bc2bcfd2670d124a3a251c48325964c44251579d88d61152396c3430d6e1cb2342c6850e4d48b6368922cae27168cb89449581fe51a2247c4950c16123a300c5a90c015e6e93c8202a837506c45157999156218c32248018c761c9a178c3fd186a091440082f0af2f18ec9f0434f850608ca153c34f054e0f82bcad255066948b632d922caf2715fc3668610af23028401b578f8d7e01140218384af1b06449a04c479876311abc5d1f70ecf175423785ce871b147c93b843f071a1eb409e405d8f361d9c02e812a96df15c42bb8b6e988b15c42bb8c44aa031624a8057898bca176c6065787809e2272bc2cb99052e2adabc1c76109795da643c9768af034a449715771a35a5dc292bc6c724ad5ae632a96b8ae531c7cb94542f8c8250bc9c1577daefa166a04cc09916d15bfe07b82fd2dfd589e0e29626aeff175c21a96eeaefb22949c1577988025de25bfcbad03022dfabbdd4af0fe247aabbcc40316a1506e8d38736a6ef499c9bb46138d865c8ca0d8612aeef0a3c1dd57758ff20eb2bb9c7c50fed28ee2ec8a3aaee317ec8d0576f8d9e2d92bb6c5a307d222f445592e28e77194c39d576ba7f64a5abb4c8ab27055d9e3209216aecb162c9115763821a54260ae9600a44b1b3c912446f88de0a0c30255018ec246b29a6c6672a111b16362863b0bbe4d322e0c63b0b82540439257618cbe160439a575189065d42645c5df0bb2322abafc6bb0e215d7633584c0aeb71304bacc46d08a95d5e0d8850aa62b191c343867f262a4ac29f8d23927e21ce4427868726895abeb2096aeaeab040419e53fda7fa51daba9c0a7033557e623c95f8aea3197c9ad574f8ca64d6aba6c58b24755cf62bc86cd24e15bf631d8597114a1c92b6ec57d262d5b6e2bf9316ad131b0c39a421984320d4aa4ec47129994e46271855b0a7d4d4e3418724a667130426280d90b214a9613c821505ea095a6d4c6d70ea9227613192a48fcf1e9c3e6949c8dd7023c06144e1829e052436d94be89bf0fd4a70436782c204349c8429581fa0cf2149c2451825087e38e932109b64d4a04ccc1f01322fda089d1b314e502663758113157e198c44e8b0d06825cf437283b917921abc38c8995132209245d086c91422064410f875b274e36a482188ab03fe20d430484e109be0a5497b80992db5087e14986ea8227227458683412e7a2f2432386eb0d5e09245d086c92d120f8c1fa872714e622a43f38367043e044c149c5731801044e323872711561c644ca8991266607fc089868909be)) (q (ReplayFast.packedGroup 6 0x18bc1fd831302da013c01d86990b5247646e997bf1a0a1d54998877501ca03c40758d3d19964ea60e58208a66305846e787090eb534163e5878d0b5651349898dcb199652c4075800f1a0916d61fd816d1ade013c01d86990c4a18bc2d482852662088c3a7875511425f346e9980304d2373c0b0877501ca0cf419d8dcd055a0c6c0f2932725764a5c2da53319baa0a141fd816d1ade013c3e5803b0b522284be68dd3076e600c1348dcf02c21dd40728dcd2ff20cec99893811b9616f412683ff17314cc631785a90b5611acaef84532cee05221d6c269075a374a971c50d0b5216ac28a851d1b9e5d646e5489d809e09a43ba43ad8b52375438385fa844b04041128393071e3424bc78dc2844b227411292191ba61b9c6e7817925c64a5c1258d09281a06c4675424b839a072c6e18ce31995089699893a91ba635541068267073e1a642d485ab0d22089404495530e264b8c1d687f10f461f2412585bd1b961154bf3850d02863422aa9c5a9171224945c34225a66235541068101113a0b7c1338333055a4b8c1d6977304494ea6080889d05be0a1c19d5331913a0b7c13f810106752276bcc8dd3113a16a45af8b610bb22d8a44ed645113a010c133804f0c5a18bc2d68393071e34246e18055022a4d3c921933103c607640588d3d1996348c44881632a8e561caa993a8af3316a414385ff08f23732b22c2670b52116cbe68d0907264aacbe68d0900d2019422d8dd32aa211840828dcb09aa125c2568ccb01921f9c3c7489d873e16a4b4d964507263424be2889caa8f03a40768ccb1956078c180809f01ca036a44ed7991a7a0e7cb4d9645071e370c6758d5506c21a9c348838502be551c133804f0b522a345818b050602332c074927b113a1fdc15683b11242176c6e957cd8b525f1622d97bf2556374abdfc45b300e1184bf38dcaaf330e7cb4d9645071e370c1c98d0902025e3e0b597d6ad371a9c34897c30706511ab22cceb02be099c6aa820d06c2091c3e487f10755507e0d88d3ca5c70d54a238d5506c24b8a90cc6e524314cc61c9838f1a12370c0b581cd02914b8e1ae8ceb035e36c294fc1b31b6149ce0e89296a43316a42fd51f382ba04aa8edc2ad0169473e9828dca9b5f0adca0c4d9984ce0e4c1234d07831e490a671c5a90b5a0b7c1778ce29a0b16a42d680c32b7a0b7c671c25f1add33260b18cc581e2591419445dd94d217642ee9272968f03a40788cc4924b176c2ec8c148f8f340c08a8ce28447088c50842938c4a18bc4f24223968e1f1c14983fb0c4a18bc55f892504462796029805706352496312862f0b52474ca23831284471f1c8f98b69052618bc30e85a90b5a27941c789251aa235acab18222924b1f1c6648ba10c5e18741fc929f183e302c32087c7124a2c324f2cc1f181619043e38b0d19922e845a3829307f62afc8ed89e5124b0c7460c9625247a24924f2c6250c5e16a42d685ab0626096c47680891b4a10cc4f24cc985260fec31786a724312d1e5b4829307f618bc35383fd14222e844cb8993168d1f1e5b4829307f6476c31786a72f1e1f1c1fe8a111742265c5a3d7f307c11f1e55f829307f6189431785a9168e474c189875d0f8d2d1e8ed86a70d225f4c1c24995872a3412195cda5071e35e2149cb6905260cac6058c1f0c820c741f192e3115621cc60c89258b52304cbe297f08f8f476c2d489230bf61f1a491c6990b521a44bdf870e8fff16a42d6827904b50df63ff8d3685272494312862f05260c5447697fc85270cac492837d0d4e476c5a38923161a341c1498cc9082a18bc31292fd0b5a16ac0698131006d0a4e149837d968e0cac1f98b0c8527175c35391db168e248c492832b05261a643488b0d06fa341c6058c1d1b5e1c4c4ca8d989b5f175c8ed86990d22302c60e97e90a021c4a6ccc501035e5492491d78f1245341e8ed86a70d220df41c2499581e209cc2eb91db0d321a9c2d48691161a304c6058c1d132226544c997c506fa17743898385266214040b189e486fb18bc31292fd0d4a1a9c2d485ad0b56474c1be83150626105406981e303ba507a5a3cc1f2ff60cac1f18b4707ea302c539979925c5337e02185ad0b56029c08b803699931894317831311da371a5a6c0910fbd2d1e1aa862f0c4a249497e832b23b618742d483f92ff62d1c6098993169a0b5cbf681b91be25fac476841503c60c525a6c6250c5e16a42d685ab23a64c7c11a8315062635e40449437082a0e4c22981e31ad92d1e317862525fa476c30e8d9b1b4a105498f88ed05ae0c5402081e32fd924961498abe92435f3cb4d48ed8b5216b41d0c27d04b50cae14997cd11da0cac6d74223961a088c605432ba3b6366449286a70d220e84683832b2f1e0e0c9a78115039a078c9218d39199202340b185cb81d20e8e8f480c286570cac58643a18656476c6cc86a70b5216b4348804d072605646b5825b04be0c348e791d304c209f46648d7f070236f40758921168e2d342ee93308657476c6cc89250b5216b41d083a31ad6096c12f830d239e474c13e8cc91afe3544abd8dbd0656347c2e58ca70566290e04787de8657025cbe2832a8747476c6cc83a507460d542d683931a0e290cc0c808502d208d466f4a4386aa476c6cc86990b5216b42d58691022a337c98f82351b7a02242de8db308aa5f9c0a387131485) (q (ReplayFast.packedGroup 6 0x490c6658dc300ae0a4c6b78ce311e70e544794d3d814233ac0d885dd8bba34f2655c053277d252e3d1894a8bbb055c0508ceb037a06ec6d88cab01da1774aad8d81a55e57a26aac1152485337e1758aa88f9f05641c98d99075e1f3c3fb4b4983ca15020c5c0a119d613f40c58dd1014233ac6e78595283d062e0508ceb11da373c0d381bd036206ec6918db11a7a32ac0b2818a94d7014c66f4a538b5216acbce48ed814213f4675418b8316177615682b7056a3554be08d80883303ac1759586814302846e642258b5a16ac0209790835309e417e9252814302846ce815f024a1a9c2d486910352348c086822506aa0e14095969b0f2e360495a84191996474cb258d6e883303e40d48d23021a02846ce815f044a0d54095879f0ff204943538691070a17742d4947323a635bcab683931b86342420c978f1a7910660d48d23021a02846ce822506aa04943538691070a057c09587990f725a6c52942258352348c08680a11b3a057c20c812b0f321ee41128d3d11da294e6c08a5181e207e2476c0a1024a5a6c0d48d23021a36740af841902561e7c3fc879d0f8a17742d483b124321ffc6e998050bca2d22112c0a11b3a057c47682250ffe35ba476ca6b1aaa06a4691810d014236740af841902561e743c28d8111da32ac159860091db36045358d550352348c08680a11b3a057c20c812b0f3e1fe43ce87c50bba375447682b1253d23b62d48a5114a650646e58d6f11da374a6eaca6b0c5e18740d982d49b9702846ce815f0bb60ec2535c1030352348c08680a11b3a057c20c812b0f3e1fe409285ad2d3608d41c48d81010a35bc8f58393071e3424beb8dc28c03024407780b4883306a469180a11b3a17740af812500761a6435286a70d3e16a42d685ab0d220d841af8d551b620114b4d8235263e4ba411b8389059e36040448dd3055a35bc65580ef009e55643c1877929225efc6e5952d09d506a60d481a11a7906a60508d9d02be049420c80f101da03a46c08cab19965a6c02081a900a64c9cac2957b1ba2342497185b8883302846ce815f083207e22eec5a904c209d46e984790bfd10e61568334883302846ce87bb0f7a1f8c1008d5508720d5420c443981423674092969b1b0209c40af803b0b5216b42d5931f046e0e2411a8dd3055a35bc04494910652372c1748453095a332a20cc0a11b3a1ee43cc815f025d08063dc87992c9d02866ea80a1040234f40ae84391b9a00ec2d491d91ba6360413980f10c0218bc30e85a9035606b465582d9083217745354d0584e652424c3c08f016908060d08438814310e410087990b5a261c6558041014222440d48d551b620d8c0cf8d3d02ba04ac084810b2486015468449879b9a080495791cf130e332c04787cb0169261e4c3843904021e6402980a71a0a34f40ae812b0212042c9218d0900f2075c0a451cf887203b40738d3d199634160bb81c5252d286618095b6930f0d544c38d5506c636c40d684388f970ab4bfc443988720804691810d0f3204b221cc4391a7a0d544c38d5506c606dc6d84601809e60046b744399a4608043cc95c2883316b415682b3288a35521d6c10d23e5092e1b1812a840360046e6824b05be35bc1008d0902aa0eb401d804f0f4a10643ba80e5021610e44ef8cab01de526c6c044398f4a11dc23584391b9d092e6e6824b19561e9410084191a1235bc3e5881f13be11dc23584791b9e372c6e985170b6b52c42de8017088110e6ad38dca883334242d485ab08b6373420c84391ba611846e584550a1a222a21cc2890e16180220cc45b0d321a9c34f85a90d2210e46e7424b9ade08046848155075a013c01d86990d4e1a7c2d486910832092c043817b02ee373c69e80ed0eea373421cc45f2986473a20cc78d01ca373407c86eb1995092e6b782011a1205541d6810b009e1e9401d824b1b0210e420c8dc2887316d466580ef0eea116c3d286990d4e1a7c2d48691027e143497193051ba2372c0f48439086e37342588a188b6b03bc3c686ea84971e3412588a11995092e1008d09021605543d285b51b86092c09f81e925c637422dacd6f040234243d28419872a55c2125c28506020edca0a84112b6e59fa100c16d0b6a370c1258d810832341465582011996078c18080db00560522682c24b1b020a140b681250d4e16b444887dd23bd08063c682011143039c3754419820a3732125c6250c5e0c7420c8315049605b42da8dc30c5e189418e8419062a078c6828d6f04ca013c01d93311a7a05744508774a66305b42da8dc30c5e189418e8419062a078c1044d0581ca03c41048d3c883316d46e1841901ca03bc07880eb195634f4665809f039a036a20ccd6f04ca16d46e1816d009e00ec20c88a10eea0574beb8d3c914316a422d97bf268e374a20cc16d01020efc6b785b51b8605b401d86251142374cbdf889d02ba058469e8dcf039a1c240a784190a5649ba450c7071ba908062da8dc302da35bc16f82011b020ba466581e3029200ac06d824b81f23732100c2df0b6a370c3c6828510fa0d54100824b0e8e3752125c2851ade00ec34c86250b521d3445097cd30060cec6e98dcf01ca058444e420185be088c20c824b03c6079c0ec8d3d199637446919547285215ec10045b59ade16d416f8ce305ce332c6c080f7293516d66e68dd51ade16d46c082650c4a) (ReplayFast.packedGroup 6 0x18c07280150856189431785a9044a10e43aa83e10306088c06d82df0eca5f942d897ff2b72354c2de882317321f441ff824c8ecb28ac2ba8a328873078c18080da844b1a943538224830703642d680a111222b3404f80530082490c0848a19092e12c42568b190d4e1a640d481f700c21894317875503de0f841118d55030633b46b88d5708721f143ce812b2b460d8c6cf87dd1b6510e600a84392cb1060e0298041013e490c08480a1035216b4448805b00c2019400a842b083a060c67097e50eca1e5c40e8c6f08791d960d485ad1122352c0298041013e490c084812b2b460d8c6b487dd1ad5060e00a841d0b5216f4adc8b99103e060c6a9840107fe2a920c1c015007e16a410685b10eca060c63b4b198d4e02840d4805b002a00fc31785a91aee357c6948d111bb637cc106841d0b6216f4adc8a3718ee207c0f1876507c2060c5da4acd88f2348a50cc09f00a6010492186a50d4e04ec11245dd8bba04fa3e3c41d087917763d488110879028607880e50d4a1a9c5a38d9d1b0e014c04f80412486028409d81ab044b06ec09140a180a6010404f92430f8e340c1128d1d0142570c3cc87b903f9028668192bb1b1a089468e80530082027c92187c7002a18bc30e85951b16364c23b816f2fce0284aef8d83099e50e46c78497037e47d46b395c32b7220443ce40a18b52177200ac0a109f20052321c10d29cd0ef6230927a87075b1c09740158142342400a864304d202848fc8d7530020e0a149d1b92ae101b607b8a18802b02848fc8de1070602848fc82930d4e16b42d58691002a03c4aa78d870a0a22440df8433070e604a00ac293070602848fc980f159a2d0c0b28b1900761dd40368799104a21145998d0f0aa6349c3728015035632ba00acdd72cd652b409780151a1a0d5422083bd30192c6605091f916312d0ec008d6e966714341498165014247e46eb80510a26145c6f28d0d02da56a46938d0f163314146774acd959a0282321c0a123f2379a1c1c0a123f2379c05091f91b4202842828cf119d61a643488713052647e4c0785ab086611a46f086a70d221b9c5fe859519de32bc6eb81ab037e349c6da8383021a0d7c58c8b43166620fc321850f236d343e086877a99e318bc30e85a90b5a0984678827304ea09bc1348d7d1a9e35a411997c32ac533c613085a90b5a3694133825b1af133ae675829301da02848fc980f19e21414adf8cf499e302848fc8cf119d60a4c07680391a7a603c5668d9f00a2315a678cceb0d321a4438980a11a1e35742828cf09a1f33ac14986990d221c4c69e80a123f2603c5668d0f1abb1b9c5fe4d0f9aba3762675c2931a7a02848fc980f0b5254f46f38dcd19de33ac6d182751aba376490f8535295a343a6aec275052603b401c85ad00a252443ba87830f3259ac097964f001a0d546ae9621016933ae14980a123f2379c6e68cef2a7a03b401c8d3d301e011c6d086e704ea33ac6e78dd700a21dd40368799108a189431694770aa63434286805503b65614262858e9b9f0a4c05085a9243e14d4a568d0c99d70a4c05091f92a7a03b405985a91a4e373c6eb9209097633aa6e7c10d00a21dea6e6c5050141372e2d485fe9b8709cc13582711ac2550c6d24db185124a026aac0551aa9367607880ed1945366e0b281571a1d35be028804f1ae134f60b28d0b82c6368a671c26124a64b52628d2b72b0d2e1e312862d2a82036c0f484c0932b2e242ec8b86924b35a44ca8d9a8527342c05091f9052606840da81b1124a021c07a8053008e1a64312862f0b5a16ac6288209006e07440e581d301aa1d546718de485270a4c05091f919a1342e68580a09a0f1a9435381cb038a048a628c0530d4a1a9c1048c510396048a492c5ab08650a4e05089251a16028468385a9092e48241498de5018216ac0da84332fba020c04396109a0f47e40504c5587fe088a629c1550b7131460c682089747125c2bd8a16923f125c2bd891e935732b424c8cb2924b249405091f9135506360c68d06935726ac0504a7998a629e41f48ba296371e1405a4acd8b5660424d5c5ab3022375a492c0a11a1606c468491f91bce118431684350c4a0304262862f0b5224946e289ab0ffe60346ba831b05de2b2a4d5cdc51bce0304312862f0b52361c18b82eb15922b2c2ec8acc924b33bc31686250182131435385a90b5a1a444928865301a26ac6d0969b1ab60e141b08b1a935716a44d58101008e06d4be891d4924b379c02580c11b0e555c139892509f237840b0839b0ef6343408481cd2691249627c8da11bce1a642d486911bc21c4c3738c55124a31421cdc15507351e4e3e887929a4716a49554d0ba3f23502684c5ab29d933ae8fc80470c4a18b435286a70b520164904921f2606131c28285350245338e11186990d4a16a49048545187630e661c891e99971ad4a1749199232332c28985151a15332e6ec851d1a1d23b60b593f4844b015408c82248bbb1c142fd42938932375a0c5d44f0169045e23697e68143028467580430316045c47685dd052605a408a81a703764c0c0f281488bbb1a64352805500b2150208bc0a119d6045cb4682939a12028467581a70362177469141178316028467580430c5a18bc08b805502d20454ad481e5248606ec05841179a12045c69e8d22822f062c0508ceb0086045c535818f03c2))))) (q (q (q (ReplayFast.packedGroup 6 0x35d468680150b5236841c98b850b62356ca2381392d3506260d48d7500a605e468680150b5216ac2298189253a022c6d0827f050e0e4c6ad8de7301a16c45c241899bae343434c86250d4a18bc00d80df01ba339cb718de50a8a088c28e891f1341049e07295ae814311aca61409b803232740d8809b195a02845298cae8143325c64c850d02160184a2d409b99321a6435284350136325c08580a10ade1514093851d002a107428c8a210ae6287a093c51d0ade005420e84350032327434c86250a3226ac64a81d10eaa247c11140a1995e32cc00c8c9d0142325404d84b1002a10ac35286912baa142a050c09b1932028400c8c9d01d6328c64b8061036e329c2dc835506c6511c64f40a1995e03ac6518acd196a006464e8c970216005420e806100ca146c0d08c9b012e51dc21687970f3a1ebc40b8187085e16bc8db409b803206c464e401980ca005407680e90142026caa78c95159a06a465a8ca1030632b420e85bd003232641128c9b021e049c0c484410f5a548a0c4c183195a145c27e8cb0824f026c076801919320194aa780e9192a02840d48ca1159a32d40c18cad0b7a049c00a841d00a6039435385a90d22325c0c48517196211dc94e969b194a0e1464f836107262bc2112c015030632b420e8a6b264e325c659851d0313582c445401981da026c050954f159a32d40748c95035232840c18cad0b7a049c02995850031049e00a85a9008a06244eb4019813603b405080e9192a06a4650954f159a32d40c18cad0b7a014c00a86990d4a18bc35385a9193600640218169024e329c1ef8b99078e32a418081e32b424c4c29d92a104fe28dc0c4c5b1193d049e04d80ed014203a464a81a91942553c5668cb5030632b42de80150b525f0c64f85b118050066076809b193602840748c9503523284aa78acd196a060c65685bd01ca005434c86250c5e1a9c2d496e92f86327c2d88019087232a41f08b99146e07943aa8c551709006604d80ed014203a464a81a91942327c10680152a9e2b3465a85b1192e04340c18cad0b7a107402d8065007e16a404680190ed228dc41287b503ca56e422081870afa32ca04dc0a100c2039400a862f0d4e16a42d686910082224404d9579037e356c029809f035236d49218d75021206242d88de70356349c1ef82251aaa10e4125838719de37143cf8363078e1fe409389f32ada07946d088152a79089604d957900a6010404f82252485092e6da8041049506262d680a11122026c6ad9579035235d40298041013e490c08481bf1b6a01840c48dc507921efc3e2879d09923434125cd55049633ba264c061072a52ba1e4c20d00c6039411382ad017d06260508189050a16b4448809b1ab655e40d48d75041a014c020809f24860424030806301ca1a94353830108725054adb80db170e343409182ad03d247ec1138de508da1efc6f087a30a2a04fa0c4c09b014255e40d48d75037e36d42d688911ab6018403186a70b521a446d0838106ba2cfcac887c10fe60eacab682451b8a0c0454a409b81421ffc074809b03120f24666801501422b3466a85ad112233042d8806500c6330c2de84c90b4217cc43887c12ff20ab4b2c45a1850a16b444886a70d221b943ee94268993334c66a86990b521a443898cc70dce321a0c4c477293e0054074809b0792333420e80a1159a33542d68891198216c4020806501ca125c2d08055031211dc0b7808b085e09e44098cc3103a56e20c4c0e90136005421586a50d2213240c445a1892e03a4666801501422b3466a85b103ee1a6435285a90b5a32f42d0807508ee334c2a0851718d216f46618a2310ca06340f545a181d232f400a80a1159a33542d885a90b42334ca61851718d216f43ff8cc28b4303a465e80150b62028403180e50b521ffc66195b90b7a208c4ec87d1253a5144663451980c201942ee43c988d6277a0c4c1bb1975060e2568188813706ac04d409d802a10acbff85bd2fc9026e0298041013e490c05081a90b5a224407286990d4e16a404d928701be0c0444a809d0312089495d81832dc6352c6ab8d53044616f45cc83ff16c106262d485ab2c55060e00a809d0b62027c072809b01be028494380530082490c0d486990b52355495d81472dc6294c111818319e633840c48cec8307027c943869901ca037cb718223002a16c40298041248604240d485a903060d8c0df8db91ad636cc0c4cc3d0b7a31da0c1c06100c604ac3cb879d0f5e1f14ac882291a3635dc0078c3d030d0276050809f01ca026c06f830105be28640298041248604240d48acd0b5a224403080631a2635e46b08dc71aaa33d43b2812b0f2e1e743e487c52c2e50643e5832a813728640298041013e490c08480a103522b342d6889100b60184032806301ca005401f86990c4a168424b84b1095a2c640c18ddd1a2635e46958d61192610746aa8439041a33d43aa8dc704461cc4399876502561e5c3ce881d0f5e1d8c3e2843d013a026c8eb95910a3215fc43c85b303120f243bf476599ea16b44488d6106c637c43ee8dbc830716b40508891013e286424b84b1095a03940c181a9002a1a64312862f0d4e16a468d8d1919fa3494adc820d087216f4411875507c234845cc87d104461004a5841838b5a02844488acd013e014c02092430212286424b84b1095a2c6435386990352) (ReplayFast.packedGroup 6 0x23dc31d8817127d211e0888da9121624dc40b89469047244c35b87190222150cb7c86c10dba1b5c4de89cb13c6242c49b84db0b4a0d04122888d13ba219c92348159316044447b897f102a0c7418f863b12261acc020804511be00941f1872712e622a42f288612cde24a240bc3fd27c120564bf898b1226205440b86870dae18ec1fd93e1127e542c46348179316244c088898511ee18ec35b8111003e01ec32b825712520e94364889729e625e42eb9684902b244c08888150dae25fc47b8929130a53c44b94815abf6244c4c586b70e3256b42b7897f12ba259449484db06821b54b9b48138cd604442c5854311e24f8449347dd811e319a3edd11b1cda0adc85e47cb8b121142178c29705e1122e4c98047808e262a171c5eb0a71011e088804705c6228c8d388fd0e6e24b2171c04727062662023c7db008e22ac9d3876513b9011e03b807d12fe135c020872f0fb61d5c7488047230e122c02290d91bd2194c3e5863b0e36044443988790cea19e42d889dd120a0b8c29c47db92da25fc32987cb2e7a010c023958f12b91f2e31d8111117222d4439876d0cf21d94395831d07c65acc482831f11c91eb636685792a211a1e08888f68cef1afc96b4629a4e217ae3ed97348b67194c33b4111822225ca1cdc04d073504462f58111270624ea088c96d022222d49c189cd008e16cc021958f137e4924990899c8223044402385b30086563c31481110d9e1a1a3b2c6b526351a1e39a865312fd17ae08885eb0d9e16cc02380432b1e228c8d3897f0ca61cd4314c629136e15d44d946298af215fc4e245eb8b66011c021958f1146469c0888931126a5cf449945db89024d6a2d9c97302221cbc03b8045008e01ec03e860509ae1d5c43b919c8b331a1c93845218aea5c8a20fc57b24890e362d192b88223264c0888765071a5bcc463438d80f2010c023807d0d1a18a2088c76513160e342718111137a26bc4e592cb109e22b49c189dc8223262c357838d0d36107c08889a6883f0e3434d841f0ade5b8c2d988d4883f262c357838d09c6107c4c5838d0d5e1a6c088438d871a262c3b280790086011c03e850b0a8e1594b7088dd119e235435785b3107623321c6c98b0eca1a3435688c72dc25b8c2b7841f022226f44d789dd071a272a20fc9b7138a269c4e8838d89b65d9a088c8c72dc615bcb70811113721524b7e89da82231c642d193831152228c456883910c2499c3b787ad134226942a486c709b6495ca1a88850a421664376888f0bd6176c20f815702220e323d6c64112ba543c4b247658086011cac786d7118e5bccb71856f0ec91dfe42393208ecb25744b2895712fe262c26d863b242e1ad44b9476389b652da399c4db0c7652da398c63b0e5518a634d86df0aca142a2f9c6a90a15177613785b988ca52b22d9c57311a516be0b18f9e8a8b023c073818b0dd5114e22985448b430a6419e453f80ae014c3198629063510e607c8438848711a4121451b832e0d44b49451985fa0cea21cc46b28f110b601c804b2a690f26a6294532b450df617483288497484c9ed825682e3055ca9841438b0a53f2093c6d32515026e00c809b024e06d467f412baaae361a093c09b0376026c0d5809b0032018400a842b0d4a1a9c2d68123024e050c66d8cbf021603ac6a08d3511222b343ff8d312fea34cc0df8d3906c604aca299590828706d404d4127808216b42d58caa8137006400a842b0d4a1a4404d80ef024e050cbab8d348287050c09380a114a6026c073801901ca005421585a9159a05c412587ff06fa33fc65f8d431a8a34ccc058d3f072a145c69d8c6906025494adb97c32a860702125c09b01ce006412581a9197e32f4a2c81b11975092e0b88143159a049c0508a5300320184032806301ca0054125837d1a8634ccc058d3f083a145c220960d1046004cacd437d959a05dc1be93012d410df68ea82850d321894317833b19ce5b8c3ae424b82e2050c56681270142294c04d80e7003203942d48cff197a35b48ea81d312322dda0b8c143159a049c0508a530136039c00c87ff02e20ce434c86910e26092c69b433983620622125c5a91a863514c0586e7171105c63ff8699159a1a44389837d02e2092c3b08d15072635ea125c7ff198e49cc49240a18d321a94050854082e31a4400a842b0d4a05c2112cd79072636920c4c6a5002a10ac348850a8287049c04d80ef01ce0064072801508561a943488d411a1a33446c381a91aea06246d08393028605c60b8850a8287378468686990d4a08240e98142831306a46ba8de11a1a1a6435281772fde08246e281d3072a050e6f2853f0a2a2d62093c09b01de039c00c80e50c5a1a9c0938d4119a2361c0bc80530312089492d846d02860a1494e91fb041201148ef833907ee0eda0a1c6990d4e1a44112869f0b5211b4982850d0136049c92d8de5031203bc6c380e719a206a46ba8d0d1b420e4c00c8d4102f2039c668806101ca1a6410481d1038a050c6e296f11a4e1e94111810f012251243d885752afa0612112c1890136039c0938cd1003235040bc80ef1b0e189431684c103a64a5a0c4c127013603bc6c380e719a206a46ba80191a8205e468680e50d32189435285a90312022423d846d1bce603411297ef041237140e98395300637942a2874d18762dea112c09b01de361c0738cd10352)) (q (ReplayFast.packedGroup 6 0x209e1c98170892725dc4c48c9912b625ac4b1897d129a18ec01c84810926209c415926711565cd43419345236e264438e857312aa23144be95fb081a5b84b14893d052e23d264ccc991311123e01c803f091d32664b1896b129a124c90e932089a311c42684c9785020eda64ac039007a00fc86696091d05324e21a8876892700e401f8647092531be0ac83912ef5319e5c683e715f1318e087818498ab0bac4c24c5187265032300c0ef04ca31843004c3daaca0d8c3e2879d132520ce132839306be51ca0c6c6d10876196c2be848309b620cc24d401b803606325dac01b25412e8e00d95849713006cb194b8780365f425c2c01b2fc1081600d8204968f006cb0a4b3f80365a1a599c01b254d2c6600d9634954b006cb1e4a9580364a72535c01b239526c600d89b09467006ca6a4a2b80364dfa511c01b26f9288600d940889d3006c27444eb803613aa50cc01b2605285e00d92ac910f006c44349f3803649724f3c01b24bd278e00d924293bb006c8f74037803600da045c01b0115276e07580ef1c0d2766132827121d9275e15a82b11ca5274615989aa891339ec15990c4815f02bc24449cd80365f844bf49cb8e425c2a4e2c191081a5ce24dfc25d274209f438a484980364dfc354937d07b205fc1fd8848937b1a9434d86a10d264e124dcc66d0cca09624dbc01b08ee4a524d9c159027926be2b8950e80bb00ec02e47e7872a1f9a1bec0eb06f905c608781708f9f099c3e744a38afa128a396c3e70e591e063548780935700f4bc349a78aea4fc24b6c6b512d9269639192cc934311e46e5499d8e5e2e8a4ccc0f52fdd170635785c093270554a5d47c7821a55ca256c0f90959121e22e87c680fb121c03e404388da010a4c5c2632c2d2616074958692ff1afc9c549798d7e535a1c0c6bf07010e1e35f8386923f138c48f49738d7e4d524b6c7192e6107fe38e81fe92cb1b849a6495d8d7e4772304c7190c11255e38e96d0929f18b4a89494788f257fa4a2c0572b011f4e13487d2927f15d4308493b8c7a58c249bc01b08f60a1c956401182aa042c28e80112a7524d6507893393f60fa44f6460d8eda1ff41a194d30c1a0f32498c01b2cfe0fc435f8139032a46f4116925e925b1b6c9f44929a8364c6a493c01b0c5e5f8a492c61b0c4213123f2c2650fca0df248fc05900aa156c36d85409233145c8ca491380e201bc104490ba6424c4444d4905871e2a6a1e4c20d079123f625f84b90c691f9e17382650fcd0e1635f838491ef025c07487970f324ad43d787b92852061c2b981fa91e314ac9d148eb8dfa1bcca5f48e781ea4752472c16d0292053c29b94be91bf3a2c22f8e8491bb0ad430048d9892e2e8c50b85731461235600d95f891a703a432148cf81d23142466c15f0402480a008c79110220314008843c918f042cad34897883a1174217488d84f605cc1b883b690fb00e4073876a895b12b406e480d81da3a42202c13d101a101243bc4e30db64b3a438c43b286921a62df88690935208e06c866f08124d5a38dc03b007238422c1ca01141619544fe847f0c7a208c508871b0b0653ac9208a09117220d443988710db2211c33489ef238a5c4c5034871941627f431e8a11248222e44398a0d2d72281a411ca0b140221c44118a0490e322ac5038765141d208e2bb863d106a208c44d8a08908f195443988352789208e41a88732d7a5dfc409c47f0caa126a3e5c6db0d765eb2343d3210ae2499c42a97448cef055c0b18eb4893f03e4a41448b82da138435f83b686cb21f4a1186bf09c10cde0ec934a85db00f4a0242e18d7e0d341c3411182b604fa03ec2a501ae02c203dc2a3062501e600d808b253a0a1c3874047803604148e5929d0e1d011600d80552585010e296893900661152020c3912ae1008601c80ed2c25007e30d862b05b5006e020801b022223dc49f8043003e01e403d83be803f25cc02080470222007c03d825700fa25fc4c988f712521b5c1a383fd008a0e7c94989792d0a1994383874f08225d94010404580fa044447b801b008724a44c58973008601141bf83e32f0230d203ec041127d01de61a929123510086088801f004201f4b3687cb2359010633b801b929e204c4ab868705c201dc088807b05da0cdc03e881309a2006c06f891300820d9418f88230566122c70343658c960a3c03b811100f60bb419b866308fe01f440984d11226010c0228d891f1a42e46c2836506c60eecb548881115619e439389e685c30bb447382e111d5122e08880430082007c0228e1f1ca6399c1b082e918c50bb624f891300ee01f440984d10036044406f8079008601ec41182ed1d4a0d841db8f0485db127c4f3864712261adc38c807700fa204c26888d909160bac17688472e3a228c3924847822201dc03d833b1b09122e4f386470916244c9f096e51289208e4f3864712261adc38c866300ee01f440984d10916006c08880df008a356477088d9263622ac45186092e520bb44a2840d218d127e4c582e18c7a244c38c86b70e4a18f4331847f00ee01f440984d10916006c08880df003e01ec45588a3106a21cc33c86750bae208c24f8ccf086a5c74b7782e104b23bb2411c63d0222007c03d82e505d25c7412b8d72902b1adcb9a4813808e264c463898b0222162c40a897f0cd6244c31d8823108e0fec4c286d71026) (q (ReplayFast.packedGroup 6 0x11525b9c15f02c63cba59ecffb2036405c79f80f116792dae75d8e971d722cf6028845d1a1d2cde8bb90c70b6245c2596d62d0a152cae36786cb0d9a2dda52ec1eb03de03642c6486390c62972579caf303d6033c2c64b2381ee022a590c0ef01e203ac72381d31c0d2c7670f80ef1f192c4e7f58ee520b240dc868958321b528a67d18f691ea23e044138f44943f287c5148a34961f387c0768f6295ef194c58e482d8c7a20b4a714af3aa2a07d40f780f5011500ae015835295cb015c13e808a8427084c11b4a278bae1f2a4ebc9d7144d2b6e32b86550ca22b2a54cd58f14ff090c43b457f8afe15d42bc8b208aff2cb42bf8b2294b32cf459b8571165528a6b8a8a2894ab16340e98924949b09d40b1979b0761087e36a821e948f0adc2d88a6894631b6c9c84a27a1860acc73b4a1f943e28c42b88a26943f15e42ba8a1e948b0adc2a24a2b9e4a22847484a238b2a4662452d10122964354452901e93cb188c30d89e490c7291c2018a54880310044314a15807e00f401c8e50933b0bac2a2493f987624fa4b6c033006a0d4a4b1c99d0aea28523f2c45d0fc924fe61c8c4718e917d62d884650be9245e4269320914b08343e7486394b20ff4526440188020ffc522485b8c161a0c2b448498d6e0f9c91247fb8d7e04e49e9837f0d3a0d2c1a7870e8dd3166c452872a8d274824b73466188560052322c07f076d143e363923110c24f7c2df850f0dd1065e1a8819707b5184689b9157071e43ca307cfa51f2e0e3c7bd45eb874a1b2437645cfaa2e173c12194890a15157e2af82568bb710c42b0850a8abf09ec13e870e8a3f1b6c270855f0e2513d6043939689b3145428b8e4b095639121c6c28305120e121abc3f727a50d1635a9316853f08b414f89e682270e340898357068a13645b48ba1068e25b4605435b8c7a5202089c3450226307a1acc64729ca4c82089c345132e0d641ad83450d5228ac5fb8bc92642213c4568a1103225e349a18113161910160db81a114450e361a28c1e86af0d5c1adc4e3068a2faa1abc345183e0d141ab8c0086b30d146004357868a2fdc2b8931517910d1627189630d260e341a283570d9a2c3c5728b2086af0d143498aff09c6258c349838d068a15d41ac94d906ae2c9a1acc4d926ee228c48b8b170c761cac1f1884918cd0d5e4b1838d0aea1a4c1a286a90bb6536491c86610e720fec54c93c915ee216c579434592c60e343fd8c7d09c61aa426c86b7068a2de43088c5d185e15e4323931b278e22a445183fb234e1cd43078661111e2b6c1a193c917550d164b1838d18fa138c26c834506ae1b3462c8575262a30921abc6b7127e0d5c2bc8359185a4c6c45488a3234e1cd4307888f06822df21acc5eb2e790d5e35b8358868b258c35b838d09c613649c188a3234e0d14b9e835706b324fc5ee435789c60e345c18962868b258c1c68c7d09c613d434d84d917064e0c45191a7115220e432086b7127e25b41a08343068a0d5c5ee8579278e196439a864f0cc22dec2e684350a46147c0ad840486af25b41a193831156218c45486410d6e175c40d864506b20d6c1ab8b1317520fd453f4b139f561c1c7cb438d8d26258c27184d916250d661ac838c96272f7c5b58b2d1626176c3298b3a96d71adcbc98bec8d272dcc271869316d6258c5f68971177e2d742bf923910b62e541f9884896e71a4c2718bde96d71b3c3668b748d27258c27184d90d2619fc36786cd16d64c6c4519267268a2dca5c1c6cd17ba2eec572c57526291a4e4b1869317e2136449f86b50aea2b945e1923912ea2d7c498885b17352b9626c857526ee228c34d8bc30c8e48e439587350cb20f8c3278ae517362124b67897a95cb216c1f48a568d27258c26c869329b224fc35a8bc08d271fec4b18ae509da1a6c3498b8309c65cf45ee4b838ca618ec45c88730eba53ec3864ae589c6136460a8ae516f319fc366861118b92b965f994d9178918462ba8611265a4c54613496389c61364354896316f22b945e34b7f87e6288a5bcc5790aea317a572c4d90d52138c4b18ae5109e4d145fa4ae589c622ec5f486cd0e721cd432c864f18220fec34d86a92d9e4aa451593c292c731946398c310d9a2dfc2408b79109e22ec9ad87390cc20fec57293c925511fee65984d90d52138c4b18b7f0ff622d445d92490ede5d145bc4b7f8af215fc6394b7998e64ac461847fb8d862de4639857f0ff61ce433083fb15ca4f245d9818117052de636185790e6a1ce433083fb16f22b749e48b7e96f31b0c2bc854926ee4b424b1cc5f185231949a2884f1176258c65083fb0cc22b549e48ba703022de2659c4e319662f745f686af0d8615242bc937899671abc9c484e30d86136449f8bde99630ac41ae8a4e995b0b9c3ef4cab821e055c1e3927f03f10176159955a801702440c24009850a0a04012400780160024003800500ba51921c0c3810696095a3f3c7e72b7532a60739558994b00e4077927a828301340a0845f2651328636185750e6918361f3860c99375de454d83ff15513266afd96f102952626087818692fb2f0c18f8aaa92ef039c95b88a0889b1b642ad844d0a82076c43b49638aea22ec39c88bb0d9e15d439d8b6292b7059c3bb495584ee5b2a49ec0a5017d0a7e14f80bb031e035247ac4c108f253323c9c9850f26091a1b4c71d06d1) (ReplayFast.packedGroup 6 0x9dc90891d328de173416f832b02b226cc69994770f3e1fe41d886e50ec202643a7930f235a0c342b78cf70382353c07880eb1db5353e085839b08b6277cb0090a499ef09c40ac94770f3a1e143f18797256a013497d84350356066c0468e9501de329467580b728960abc6dd8f0d0c32505a4d9c15905be04e41aa8f6701e226cc0d58cf71e9e0c34c0b8eaa93673ea416f82711c46111e15a8cc886574f4c09c837f24221a748e9827704e20d2c4bc939506aa0cac0af8d33025e1e7c3fc83b10dca173404c87610e9e4c3c8d6902b0a6a054204cc6c9049202645cf8b93172a53645c6432ba4221a748e985cd0d5204e47a1893904864ec2009c013088e06dc09c8fa100ae4f4c1bf91390d3a48448e9832b036a17348038e73056a03bc675808d011e02445528f072082112cb134447836e111c009813927a60dfc8e981b5136604e4a3782df04ee06d41868d4f28ee1e7c3fc87970f5e042c1a5815904e20d5469983b10dca06843b08d57261e354c8268e9501221f7c15a91669aaf0924827800b1d29353e1388fa91c463aac521c2b5148526ce0ac827102720d540d08cf728ee1e5c3cf87af0ff234cc1d886e52e2226ca67bcfaf1e9e1fc60878c6e888f004c22381b70d7e04e49ca87f102be0d54097879d0fc600ec138837f065651bc80682df061a3afc02580eb24f6512c0da8e308fe333d467b8d4f1e85111e1388013088e057c1aa812f0f3e1fe41d881b70fe126ce37282490eb23a5482780912d891fc6372813906fe0cac8e997110dca355a223c1391e863ebc6aa8eab05d60cac1fb81b31c46151415991f71ee90cae0b5805712f20dfc0a4814d04ee474ca37820729b6111c04540138656004c87781391f4251dc3cb92b506aa0c744fc8d59227e1fc44d991549aa7040c27a820893674e5420882df082a04e47d094770f3a1f8c3a081b70d7e44e44d9820902f21c4c3b049b381ca03ec19482b51ce51fc60e381d12082592c78347c9812233aa009c32b002651dc3cf87f90216056418e89f906aa51cc1d88393221a091e3728760802704e47bf832b063a27e41aa8d531f5e0e4c0ac835507561fc43e487a3272a04e44d98013021e091c7a782df038e10426a9c39302b2354c1d54d59872a50326a9c7f10f920b9c6cc801318dd0cae9ca813906563e847a1816b02723dfc67b8cf5063a355475582e91a7e3ebc0e6814f0292356420a4d3f87f60e3c1888a9a865734fc9ca831d06aa0cac80390ef1aa60b9c1fd8d551e0e0c440758aa92e8e070c820810d2b0e51f40964d5582d603d49d4441999362afa195cd3f063a27e41aa815f025e1e5c3cf92b50ff20ec43728d55065610643b0902a88331b946ae816b0e4243e46e38d5f0396070c789964b208d0cae390832b071e3fc40b584191abf053c0a48d598dbe0d349f444198396070c77784192071355637293951abe0e3c6aa8d590829357e3af910c9a7f0c744fc939506aa34fc6998d529abb05ac0e6814f2f064a6c3b0919c9ab307346abc75f205535563af917c9aa71afc6d28da7227e401c6a7c16b039a10540a781490dbe52fa69fc31d13f20d541fd8d33200e43bc173816b1b4e369454d8311039634ac8aa4d3d8f061e6c0964d3382be52d40974d2b8d7e05240a784e1069a139c4e5875e94b33d9c1cd8fe48aff15fc52c4d298aca1434a3a4d2588da14b4691c16f0ac93486028927c9a3b33642a28cb8943b0e44ace49638ae615ec5fb48d992c6236450e4d1b85d2346615a85449a270b14b554d11809e012c7664d0d80a2013c82f49f993f23434139826521dd34364fc90e104d244524fcc26704ea09c4874489784ea5862407c80f112d27c627a814890135b241e3879f10120fb2376d3af006d100e1a88780874f27e420189f087330e9c1cc815b0dd9340e214806f154a02c4a33862b054a4d72008c499002133f6048808f1d85333e7aa906320be333c82e4141872a0502679c45f185933c615b8ede99db475410481790e2133ae9fe80b48fcb3ee47d987e51ef9338680d90051e7e405c028845d19ab057c3bd4cd39ce215147824cb19f3a3e9c7b98cb11f19330636b974d19821624332845699a33b8461e8f0a999f11746164cc78c363302661c8c722fd30b624c8c2c99831d340ea874e997f10a45524cbdaf6226768968e911e4a26748bc47db84da09c485e44898fb6395c2444cbb8ae61204440887f105220bc659c4910a8a1282340c649051e1c6424186630d0221e442688ab251e1a0c9de46818d121a0490b4c7d848a170263ac6550906126c944973498e7220cb5e4c5d8d5e5bf2342c47109ad0fa622e803f2b610a461f482910c921a141e64c5981b219bc2079338988f46b48e181e1082130ee0bb810311a930c63298c3098731afcb844c3185220fa4a7b4c2f89c615642854bb580a62ed2616c0e7002130a623894a2984f05840b281671eb13096316862509892f0672182b320a52ece05380ad062d14ce23381650b2a14ca5d5c03b28d92ea6b1d94ec9707015c10b8b7504ae0cc41df85f7011516d63e4881d0b692df60b292b2904b572427186aa8f1320943c442ff841e0bfc23a91f72ba25a2a5bdc1192d212de6228936909ca142a5bbc517021620fa431c57323350e06a37827d070100ae016802a880310044314b75842e096a4b6d30512da)))) (q (q (ReplayFast.packedGroup 6 0x6840da81b727a61aa41be8f9d207e39c489b810d1a7a2372009c077002604e47ce835520f6057409787990f724c340fc401380ee004c139813906aa25ac26683ab092e14241fb81ad0a3e41fc7d18e752086057401d83ad0f2e1e7495a8785077a556c8a3831f0872505c784451f875613d413986bf06aa1d743b087210dae1c4c2ad84f909da56bc0408d5f1ae235a463784dd0a3d35c62d686a704660e126b4c7211ac31bec0a64d5f99ca38647cd8c391eda35762d882b314d1142603b896b02720d54284907f1f46137473a4509a7a61a744b58979099a125c03b83ab00261afc1aa85090ec21c4c6a795af01f233d26a9c5712d1133d628f84dd1da250cc7ed44dd82ba1374bde451f9c7e38ac0ae8cf48a134f4c353869d0d4625ac09c81c1075613341399395063a1afc7ac851f1f321d7433596f12b5a5abc25885091d3e0bac4f7451f827225ac70c80390a3e3cdc02681571aa613e497f8f9a9aa704e479b8157009a3e7c233927c877b01441de4cf781d603bc7014cc994ce0c7c5594c6fa0f223e47ed438382ba0e0a58dc1610fe3119c0978bab0f3a001458d43ab81e203bc71f4077802609cc09c86bf06aa0eac0af812f0f3a1e7c3c287f900ee06840da81b727a61aa41be87f111c33a448b488dd209901de1d5815f06aa04bc3cf87f900ee004c13988e10fe24292470c3ab02be0d54097879f0ff201dc0098273272a13d426688e11a660ec404c86e50dce12f4af090a8949b1bec6a7496b82721afc0df8d570d524f4a4a0ce271c8623e6232839a91c3057c1aa812f0f3e1fe413987f18ec21b941d8442d823205321d5c077002609cc09c86bf06aa0eac0d081b5036e4f4c4bc869d0d520df47d38fc51c3e3d3446e87610f061b946a787f51e7e05641d8437d82060df21d5c2730d7e0d547b18f6919ba336c3b0875d0dca1b5c389856109f213b4ad789df1ebe1aac07c8e1108ca0d3474c8d4f1e5e0564216955c86fb135c3428d5285bb3d343f88fac848f119caaf407786aa03c40b1837d06aa004c123939507ee0f8c09c81bf04e603c403b816303f21eec4b587f51282263447088c912ce25441d583b104920c7c1ac88f92dc2257a123c16301e207dc009827302721afc1aa93d306fe1aa412382dd149a07046ab8f4d021e209c63781f91efa3eb43db946f256a0b7c18695871d490b76097839b0f3e17bc16e4a4d809a058c078813906aa06ac0fc896b82c609cc3dd87bd0fea0ec437285ef0ec232947124247a7a61aa40b180f103ee04e435f8355048e07046ab8a4d1e7e25ac7e94a4d8d7e04e49e986a903ee07046ab816306aa1fcc8268fc512d70434b0047f38d7e25e49e9869d0c1f353c3b0424782c603c41aa837d27a61a7409c837f12f2004c1399395048e147c79c8f3f0356133470682b50c1e3ccc02b921123a651bc2e682df08961f7c0468aa48c1f1fcc0cd808d014e183c3ef47f383ba3324307c2e91d2d147e9e986a912f24e540ec819b005e33da123c01312f24f4c34e816301e209cc9ca813906aa091c79c8f451e7e06ac3b0875d099a383437296f1056a0ec40cd87f3011a482a123c31d27a61a9c351813906fe25e40b180f10d7e0d540d5896b0a3e075c0fc87bb0fea183c1d882471f61183e30782e705d63a6a28fc1510292147c27a87611f89183e0b180f103f233243dd87f5075655b430782b51c2925ae02a86a90d3a48448e9946f0b9a2ecc49c8aa508424ec203bc16312de29344b585ef18ad004e009807720fa03c409c8fa114a305741aa837c80ef01dc0ac8271002604e41aa8a511ece51dc3cf87f907621b943b090ae94a303c40ac8a5119eb042cb004a5181e2056413881f90f761fd41d886e519e9272e17583a286570b7c1868edb01d6561a03bc27100260d5403b815f025e1e7c3cc87f90f720ec4372876114a242ba03bc013065609c49ca813906aa3d0c7b380f102c601dc6b08f7f035a3d3c52d89cb1f5d33d63b08fce939704e46ae80f119ea1afc208841505be357c6b38fc709da272c9d14d678b2a3f2c3a38fce94b7058c93c956c80ef04e47b3816304e20fdc1f1835506e63dd40d68f4f037e388c02e809105661e0c3ef967314b6295c52f87f500ee0ec26b0c13906560e141fb91f69abf25bc4b588cf18ae3aac22d937b1f85357607881e31a7e3aaa6acc1d924c90cae009813906aa0cac83e8fa1136703c43bbc15d06fb57ac097432b802604e41aa8271065626cc0ac837d0eee34cca3b83930f3241943dc8a508eef3dfc7b38f4f072603c40b8437d84e204e41aa81ab06fa34cca3b83930f32419472f87b92f790df60ac804d04e23dfc7b38fa91c460e4c07882b5007247ac3bb87f708b61f8c7e1837d09ae03e475549b380264f4c354869d12f204e435f89b30382355c8ce87610e26158c2ad814d2041355e4ef8c431aa711dc2854d4f8e26158c2ad814c9a7f0ba4c0b49b38656004c13893d30d3a25e49ca831d06aa26cc0af8d33025e1e7c3cc87f90f720ec437281ab0ec2026474a8d3f015a19ac2669203214902b63a681e10336104405380ad062934fe37287610e9e19ac2669105071e45f267bd59702924ec40438432936725e409c8f4313660524043807f09ae3f0a4d9cf7f063a07640eb8faf05ce34fa195c01304e24f4c1a5869d02720dfc4bc939506aa) (ReplayFast.packedGroup 6 0x340df801306da0dd41aa8671007623ac0d68d0d125a09cc27b90352152119c1b3492da066415c7268edb021a0acc69e8ca891d719c426c80e514a119c626c807f002600341b681390ce23da466e8cdb0ec224b4475814c8ce3136407c80e500fe04e400681bf099a125c009836d06ea06b43388a431a1b1d845b5801d2b1e05325b5d1f913a1290e1398f511c4a3f247bb84f7007201740b2846718c127463ae87610de61c8497546719e9e388c7ba8eab00ba513ca1444d9827200340df84cd00260dd41fb86bf06aa290c26b846b08e230bc4e88b6b1ae6292c097879d0ce203bc1938a631c4e13647244b6b93a226ce1aa89b293a3004c006837509ae11c409c81bf07ee27447a98e111ece35747af49d189ae11ac09c84710d7e142c08996ef099a19ac00683f700260dd43268c330d4a1a6c35081ad037e285422d80891486125c1f1835501e231bc24984b109521d5418593a1199227440268b6b18b309cc93e4b6b9ace3f1a249cc6f01e25bbc1aa87e704e60fa424987610dca03c418e856f0e8e4ce49d0930719921cac456876f0b2e2744026965b24f61e0c42185530a2e3d2c70e805d1ee127467068f3113a23cca525ce4d01de1ba2521c1390d7e05b426b8471003a30bc0a649f181d603bc6ff47e781e2388c7ba8eab16d6062e159818b2be11e1e24b80c51db23ac4acc8eca8dd3415c7f28e4d04d60acc3c3839a8ce335cc01d8273077a42646c48fde853f5b8c06f400d82721afc266800d02060df426b86a9022601d4044846b070e101497d821d2dde19ac34d8013063a47542c58c592de20a7c0e884cb260e11f4051881b0bb24e0c3388b9911565db4b8982971495028e534831f1569019602580650f1e4ad43bc887d007e386a032d4292be2383a006c01302720d5405181c1001a11dc27c84d701ca03e402d80650dd21ddc03b82731fce23e484a46e99ed23f3c13984f71e8a3edc257c157007e4bfa032c33700ca1ddc8468edd210e393c1758d1880cb0c74bdc8ead1c4a34647d5405b8e121d82006c0a3099a125c09c8355001a016c032853327621a1407280f9095e1c6c7b48d831aed14ce34d9223022512be4d980f11f9e09cc6868eac80cb003409c80a3038213d4266801306aa0cdc3f3811327621a1407280f900ca3da4857827309ee421c8548e4f02c2119c15a8baa80cb1ddc18e806504e638947d58ead2f72290a032cb6b095d016e0068139014613341aa84b10956016c032871b1ed201dc3748d8280ef3f948428edb1c9a03ac6be406581e2019401d815d025e1e743c280771d2a45bc79582b5130d01de13984f7077a49ec233919080cb03c463784f71c4a3f3c01c827316fe49f202dc139038204640ed89f0801b04e405181c1099a125c27a801306aa00343ae87e700ee1d043b0896b0a661c6c6af8d7704e6360c032805b1399360e1398d831db23ac46c4c4670735360e139804b139a119c72490831fc635f615a8d79811e33aa6bbd0ab214e3f9428a8c529abf1c6c7088f671e5e3d9474c80ef011e09cc026815b08ce55224b5c0f9014e0774adb8685081600740cd453381e24e441aa877701e225ac1398d0d1d2e37ec7538ea9009a00e42994d0d98de34346794d3f954a00dc10783869a1b31bc000808f1396119c710449398de5bbc2498b7f13963a5c7538ea9009a14ce28a85329397012c93e496b9f963d0c7e385151ace2f7a03bc4cd001a01dc3ae49339b521d823f3c3372bf610b2257c0f11f8e3aac7d781651395003609c80a30382133424b8013063a1afc1aa84b1095e12ac499800d00ea022422d84710a16007434d81130b9a162c3a3896b005a02345d982590fce1c6c68691f11a7e27366b9812f0f3a49ec65280eb1bfd1f9e07887e6801b004c09c80a3038224cc26684ab095e12c426b808100de039400682730272070424b831d06aa1d74b77858b0e8e1cfc99c89cd09264e844b5808d0fce357c69fc1c11c224f5c69f8f5a9abf35cc0978d5f0f3a0ef476a4d7382c205547f14d5fa90a04ba69fce99056a0bac3ef47e78eee31bc67987e71d2d33ce8f480c498df055c0b28f4096ff119c2308fba92d725ac0cd49cd806610cc00e496baa32279c4e6493389ea133419b95a92bf61d72006c0e501020c741aa875d2dde162c3a3858526722dec9d0896b12660034a848b6b9d56023c711496ba3e2429c84d845f14b124ce3bb8fc71efe3aac0b282e90745028e00981390d7e277c6ab869b01464d62374c0eb1db90fa627b80f1028205741cd8d0f1fa905067a88f451f923ef4ac18eac8147133435f81391aae044c33589df08d65bbc3548387035601d45bf84e70d4a1a846218c2f08ee116c07f849709ea0d540a691d3117e50e4ad284cb0ade162c3a3896b04e60c74a1c80bf01460c54983893d0c6e0234664814107d224cc37443e9807603c40ae954b07362dac757414187d23d947af8f471e5e3d5474c8f611eba00fc0ad80eb028122fe14d80bb13cd0fa607880bf011a0fa40ab88bf0fcf3a843f38e9a917f055c07883a32a960c7c45f43e99e5a3d0479d8e971e7a05941f4496b92d626cc8f88edb01d629624b5cf4f1ece3f1c7bf8eab01e2059469f451f9f9e34a481545099f9e464c8d0902b233e3a546798f2a8757576cb2140778ec219ac6d4401382721afc1aa80770026)) (q (ReplayFast.packedGroup 6 0x28041ac8a028fc330cc16f85d728d22b94b2a81530fc229a46658a7715022a1453d96bd0caa32ea3f0c325064e1f823f8c12f0f3a1e7c3c287f9076241ec738903f00ba42fa3f0c7e10fc704bc3cf87990ff21ee41d881f920f51f867b18f4d1c3e3a9404883a28fbb25ec4b8895312c25eac4ac443f854a4c2418a407f8002004c000813906fe4f4c354828306961a9c34e86a312f24e54006831d06aa4ec423a9575175253b412185ff055a00a4017841b0b761f8403f875d2cda19949dd87e3033634ac0e0854102060b7c3ee843f02c2057c8a447e3819a103c12547e188ea17fc2dd82ad048651a404581530eba59b433293bb0d2608140d0816b0a8210fa194c7e1065110fe16f86e5087e36a418687dd025e1e7c3fc8cd304e20ec23eecf9d1e9a387c1388b4c887f1d1c2c7849705ba04bc3cb879d0f3e20743f187f9087e0ca407783b11ce110fe0358271087e451216ecf9d05ba3cfa349c1c102fa066c0ed96e2801b000400686738e0e1d82195c22d13cd0b460758ed685830e6c7f08fd302ba2cf20c5c0b9154900160098004801b06fc000800d00271c143b0400d8002001609c837f27a61aa435182830d4e4ec423a8ba92ba217fc16082d10c6a19943ae4001863a04e41aa8013000a0cac000904d0ce63f14748810d01de04b43ce878511c255641ba97b080030cac0008005002604e41aa86930ce606dc3c3805b0ec21b94006818b28ee1e743c287dd22c63a2c46e90488fbb51dc3ce810b02aa01341398467107e0e6c652851501ca3a3459091d483170134139831d163a3d347d38e1f1f7e237401c846702b63182006c2731e7e38bc00680ef03151e86326893c8cc31afc9d886610d551e1e3ae87210ec21b5c1d9805b02ee1e1c2a993b10292053410381cf08d221da3c3c1772a5d11a602c846901151ba608792c08d270cac002801302720d548258fc3021a04b43ce87850ce63a3c07788dd2ab2459c159837521ad19ce0da800086570684000418ba03a2c6c717400d9c5e0ad48054001800a00348528001209a0d5409c832a8003001400690a501e20004009831d02720d540d5919d04e63f14748815d025e1e743e2867306ea4364bd8822b000e062a339c1391f8a0574748827301e20d548b484f9056a461c0038465175512be79f8fb3009a12ba249cb7523a60e1a03bc721029a1d04a5f400d8002016c0094001800a004c09c8355000219cc00690a500ee0dd40d6904d0d2609cc7e28e912046466423394ac80ef42948ce82731f8a466423387dc801b19cc0008005002604e41aa807703820dd41b6849323fa1e8400686e91ecd124e1aa80f1092609cc3c3815d025e1e743c287f10736119cc07846513a2460a3f8ce2f1fd201747e9478784e603c47a68e1f1f7e3cfc7b9803908ce596c3c1805c89273f0c249879d0f0a412c747805d21ad01de009875d0ce600040028139035a1e1c8fe80770f4309cc7f08e471ec603bc1cd40778d7e0d540068f6700ee29645258053014e47c41b791d3041e279c8f0478786aa1e1c13987a10fba119c26e8e8a8fbb0574097879d007603c41cd927b201638bc15a80068f4309cc0788e1f1f7e31bc79f803908ce575a3c3cfc309ba3a3a339c001000a004c18e813906aa0cdc85280f10ce6070482683750d2609cc7e28e9123325ec40ae87f08d273a547e783ad0f3a1e1402e90de8ce700140098001066e4294078813906aa06b433982731f8a3a448b4919902ba0ad43f84673802600140008337214a04e41aa8e9509ba3f3a19bc16d02721d74390833703820db43b086d70aa605349f486612b1d154e35f801d0cc252fa19bc16d085a0cdc08c84e32bf605249d881db2cce1a4a000c00502720d540d58001214a4134195c0f12ec63f12000c1ab000a004c09c8355065609cc0df875d0ce600047f091fd1ec6427c840903102aa51dc1cd87a1064e211440490890e8e1d8485086e50a2a154a000c35501e21ddc078872104e63d347d38fbf19de3cfc2339613007e00f40008fb31ee632ac279837b0e823eb2339c75d0e421afc339432b8356001400981390d7e06fc3ae8721065619ce0b6867309c61b7c9d8842b002a52fc0a4858904865b9a195c00d06aa3f0c2498797256a1e1c84291fd206635cc52c826b23e20c9482b880928de0cac845478789261e643dc800d2f7519ce0b6814d069a0074215801513a119c60ef975289b3015c69f400d81e2428a002c00d036e0012252c12f132605848134493825e264c0b090248317179c5d54005892604e4009800d000a016c0c58f6906ea0c741aa8367215e09cc76e90591c9e5ed4075808f016a1e0c3cd87c32ace04b20c5c9b30926004c00684cd000a11dc02d849706ea04e49bd80f11eee3ab4712808f0315124e0df800c86cf11dc9bd4005899a004c006837502720d540df84d901ca03e41b384930e3612946b98a4b025e09cc3cb879d256a06b43c3800519fa27342338e48894b1c6c7978f531eca38447b38e99009a09bc159846702b61f72249c4d901ca0d543bb8367099a136407c80e50102020c09c800d037e125c009836d06ea0fcc1fb83e30d7e1f9c33981ad14861d743b086f316d61c84335850b142a563c35284e50c9a19c424984ab094a51ec0f687550c6a0c1c208467188ce11947da436789b203e4072807f0272) (q (ReplayFast.packedGroup 6 0x2a609c8ba908ea1afc1aa8d57287217fc23a831d0cd202a412195d1098a03942c6893f215a1ddc7e6432581320c9400044a7a35a3974271869b0d525ad4b1b89e700fa163a192c289077e021cb3e40a988ea4a04aed96cf2c9202fa04cc0a909da0262067c66d23ee518418a4099819e06dc04c42ddae762a92066c6272775026606783f701524e54006800102721afc1aa8099019a1b942b192f30dea0b7427f834b0abe0c9437783738cd65d349f54325af8e104c64d9141082a3ec2066c0cf001a0fdc04c93070c760f8c00080a908f64e5409c81bf0e5622ac4398325019a10448e185fa864b4c1c31d85d72d7a0f8c06683250d3a0dccbb284cd064f0c74bd88a60864b1afc1c691e10c0503361aa80cc861f25f452f41f3863e2aea066d3072f8e104c64d87f122823ec435782712c3a34ca04cc0cf000202a423d800d02720d5404c80cd0dca158c97982dd09fe07cc99284f9037e06b42c7807d064a0dcc1fb830e864b135c25584a700de32fa0f9c139019a003497983550dca02640f940cd8132033c1fb8001015200340668373037e4f940409469061f0c74bd889ec819b000405481390f9d026606783f7000202a423d9395001a04e41aa84f9037e06b404c856325e61bd43f184ff2c6e0d340a68a5d06e61b9416f8355019a020413e9469061e50dc1938325145103361a6814d063a17fc185808b019a041c0f684cd0956129c68144ff88f60e3427f85fe81331f3c34e96370fe2307404c86c316ba2d9c5ad94d916a91fc660e8c1b14de2e746188b648fc733ec6a484dd19711f3e23d838d0c090ca6b8094372ca90c3e2c6893f1149029649e80a500de2a92183c30b0bfd0b7667d84151b590b4e2fd866905b9033e00080a908f64e54006831d02720d549e9897906fe1a7414183070dca158c979814d061e033c3e782ad0bfe1f8c045820505a6040c07a841106511f8eb67861b0c5606d416c47e18b22287c49a916c889723ec18f88e2819f0c3c006830725e602a42b186e5000204e41bf828327a60d2c34e897908f64e541aa87cf055a17fc3f081c1188e033c0f9c591143e454c20a8fcc819f311c209814d03e60ca402986710116033c21f4329863a0c9c194844b06422114bdc41f389ae133407c866703e612aca8b47e1800202a423d813906fe0a0c3e783070ac608742eb80bd0116263c40d89748f9f00343fd83068ddf13348a78fc513b22112193c31d00c62c744228cf6861f0c3c1838001015204e41bf847b050617fc9e9869d001a19b43a6963705be4bcc4bc80a90ac60534372800102720dfc141834b08f60d54185823301160ab407280bd064e03d419446739f3a39c47828d7920090ca6194844b9f46402473a8d791e110ca61388329089605647a2432781ca25e49ca800d02720d540e08671064e163a225c27102be0ca2223c58d087f24fc8cd430f800202a409c837f08f60a0c18e939512f24f4c34e834b060e158c18785fe864f125c21f83271f5510fe67a841584e22112193cfa31ed238941388446864b4134bb190a4861f0a0c09c8669061608cc0458313040a0c3a189c0bd05320b6431081c10626041c05380cd03350c4e33480f927b6479420a953303c25332187c41501ea4f6a185c6692d9d0c1e00080a902720dfc14193e484231a7433496cf08962c6499940a9801a000409c86bf01521c44596869d070a4f4c1c683f7175102a6000800d272a04e405486a909c60e149e983e307ee044c0df81ad0422138c34d96370cda47b42c7807d0bf61a6c72e978b13cd02a60008139276210acaba837f07c60fdc1848139000200349ca93b11a1255d41bf83f7037e06dc0d680a9070a1a74b1b866d060e01f44f684cd2f5d02a6326957506fe0f8c2158309015219a42fd40a9aaea0e14351847501520c1e2fd82dd8d3a11d4b678aa508424d8c2ea40a9863a0a9403e843f099a0c3c18b8107082a2b940be814503ce24fc8a990ad1d263f3446690dc801b000433980010026003203fd64113cd003603f83f707c600043ae8721001a0dcc3b086ef0cc2138c054821199924c1c1088a5f14ca0d645314211863e25f45588359155d02a603f800d06e61d74390800102721d84377866109c61a9414183f707c6175c18e86bf0cda06dc0d692eb23ee02a41198a690422257418a830b14ee2a045428a8714fa0d6caaa932081530c7435284e523ee19b416f84e30dde1b9414187210d7e0c94193830701520c4c20789bd0616581411985ff0416116c23c82c105b90c2e2fb85d50c9a12dc5bc40a980a602a410889e6860f138c188840f10110b767ce8f3f0f9e3df2006c07f07ee00042eb813906aa0e1435493b10856237409c83850d4e1aa403f83f70ec200041f193b108560c24183864d0eba1c8433684752ba218d4121808128d209f413080850dca06b40db834d0d3a003418e83550fc20c2c3aa87e302920b7447087f08fc70c9c0f282dd0fc623860ae8d728fc31aa435386bf06221d1c20791ff10110c26983863b0e5622ac415830914be58e45324309863e25f4b1c8ab0860f01fc09c83850d521d843728001276211d421581ad036e1a9c34e875d0e420fdc1f1800d063a0d5433682432ba217fc32685d50c6a0c1c18487e1020e1334afd96f3101123765348ccb2ce521160af94b30761202650289fd141e) (ReplayFast.packedGroup 6 0x1e74422895d229a0ef48a2495d81da39c24a9c39528b124b67ae8f471eb23cbc0878a1c8993423c496810d025a1e5c4a98fdb20b641dc264839a92a741846288fe0925b3f448168c51205d24163ae8809adea202215dc17902020cec50b9297057619b402b8ce72dc523ae3ae87610dae5bc2471c8452225238670b8e691c522ddc73248dda33a11848c748d381ce3bea37ac275073501ae073804b119a1bd43ce806700d644ac17690b8919b51dc09781611ff91ba67c78f491e6a3e4c7c884670dd1229613f828506fd1bd63ce803901ce1bd2416d477025e057c7fa48258d7e0ecc38946f59ff6055437a47fb9f8a02140448d2920451fc60738ea48fc7039c76347e1a0de03b473347dd93e64722194c3291d9e039c71e47cf8f9e391c0738ed68f9f03b40748e068b6b42940ae812f0f2e463c8ce910508c216d23b9cd291fcd183e35f860e8deb44ac1de91228ddf3c0473680e9011e031433ec497099919ee23b8f95200213d4694461f9c3e173e04783a28b07058c0ab8f3689ff03a479244a7a8563bea1f4c5df18fd0dae1b58f931f1e385c79a8f6b18de119c01c80ed009a0fa2226cf2111423a2a1f4c26f25450eae13f828507090dce33696370e9a1d3cb57858f05f6571c492436b82ba04bc902836a817311c405c436b83f60ca607680e91c0102667bc8f831f0e026448243258b0627fa185cf95200239b4675808f1e010b768f683730b1d084635a8510815b1e7c1c99774815319f4303867a81333de41778e9c801b3c0483a8f9511a640f2000c1390d7e0c74000800d01320a2419286f70e1602a405683f7036a0684012967f06de08b4108946f019a139427384e302260dcc1858075010628cc6638cec819b4ec4330847504860332108c1a1036a0a6416c861b0c3a187c31092fd0d56279c08980b1133257f2056c0a901320004192870b0bae04e435f81b7015a4c1c108850b0d520fa2108c00d01320c94056844b015206d400086f705120c7409c86bf1a1211d427994ab175225fc102837d082232f2056c0a9036e026400083250e161bdc144800d063a04e435f80ad0a161aa408983870cda1d3c4cc80ce815b02a40d081b5036e026400083250e161bdc1da8289001a0c7409c86bf1a1211d427994ab175225fc1be838705c21a8c056891f040a122c1218540815b0d2c35f80ad2c6e4c94676858f00de01f44f982dc815b11d435f80ad29da084422340ada43e02b467685910206130c22340ada43e081c34291d1088e0dac19440a98132000419286f7001a175c09c80a90d52139427383ab015a0fdc1c3822d089a129c0e084ff032a24c459f8075268d13fe2718373188e1f744f3818f0b1e47b2253c099064a02a43548139015a0fdc1c38001001a0eac226946f09c61bdc2eb81ab117e59fc72e83730fb9113610e86f72c6e0c9e2eb8327141d10067278f6919d63f9a193c81b140d02b61d5800101320c9437b800d0bae02b4983863b08020f8c1f98375037e1cac1b988ab099a21ccb5e8326880302b498380a90d5200042eb813907d30e1c10e881b014502b605484f30756026419284e7076a138c0a686a900021bdc144800d063a04e41aa9637264a163c0568375037e06b425384e509c6581403e8f6f092e1a94350870b268e193403a845b13ce0a8447e8b1309ee09ac1f489cd1ed102b6336874f25c20e1c8fb80ad038250e406743ab822602a205cc0ff075502a604c8001064a1c2c37b83b527623424054872125d60d3405c82432dce15042c481488173000404c83250dee1afc38593b11a1204e4054872125d60d2c4bf84750512003418e80b906e60c2e5bc8309acda17fa05cc6f70d7e1c2c9d88d0902721c84975836d06f625fc1da96370cda4c942c780b90382009432696ae8173342409c86bf1aae02e414c80bd25fa36c205cc64d287202942108423098902a60008099064a1bdc38593b11a1225fc23a81390512003418e830b0152247c05c8309038205fc2008025268e2a64a76822d089a5c142c9440188260c745d48cc9260e5f1c244863b0ca61004846917b0b2a1dcc532430981320c941da800105121c2c9d88475011610ac2eb80bd260e332c05140b981320c941da800105121c2c9d884750152247c045800d0dee3424185831d0d7e02e414c80bd004a0b6430f882481730c94054800d0132000437b870b27623424185842b02720a242eb831d17520e1c17084ff01320c941da800105121c2c9d88475123e022c37b8d0912fe10ac35f81390bae0c740598d57287202e455284210846150443b93472caa05242b781e70cd20c5c146830914d2332c53b8a81105a2a22184cc3306122f645fa8bc70caa478a184cccb18162d7c6188b968153003404c832500021bdc38593b11a120c2c4bf84750d7e04e41da8289063a02a420983090dde00941bd822d28de4d1c31385ce8ddf4ec409c86bf1aae06ac05e8db12e5e1644189ca1f23350c26209847508560c7435f8ba90612112c1c382e101160d2c0a6855f062606ac244840121923ec48098c3d21f50c4e2098af30fc10c2e18e813906aa0dd41b681bf035a4bac67d8d491972359469780f1075a02449ff40a98dee1c2c9d88d0912fe11d409c83b505120c74054934729da0c2c01980350626022a054c42b0bae0c745d480a909ff12245388ccb14d1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ad43bb867ba062561c76b46778aa619dc3338da88b5f309c2d746778e42103c69546678e4234ac2c4814c8be306fcb04837e87d3029c0ee819a86170fa45fe43078eee38947568fb11f020bbc2a242bb858e1932024c15f02ba05547ed400d809211dc27a84d7010200341df800d00b6012423b84d701f20394a5186bf027213b41be84f51aae00042ad86f9057607042168d971b260c2c1bd84888577003402d804908ee528c35f84ed00020db4032cd971b261aaa006c04908ee135c07c80e500de0204a5184cd0d7e04e4276837d09ea13e4000835500ca0aecbe7800d0cf6180cb018d250a56365c370866727d22c6447a400d809211dc26b83550d7e04e400084f909da0df4a5180e501f2019415d84f51aae156c00681ad12f20534183882d1f290c1e3cb92b5060d00362eb847709ae03e4a51854706aa41d478080a9001a40f4444876f0b2e3e540ae843f821a23dc1d643078dde41d215dd13520ea445c8908f9509ee09d40ae803f08ca5532032c47709ae03e40728081099a125ca5186bf027213b41be84f51aae13e41aa87610eba004c2ad8065038210b415d8039060e3e4c7ab8f831f123cd42c182750ff50c1e01c882d0f2e1e7495a95f11d9e19dc7598eff1de63bdc0268896857738f43bb8e1680cb1c84378835507ee06b46b88d6918720aec183882d1f263d5c7c18f890b063a7413a846500c90c1e3cb879d256a57c47598eff1de63b7c77b846529150aee7308e171cd6398c37a8e288093012415d805b1271012615d8049036a06dc2768139114a4e640bc805b0202229419e833b05be0ab494b8b470ab6158437c895d2c6e0c1c4ec854519ae33641bd430785325adc16d965514aa10fa15dc001057644b415d8049036e4f4c34e8979036a13e400081390d7e0d543b080130dca353c18385e19f1a44ac88f91130dea3fea183c06311c62c7215dc049036e4f4c34e81390202229419d82bb08f60c1c49b42bb809206dc09c837f27a61a7445282bb02020cec0bc833d055a2d1c9b78b7505be06d409c8355229e3f1474891050a8a31447928d5520450aee080833d0ec21d742b082ba80930004496805b009244b21d5c5f10bd21784643404987560fdc09c804903822294496805b02f60ab41df855b0ac210b44ae85b50802261c7e249d9997232dc1bd498786aa0574097879d0f0a0fdc452817b12ba016c1568e91130e3c92024c13907560fdc45284f9125a522402d817b055a1afc1aa81ab017a0b149158b47070e3dbc17082df0d3a4dbc1df8b750ab6158403c814d12ba01244ec8fc511ba057409787970f3a1e6495a9023145228740748cd1220928a67958985209d2876176889d216527667b4905920ce421c61e8fe6925b0eac1fb800102724f4c4bc837f0d3a08bc496847b002618142ad92f5029a44b415682c512ba16d44e8cfc51d22408c6bc8f2488033b74727808f080125f64828c46925b00044be912d12fa0eac1fb813906fe08bc00083550ec21b942b08563125a02f4045805713f2238c7c649cd807e584a4bec3ab07ee04e41bf822f27a61a744bc84f9055a1afc1aa82c512fa32548c3914f214a46747e28e9102c6203413a8465000e51b24bec7610ac2158c6a785b512ba19cc4be816313663f0c70f8fb31e7e09d44dec4650072575a4d9c163025e1e743c289b3016a023c7918f171d7a09d42dc49b39d1e39fc37a8e2e92fb3d8c7238ed71af23f824aec053164516d607287cf00a6022a1d5c5b500b60eac49cc001225916d61d580010b6a004c89640bfabb602fa2dac3ab000204e42da892d8fc241bc5288f8c8fe7015c045460fa256119488f45cf8f2e4ad44c2903a8b6b0eac000813906aa06aca1c84a720de16d47ca9763209916d609c8001075606fc0d5943920de4e541aa875d0fe65bd42da89351f0916d6253877687570eac19e85cf0b6a1c2ca0e45b58b9e016c1d58295027216d419e96950c1e2574712892d0272016c67d84f909da1afc49c836f1f563f3c7db8a471eed257602d835502ba04bc4ae8def125a13e427681390d7e24e43cb92b500b60cd416f836f11423c647878f2b148e3b924aec05b1d2124e61c397c10d55183e2e7805b07560a542da833d1c9e183c496c6f92839183e02d8d4909f213b435f93ef06de42bc8439095148e41622e7c3ab052a04e42da833d01ca5a5419a84f90d7e0d549e989790d3a173c009860e920b58dc33696ae8b9f173c307cfc50eee42922e7c2df0ec2353c3078f630b0624142e78ea4920b160c70c8e1b1c1a388c13a803f0ff71194aeb460f9a9e1ddc30746f584ea23e2307d09321463f8437a907a8b6b0eacb4a8335027206b42da805b05be04e47e2805b035a0d54826810d025a1e5c95a90a5209a261479245b5ad2a17f46b8860f1f8a0f8c2da460f867a0394b4a8295066a0b7c1aa860f0ff640d4086812d0f2e4ad4ac38edc8ff705740978797256a28aa307cd7107c65a542fe85b58ec21d742ad8d691209132625a96ee87570cd416f85fd02721afc1aa8287050a09e41d5869d069a13243878fc50112159428687fb127216d2264c4f9050e09fc326813907560d34353869d0d463dbc45281ad07c606fc13c828504c201cc19a83550ec21d7430786e50ab65a1448283012b562c648d284c9161e24b42c198151f391326264815d025e) (ReplayFast.packedGroup 6 0x13dc21580150f9e0a14b3d83bf055a021c0a982432ba22374b45866d0cd21b8c28682a11c4a151475642a186ae314c1d5902a84671afc3e5870d0dae1b64249921f088e595433784c30c6660242c8406d8282017c123800d02721afc1c383f700da142c34d870d2cf501b6142833d01060cd435f967b0f961c3436b86d9243e01b20a0c0c700be091c142800d02721a8c34e86a70d520db41a4834b06de4ec40e0814108ea0a541da82a10466122c21681db14fd0a8619a8257003e099a14ac2850c0908ce1b7836d050a0ed4119801f1706099a119c69d069a0d24119833d00de090c354869d0a82111c58c965484cf11d412193ba846758dc0cd802f29d9050614286bf0e1a59ec1df801f2d6e05b4ae593fb0c6a090c2a0892506e6111a063c05f048e0a1400681390d7e0d540d5960901fa0a5491582ff055a02ec15f82cd0d461a7435386a92762355c063847505a6011437283b508d22b942a082330282125cb5384470cda18d20a0cb13028212943cb879d0f461f14811941902164424ad390fe8467427484b8fe721522ddc7b440c78d521a74142922b0d7e1c3413383bf0486021c0b6854100db5744b2a844680bf091c142800d02721d843ae86f30e4201b433082ff00be0dd40e08233018e014cb4a80a7065508ce39084cd2ff2528c335807500fd031e09c806d05fe091c02f837503821d7439087610de6003433084e3050a031c1198335067608b403789e700fe063c3358324846704e40e084e709ca1a943ae87210d7e5bdc3368233089a0c6c4a284d900fe063c150444d8cda1c84207894f2d160a8649a8fa6818f04e403682ff0f9e091c02f837503821d7439087610de6003433084e7076a138c0a684f309ca1c1c372828506aa031c19a833b291e51bc156822d00de51ec4f3807f011a1d0c150815d025e1e743c280b511be3a147178b771d150a863e791fd1ae6113437340c7827201b417f87cf048e017c1ba81c10eba1c843b086f3001a198427383b509c6053427984e50d4a1c1c14286bf06aa0b7cb7b866d054205740978797256a17a402c807f067a020c982947b16f2095490384d9092e23ac04680c7126a3c2a2f4c2330cda1c8435f96ef09260c6c207894f2d5e5a2c32642a1846619b416f87cf09c6139c27287210d7e0d548fe8d73025e1e5c95a82a100b201fc19e808328f62de426c849728fe3b5a03fc6a5058e08b403f42a19ae619b41aa96ef0926344418d83570e8e1132119c2a1053208ca226cd7704d238ec7668ccf1fad017e09c806d05fe1d7439082470ec21bcc006866109ce0ed4271814d09e6139438386e5050a1afc1aa838707ee06b419a833d2d2a5a6432682df010601bc07286eb00be3efc7e18f3f1ee63ee47d985b12a55017e33d815d025e1e5c95a805f089a09bc2f48fe921a6432ca9590ce889b412c4c28f2280bf057409787970f464ad43ce85f100be237c22695891142330c75c46eba60a51ec5bc8255254a288233dcd73025e1e5c95a867a8dcf0e6c1ab867780963ac217fc1bf2c120e1a036c2470ec21bcc3ae8285001a04e4354834d06da0d241b793b104ce070417f969500da19c400f875485ff091c00682850eba1d8438386a92762099c19b836d027230a41b7834b0f9e0bfc33b8c6f0dce0d5419a8257055a090c7e18f731efa2dfc4d546e782720034123836d06de1aa49d88c29050a1d7413382ff05be387c7d38ea5148a3dca33bc7cf0e3647f47a98e111eb63a647b28f671e5e0adc047826f2cb6519217fc247050a1d743b08707001a1aa49d8826718521f3c19b836f06960d5433b82570eee0bfa33bc247050a1d743b08707001a1aa49d8826718521f3c19b836f06da04e41aa82df04865bbc24982ff02ba04bc3cb92b50cee1b9c79186eb1d1d1b9e1378269216119de0ae812f0f2e4ad43ce803b0be2237c4508f23077a3c6a2f8c39b06ae012c75e42ffa3fa41446888d7306ad099e3538721052a48ac05d82bf059a19b431a84232ba201d455242478d7e04e412381b727a61aa41be800d27621a9c34e86a306fe229408081b506aa5d5419d82c704860bfc388957526de2374133861f0be23f1230fc6a70d46014cad58b192e9117c630f84f70be20d5a30fc15f02c245422f8ce910b5f039c79242ff8ec21d74389866d08ea0bfc9dd43ad8cd65bc4b57435780765532123c00d02721afc1238c292946142c04486a906ae5a62123c1390be2003435f83550c3e0eb445293d306fe070434e86a90e224ec4aba8677101a1bbc27b86e71f923e8c7128fcf0b5e00e412346ef8d4e1a8c02980f72d2a029c19d82c7154a108cad546e786aa04e400685f10c3e1afc1d693d30d3a1c4435493b106fe55d433b815d0076203427b9199229e4674123c275048d099e24983ab221a099c8aa4677a1523da483f90af04ea1b9c42243ad8c3e04e42f8835507ee06b419a83ad2dfe0c04852880d229e441452d9178875b0cd416f8355209a42947928fc5075a51f44c2461f801a04e435f87610eba1c8436b87130c3e4f4c1bf86a70d524ec423a82ff2556090c9e6461f801a1afc3b0875d0dae1c4c14381390be20fdc19a833d2d2a0b7c07286771f7e3d8c7528c270c3d19de00686bf0ec21d7436b8713050e0fdc19e80e5066a19b449085fd2d2a06b439083550cee0b7c024812f0f2e)) (q (ReplayFast.packedGroup 6 0x31c1aa813900020034003849718861a1407280a523f213cc35f87210dae1aac1f181ad06da5bd405796d4818f1b5c2c29390815f175c05488810eda20a4924842b015e385c74e94210c7a12349fb8481145d02be1aa838318661cac5128a2f2642284a052ce3d1eae3b3c466879701334ad4af8406d8002001c036912c80fb3d5c7ec907116ee41b2036c6bf001a04e4036850b0226138c27286a9003a000400384a706aa1d8403e870707660ed40a68099070e031c0e080a509b251bc9088bb30e8e02ba063c14d06aa06acb7a80a52cca136405d805e814b129c8938f8d22564394233816104d217c204cc07d001a01b400e86bf0272142c2718761076a0534089807f87c606b4404407d8d7e003409c806d0a16044c354800700024f4c1c283f7037e06b48fb86bf0a161aa434d87610e260e341c284e3003a129c1aa807d019e05043a3814d02a63e34837903b1df610fc894407d814a0c4404c8049020101b60008007225a001c036810708560054279800d02721afc3b0875d0dae1c84355897f069a0d2c06381c100fa01fc383847504fa0e842e3838115ca1a4c0be80cd0b8a2eca066c747261e033203fc6d72daa20941da84692dde124a03ec0c70856005427986bf0eba1c843b086d70d560d2c0368007001a000409c807d062201fc383847506fe53b41418421061101fe0038001001a13cc03680c700fa0c4409c81c10856005435f875d0e421d8436b86ab069625fc08396d5104a0ed419b837b08d200942a0807f11d6224c0c796a70e860aac9b5407f8e4210ac00a864d075a163c03f407d82721d743b087470e8a01f4383837f0506099a03ec1390856005435f87210dae1aac37283552daa0cdc1bd906f06d601f489340c78856005427986bf0eba1c843b086d70d560d2c003806d020e0004006813906aa06b41b696d508ea031c13e8ae504ae054c16f906f1f1a3bec2e7812e818f0d5409c8001000e13cc3b0875d0856005436b86bf0e421aac1b680c7094e0c440a0c0990eee41ba080c12f0f321ee4733920320dd03363c08150818f1d743a3800d000e0004253813906aa02be83791271f1a44a42ca8382814b1d1cb7a807f940a449c837807d8b2a44a2036c1ab037e10ac00a84f3001a04e435f87610eba1c8436b86ab12fe00141d983b50e0e01f405296ef00fe124c03640a58ec200340df875d0dae00141da842b002a13cc35f87210d560d340d580a503d6199c0f840a58856005427986bf0eba1c843b086d70d56003400381bf000a0ecc1da807d06f634ac052407d80b201f2052c42b002a1afc39086ab0a820c94390842b002a19ac262892508465234052407f876a0ecc1a68747082207b402a972d10ee01f62348421031501b621580150ec21d7436b84f3000e00040df897f062219b420783150532017e49a9118800b1afc00287128053288c8cd4007848e0a1400681390d7e001c0d0810102ee5104baa833b00be00a4029895d0396034c17e829b13ce4ec42188037154a048a02fc37d099a1a6cb7981128053091c14280072eaa040419d829905be0ab4a2081a1036a06dc00681390d7e0d54014850b0d521a6c08983872c6e19b4207822d0f0e25144f3808d00da151402f8ea519d63af202fc0610fe21f8c0978ebd1e16017c788406d9c5e39dc73e8e1f1c6a264c02fc3c70f2e1ebc6314029848e0a14003975502020cec14c82df055a51040bb81b5036e003409c842b09e611a400a805f00fe01b4940802929d901b635f806d00f901fe1429399050a5d54080833b05320b7c15686db0dae1b64249807f127e163479485451d2501fea2096772886130a03ecd1d0d5501b635f869d0e1a0efa02fc1390ec21d74383866d2dde103c249831a800f091c142800d0272017c036805301ee5a5419d83f705fa0c0414d93d900fa070405389e7276230a414280f706760c1417e82670486174421580152d2a0a6c02980a713ce0c0417c82ad0d7e0d5403f836f058e001c34b968b084602bc4f988fd01b204643a9853d0625001e38686ab1a9232e467d8df911ba2034003815d05a501fe14d8053014e279c1c382e12d6e1a7415086710e9e1504260844680fb0bf4029813905fe0b3445f861f276101b6123800d02721afc063806d18521334bfc94a30a160fdc03a96570d421aa41c3807f038101b6063805f048e0a1400681390d7e0504036807d066a0ceca4783f700de5f3c1c381c1268e181415d822d0db2157c06686a1022624c44be407d80da0504063805f048e0a1400681390d7e37bc119850b0d361a94271811324aa58dc8f6971b0b1e0bec17b807d06ea0aec48281c080fb04e41c3821b07ee06b419e807d00de279a119c6bf09e6342423a86ab0dee0a52036c0c70f9e017c1238285001a04e435f806d06ea0704119850b0d421a6c35284e509c6044c3868307066a0ceca4782ad045a01bc4f3807f031e26e4332866b16f651ec2c7840123361424511830a860f4954b1b866d129e5a2cb3d42d387560d5a119c233291e01b419a843300660ab49fd80c70272091c3e7805f050a003435f8355077e0a84a37870d08021b5cb4183068467031c09c824700da0dd40e0805f050a08cc08c82a182da0efc3e5814c846710ac00a84f3018e04e4123806d06ea07040a0805f050a003435f82331bde1aac1aa82df1bde) (q (ReplayFast.packedGroup 6 0x2be39084ed003901f605485630de215842ad87050d761b94390800109fa13b427c95691ede02bc080807d04f20014a35895d0b6a1aac066817d1f86459c74782b7019d05f6136816302fa5bbc10c82ad019e3ecc75284651395086639083350c9a0bec17a85c9096a52a2066c279042e26e402b8721035a5bd406682bd05960cc431a950704b227ccb77818b884a1142066c3f906a2062a03ec16300025a14066807d02fb09b40a98fa7201639dc2dc915a819b06b4066410182c60402066c16302fa0ab40668fc320960f2488140cd84da033479f8b0f1f663df40268465284a5962057c001037e03f40029685015e3fa47b990b121860d7c62840af84da02bc1ae8153108a3f0a057cfa7201602bc879418f8056066a0c5c33507f21934935926d13e6163a03ed02122ce3a3c15b807c82fb058c397833507f2193416f83c324d64fe420586a724da12d40be90211c5e3fbc808901b01da08341c7958c82fb09b40c5817d22ed062e0b18391080e0ebc3fa880a82fb058c87b8e7d22e60e4c10680ed2b1901f6136916722060d7403e415386ba2c142ec8b0282834afc58541019fd23dcc72990cb21ae013408580ed08ca09d43bd40cf86c226ca066c26d06c2593c3ce87c5045650642d890fc818f0d8442240af86c23142054c6f10e12156c38286bb0e42151c00084fd09da13e4ab4801d1ec641ec851905521220d842d88b15164a2ce45a28d53165d029643e92b5282d01f61c997ca80db1c84355926d043218d2035c5bd15e1017e028804f1fd90076a23827f2e1e08d2003c04d0ced001602b827901150006006801d00021afc09c807d00d5000602f801d1aaa1d743b0872100be007400686bf0dae154c00084cd01f210e4a3484b110ee5cb4389400180be001c006800102720d547c6906f000a1f843bb40059b0e1c8436b8553027206fc00283b5029a199c54c405f801a1afc09c801d00be01b403ec4cd01f21a1425885330a1501b6035805f803a003409c86bf0eba01b426680f90d0a12c428586a90d3656b402f81b713324f4a02fc6bf001a04e400e80070eba01b407c86850a161334258869b2b5a25ac26b845b087251a4390800106aa1d84372805f11c201f426e8f8f1f221654374406d800e000409c8f8d0ec201b400e80f50dae1b940298007001a000405283b50766239c4cc808b03a623ac22d93912dc652a4aca91271ff62ddc89140a586aa0004003800d119a1e5c3d181b70dae1afc9e987130d524ec4a768421224e3fec463912280db1d8439086d706aa0004003800d0272007402f87e11f1a23343cc87b92f7641ba02fc053027206fc079809f2872017c1da83b3011601b427284e709b222fa036c1390d7e19842ed8aa480bf04e435f93d306fe05f438986a9045e4a049d8401d80be007409c86bf00da13d41be84cd02061a6c0899765041101b602f806b800e24e202fc01d036e003409c86bf0eba017c02a816b0f0e4f4c4bc837f0d3a1aa40a487610e264ec410382832501017e00e81a1036a001c006800102720d543b086e500be13d42668103092e135c104845b08d6162c470806b0f1e57c474e8efd1d662ddc77c406b8f361e9c4668f8f1e923cd47c58f9102b6043c289813e80bf001c00081391f1a0004003801d036a1d8400681b700da1c1c00080070dae1c840358efb06aa0004003800d119a1e743c28797256a00740da807f00be5bac97d8e672be2586c04788a10caa11fc2a7863d016a3614bbb888080d70004003801d036a01fc0d081b7001a1984035836f1c023acc76281410f9101fe4698e6680bf00740da81b7000e00048ea806f01ca1014733805f011e476a035c3b3076a00740db81a1036a001c006800106aa4ec435e866106de009402f820708d201ac733406d82721b5c35f871327a60dfc354834b05064ec423a94ed1752108415685ff1cce59b416f85451df5007600e8007000204e41aa90751f2a3c040748776803b01b427a800d02721afc054850b003a138c0a686bf001a04e4054850b09ca007403684cd092e001c00083550ec202bc38380c70652029403f81c1019a385c74e8c6f258e57c2066c355007623340ae87970f3a1e6495a80cf09b206540c780cc819f033c77e8ef71dfe3b9c231889c819f012caf88e691cc6396473582692b1103363ce87850f2e4ad4067819b055a023406280b51c0101fe09c86bf0a16044c271807e818f1d841d984cd0d7e04e428581130cd61a9435081bf13be03fc03a8947092622fc3d040af8d7e003409c80a90a16044c27186a900fe4f4a054c06d001a310c0578337272a13cc8fc868500de310c23884cd09ea001c006800102721afc3ae87610e4219ac36b87131a561aac2a98c990bae162cb79833f06962c64066814d07f6076405494cd2e0a0f8c27480d51106220421a828d24621ff43b683cd173219442df867f0da65cd45a940af80da1a14072806f23f2310c27984cd092e001c006800102721afc1aa875d0ec21c8436b86ab12fe0d341a58b19018e02bc0e080cd06f61c1c0128101019d05066788ef4819f24d40678f850f1e1e6c46641018eba1d8436b84cd0cd61a14040847111d6162c98795c72999033e0cd8935011a031477a40cd8d0a01bc2668b19069619ac040847106fe5b545d4824304ce092c3a394cc815f01b4266875d0ec2) (ReplayFast.packedGroup 6 0xd8482a4077800e1bc403b8da902de156c35d87210c4a530214ac2951ec5101e58f8b4b166a06345944405959e2b54573818d15b901de38284f90ac2156c35d800702de1d1403b814d0c5a045c0998119299a55446ad8d411a4e33bc6f38dd704de00641d7c051075b057468741538b52356c6da8da102a6379a1d5c6b710010e8e5cc8ba7174a06345d6438da17e3e741b1913687030144027804b1dd50b0e161833486e700ec01f80391c3508ce11a947104650a861c0837280bb1ee4957879905423d3470f805d1ee501260248f2f02b23d62183c47b0c0a4d94042830685a30b44ab58c06869b17f41a640e188560054ae8936a815703dc4ae832f01b6038401780ab08aa5d7207ec06901f90e0607887e086e71f840778e4686db00ec01e80391c250dae01796b0869b0c64946856486970f5c355433793de0c7c4f6432b898611b41334325afea23bc5344313802a00946518d7f1b1e291c6a6430995562f1c5aa8b8d102e2be217bc2f71472177c51b430788da4c2a182c305227a40441c990f6860b0c14802838f1fdd0c161c8839521d90bfeab0858b2a810bde2f28a3a85eb3d34a2c8fd285db3eb4a2c901085c3025c67941238246278a169c5ab25b50b462f295368543570ca3b8fd2853703cc04f829f237d0a56830907b20620f2482a42678cd6131c261848508a9017e026805e800f001c3b0422781e2129a080c66d2671032616884a6818f4afc983407d9296548a007c15d0b05001e00087050e1201f427c826700d2031c14a800f000d01a6139826b04e208bc860400f8de21c242b0855b0e0a1aec372829b00d2003c232845d019256bc266808101f2040473982c71e0d040624b8001044e0b1c78e81011dc602a427e87e6844f3a1c70481f902021edc3dd8e55256a1fd4054942907621f9c71b835d034a39e2064c5610ab61b94000914d231a0324040810121ae02a427e8fc2820308d401a820f28f5032602c85630ac21b9404584fd20423f0ca3b80a90f3e04043fc8277075e0e4c881400f80d2003c716901908c2405c80a84cd0872125c9648eb8801f01a415095af099a03e40078e6f058e3c0a007c49700d2003c16392030f721e64a3b84fd1d45003e0348e811c0a179c0fc87b70f724ad4a5087c1018a03241c9800f05be0c7c72d822728de3942150c2bb05410b1e047920307461ee418f920a857751dc155c7990f725eea14dc001053600fc4e682ab2b5e133407c8497058e0aec75a804b014a057427e85828577000415d8163007e49ec05287f7076213f474b8d0f06be3abc0d68eb6858f38ac6fe816313950aae000900505560aee4a8896f131a257c48a86b72636228c933932112cd0aae0b1803f24f61fdc1d884fd1e7e343c1af8fd3035a402a14dc72105360aac8018163202e56bc26680f9092e3ae402580a4855700e4b0942a189fa3eca14dc0151cde38b40ac804d0736386c73f84f12b5e1aac040927d28e22852003c0c709f2099c14a807d0e121c14372800120d20a6c0039093211e119426684391fca393476d8497011e521c27e8f66800f1b943828709018e13e4133829500fa41a437886bb0e420a841558fdb1fc256bc26680f9092e001c75880a509fa2dca155d06907360aac0ac84fd1eb10aae1cd804d055656bc26680f9092e029427e8e98855713f47b142a180020a6c01f8c9d1c7e39347138941009a05647238e110ef249ecad784cd09e21e3c3fb808101f2125c3558dff285238cc0d28e41241e0ec41c9835d1c7638e410b82348537390c7ee907902b24244ad784cd01f2125c769808f018a1e3c3c687f5255e02d41568bc1075e547c1c9905c814b023c01c8779014a1e0c18f80b4852b039407880ef2b5e391a133c4fd09f2031c03e87090ac21c14000824b04ce3e0c8888ff5222a0124a3b8465009a1e741cd82ed045e42d2133c56100fa031c12584f90e121c1400080fd04ce1784ad780f9035a0a540b1829b1f263cd470b89bd1f110a6e0b1829b1ffe3fe47598ff708ca012c1af83568537058caf742959eae41ac7ec88f920e5099e38287090ac2092c2ad81c107c61784ad780f91011092e07284d70fc103f611780fc818f06ec0634247842608dc119c5ad0d5508be1c489f88433232493e40fd84da09d485d40c780fa1c242b087050dca13e406380fd0432277c7ce4219843209c407889df095e3f0a10cc9df1f1903f607e821901e2277c115d143200a45342328273073508664ef911281fb03f413880f1108a0d7c0df89df22ce402c47c915a82fb3fa486b88f9219503f60df89df02f9031e3848561018e277c83d40c780fa1bc438485610e0a1aec3728721000213b44ef8d41018e03f435541b986be1dda0bed12b223209d406640fda0d23f847b194770f2e1e8c07e80cd210103f616783f900820f4484440c7a0d23d8c0639054819f09c4066c35f108902a613680c680fb1bc435d8001015202bc03e84fd019a1aec38286f1015e1c2427c9569200a3e748a69143217e177473840cd8d761c142b086f10ac602bc384855b0e4203f4002968509f203340d181b92ad244dc8a690ed228642fc2d88a072dea257406783352d465bcc4b692bf14f24514644843b18d5033e6d082ad057e0b3419796592a821efc24b84b7103a56e48a240cd837e277c7ce9137229a450c85f83632b89)))) (q (q (ReplayFast.packedGroup 6 0x4d9c03f400f801e012207dc6b7161103d6236845681534feca47856480ff1c84b4296ef0316172202fcb0304222be202dc2872d29004e0f98a6e800f016c234800702f2017c099820901f603d408180e500de020494b86f10d761b940968153090a004c390800109fa13b427c81a109d64db4658807f045601a4054817c82b342dc88783611f0904ce003817900be4e72096c00702f2121402f8721000213ec27681b528ba1d843788209252e1aac0409471004902be0578afb160a2bf40c68afe819b2a5c5498a8f031a2a42057c0af04ce11d2057c40507561adc456876f015e2b1c56b8ad30a222b02057cac30b39017e009800702f207dc3908001040e05642b781d30e7e1d0c2c5858902a6017c2d493671cba5a14b77949509aa081400284510d76094c21382d32dca1e840d8936900fe3324983977d014501b61f58a5680bf001c0bc81590b12054c2c587430e7e1d1c0e981c9040e004c390805f0ec21aec2b084d5015e01b4066830523a204b41ed94e1246904b68e980570a8e00040fa8317049e0a944f382d3006e04240998cb1071a04b42038797257e1e8c80591370082455a0fad1d30a8e097c2d682170d5613bc27881f4819b16242c5856108ae074c0e4854700020334b51831126720c5c12782ed00ae18cc152850102660072066c5610392000417a83db246a084c00081b101990bd62a3800103620bb617a82ed06124afc1e383a286133e9ca2c900a80db001c00981590e8e1d0c2c5858902f2054c02f8761015e158410384d50d761cfc0e985470002001419a833d063601cc13f824f0c4618bc31982a513ce01b40998305071a2bc45758aef031a2bb2145d2bf287502be2b081d30392081c0bc8001035e0fe4153828b054602bc18b428b840e1354000825f060a08dc066c335051608142258447121d017e003817902b216240a9858b0e861cfc3a381d30ade081c00981f72dca1d842b08457019a06dc0da805e83eb0e3403b8ae9151a2bd41fe8b36819b074c9ed8299015f0014673405f800251742b084d50d761b94156872103ea00948e984fd09da13e44fc805f0d5601fc18295dd0212033405741f595b613542a3831d000a30cc18281f484a30c145b08b5b16b206345ab41f58cf222243b7859d16b90566003820700261d84382855b0ac21bc4b71849302b256b4a8581d103ea3974b42820528de094418495af00020fe4b778e5d0b5219ac39084c70c4227cc121893d026601fc98380a3257e1292184c007040e156c2b086f12b5a07440fa87052d0a5b8ca37866b061206cca4695af098d0c2600381b70049099e31d83ab27c222b45ca8b9117261dbc2b8859c83eb56bc13341598ec21bc42b0855b0e0a1aec390800102b21994b77854308a2109c1694159800e1d842b084930de2156c38286bb002612140ac81b508ae081c26a96e3000207d40e8840d09fa13e425792bf260e01fe03f85e083eb1d5431596970eaa1894b7182070e42000427681a10d5607d401580de82b312143b085610ab6115c003820709aa124c37896e30e0a1aec37280130e42151c00082ad2dca122c1fd81d109fa13b427c81b52aee0c24355822f071257742538109095e03364ed805f06e619cc6708159019a1f9475244af9f4e457c8b3900b22ca3c2c73b846118590c26b728561040e1354b71855b0a8e0004619838d080e0c2403b8afb15fa5b7457f448b8eaa186c315848b05b108465858afb15fa084457f44938ec21bc4b7180070ac2156c3828207002605e42a3831d000a0cd419d968504fe121424995ad03a255a41334493adca5b8c000849307f6129e56d8c330cf221fc41788810eda01dc18485a3095e129c3b28b0a894f18342538abc895f2e645ca8b9111362e3a253d3e12e522f62252d0c322ce16c48ad44938eaa007c245c19f053607d2242c1b7000d11d65ec8be9182206345fa4429973217645cb4381955a0c7c53040af9cee459c89b915f1f4e3c2c01c80e708c24b92009c013000e1d842ad940e8027004c057412b973a303c5b28abb07fa5342057c007039e073439087610d761bc46d48625149901de6018be117a206345f74031aa721592003c05b000d007601b89e70851001e003801d11e20004003801d0a5601dc01886bb02de054c39f84f90712597405796850e4207942c584fd000205bc0a983890ac2115c1c08235292609840a6810902561bea03bc00702de0074295815300ed0f2618584250bca177c31d86af18d231dc4d78c4e875f216433c41538e0a580a03bc4fd000e007439f87470ec223c435d852b2b8205bc02a87210002162c0a6811b297e18743178927099a054c0df83f9055a0b5c3ff8d271aea33bc6d083c91ab5010e0ae81631f3900c60b785650112597411a401d800e05bc009801d026611a40a6401d88d2001c0b7814d2746001c27381090062000403b83af09f20e24b4287410e8a1c840f1804307021d8435d85610df608d400e862d2a7e020426584d5025755440958cef19aa3682234c55b0ec10ebe003816f0e421d842ad8da90c4a3582172c60f1f1a448c1d7903a855f0abc172854480ef01dc3b04455af76113690295c2871b11341c68fa706c2430a211c4231ec511361c6835f06ba3dca223cf8d22260d8485c443f8c7618fcb3844318c7653fc1d54425991632346444423a0f6) (ReplayFast.packedGroup 6 0xa9418c95c1000e1c8427684fb171206b49cf833b02821d241a54141a73e470ca8c88b304b60a7419b826c80bf017c23b89df0281056607480ed1c1505060a0800700921b5c02f82512e361d2c0c786bb0e420564a34864d2f9e5aba0acc00700921b5c12881412e361c840ac41418282017a136d11d200243ac4a98f9484a3001c02f86d70d7656bc040800d25dd07cea2c8f94831f017c23b94a3000e012402f818f02821aec36b87210b1e19ac255836b004a04cc14181f325c251bcbef41f38242066c00681f2831f001c36b86bb0e1e158c02f8477009205040c78105050a0cecaed95df25c2066a0c7c049031e06b4099418f800e1b5c35d870f0e420dac012800909da1c3c1bd92ee8283162c266405f809206ac02f411f84ba094203bc11f0281017e390804900be0df40ac86ff0dae001c172872100921b5c02f807706fa056427686ff0b1e00341158121031e53220acc3d709da53244f48b88828300340c740ad851605047c2910f02b23fdc87190b704da593c0af80ac86fb01dc1be42f58322012203bc05f0092001c0f091c308f64aac003804900be1bfc36b81e10e9e186c390862509da53240c881210c56162c8e1870b0a8e00340d695dd05b210fc03b405f809206ac02f42e587d237ac090405f800e0dfc17a82e5009213b46f586bb0dae1c8409086ab07ae017a1b5c1ad0091017e36b86bb0ac64b9c3a5858f07d2253c1b5819b098a00b4a3d9759240e017c623437f85ea0df636b80072e350c1e31d86b7135d0bfe04083b685eb01240d5804903be0b9436b800703c21d3c31296372b821c8435d870f09da1aacae481ad003e1f3c19a848913a10b9602480070dae1aec006830b01024bba080d1c302010b06875900118a2445a10ac21504ad03260649134857b1a4435386a509d5089e07889f0819343ac2de91248163089c06440a3872a0e4c8a0405da0263fcc1c790088093028c024856f00b9028e0248007052a13f405180b103d20b6a058c0072386529c16040a38092001c14a8179292a580c9b382bc8093028c2b084fd009202c40e089df0dae001cb1b82ff000e0b6e852904d1f8a13fc22a42cb94ce0fac58040b189fa06d427d84ed06fa158c0248007016255bc94b80e5274644b48b490231d2241347e282b50f9102c627d84fd09da0df40da85610dae13e40248007040e073c0e981d5198258dca009023230e463c7488fc5016211742d7839b04c20cea160c0070579093e03c8073067502c6792904d22d245e489683c719bd01761278a0c809313f4172805d000e0124058858f0cd60a9418c8721069a5514165971b0d320b02058c04905ca017414a81bf060e054c1528319000e02c416d82bd85a246720a9c07500e21592024c2e500ba0a54003858b036e0c1c02481e903ca470cac5800723860034152921b02a64672024c2a5069a02a416582bd0cda103c18d804903d6096c0b7965c85cb001c02e8295036e06fc169c2a1058f413485284551f890b0625c91ae852b11dc27a8564849f28045018a0f263227f202ec1bd00b9091e138927c81631c8419e833b05960af433680b12746048c31a42139d220b1c79241b3899a44b205ec0bd214903368118fc511ba0e6a05ed023209a4414413914e80bb0174051c56f049d017e083837f13ba1c3a02ec00d017a017420683f880bb02f400680072e9a1b5cb1b85630ac21aec390874f0c4a03340d9805303a655040f280df011601e4046826109da13e43558247099a0a8400391c301ea0f8c91a80a30e16003c02f805d0845028e26682a1214a0b9488280a3166e3a44bd88cac8367001c36b874f0c4a158c35d8721036e1212066c6d7000e470c00680810d76519c97740bd8dae001cb1b974d07c65b9405e81b303aa07a40f3874b037e0ab400684cd0ac6158435d86d7000e1c842a384ed09f20b4caf380cd0e162b942ea85ff05060a5414387cf001e017602f81f900ba111a066c4cd0f9e0ab436b87210e1e100497796ef073e277499d807304c230cc82684eb067e0b948828213080a0334a8d940711ba0b02109c2e908aa3a920d9c6d7000e58dcba685630ac21aec3a7861b0c5606cc029954108e906ce003974d0dae1d3c312862b0c3658dc2b186bb0e42121415685630ac21aec0d98475099a01cc19d899c817b5b9400680072e9a13342b186bb0dae1c84040806f040e02f4276821303d2079c3a5810709d600ac1db82d305960af449196be8427020426680070e421d3c8e1861b0c56189424281e501ee0b5c17a83b7060a084a245c5f901151216a6081ea88eb022c03c89b105ae0a0c387442d821620ca203c5a30d6a4e0c38e93aa879311dc4ef43a383b256d214fc29f03d90a2e145815886ff2b941868106862f54640cb86ec82471a9c3528122861705e4af9430982de10b217ac20f13710bb66c080b481fb0b2c96e406981fa01a485a826f22290b6e9b384c8854b0224a524267884a0c2c31d859f0e55097e8478d3719aa336a129c28712b900c60bd8030849f281c4fe8a0114060d14507422ba4b6309203bc37f071a01dc2038b0115f62bf457f86b5135d084e5ad8b6116ba2d545ab890b16b108460b1920c83eb09e45ba41f3805a08d20c5c61d0c5e0b6a0bec2bf059a18d20a9c3c9060a2652099c61d0c5e0b62096c621274901fe30d97188093)) (q (ReplayFast.packedGroup 6 0x146210bd02b215e0a7c82742018c7658bc39840798d1e37e403c82d0822f0fe4054841681a3498420940b18c761cac45588ad10e61dbc33c85970ca628d2015c469005606dc05881ad013614346968d4705a63452058c02b1bd611dc312862d0a56045ca66402b836e00aa024cf1505ce0bac778402b835a11a40df802b04020b6a015c02b0ab6012410084fd1a4a17ec295855d09c611ec058925912ca130c0688ae4816302c40d942018ab60a540154049837e012209fc05f0f46408c09f888b021e3d42083c7731ed1012602482e480ef16248d640498056156c27e8d2509f252240249075206a42747b4907f1c9e4254086805102be09c4077845d0ef50126015847b09fa041c0248367016101262ad802b0a5e05bca44847b0a5613ec10b81471a4a149402a84fd02a6012403b410789fa40f47ca824b08a9023664d97db083101de266808c809301dc02486aa811b041c0458283011a0802172c50d05ca0bd2194c9f32d750bd61509023214a0b4c8264267a3ee0fdc1c440a5845e37d2015c1b705ea13349f384972b5e03e4072832909f211a42ad847709fa277c1f185470a1a06b41728d250056099c052432985ea13349f38469092e56bc07c80e509f215742ad847709fa277c28683291a4a0bdc052432988ee0ac217ac1bf0652156c6928469037a06dc17a90a4865306fc23481ad036e0b6e15082da863328f4520402b814a00ac736912522420ca478040a59d2a464c8c483291e5500ae1b9802b04e6029418c815d1c4a3edc7568329890e023c3ca80c4863313dc3bc91cd0ed61e3c40e80c5090e3c62052c4f71f7a3a2478f815d01490bd646e8fc502ba00ec150919d225a09cc690918e85cb56bc26680f90b0e07b216dd0a50a1a413481182d382ae01f6087807c858f043ca9142c1845e3f346949028856b12c409a42b185ee147a14fd43f1e550a562fd93e5292609f492c428b81d207ea136c6af247d07460e88b8684bb18ecb5e425180a62e8a023c477008d093e32d8868845f2364502422b8a5214bc0f6422798022f3c2c08bec84033f148a790d904025eea10bc589235a17ea03bc6270c62132a024c3d100ee0122109c58924dd066e2c384c30a5a07b20c7c6df2dd9054e0f5852b03e1050688e90010722445a09ac0f92b9d0406117806881c7258c1e78bda818f025c4c4401188c20042058d0a51f8a040482640ad90ba16da055c5ab0b5218b4312975a81530cc4197808a80ef19bca3187dd042e0c52024c41303e1009e15882b51c71003627e8007009246b400680272476578c9d181e301c5009e0038049001a02ac05680a9000e012400680ab004e55040638077099a02c41d182c6815b001c024800d0dae4c8c31286bb015902aea4b93a280ef4c749d183092e2d003603b800d000e01248d68135247602aa066c47b24a101de0668007009204d401381bf052a46b41959439001a558415695e3061a0b7c06382a5294e581c852800f13f2331403b4135819a009c0d580c7001a001c8df829505b5033600380492476133400380492476009c36b829b235a03d4006923b13fe00c6bd3919a801b001c0249497004e46b406680c7052a06ac0df800d054a02a4018825d214a3f148268077020303c422a40cd800e012401386d724760a6c06381ab03d9031e0da80268157578c14a832b06020cd4a4793fb0155009e0038049018e009c8d68295294e047a05ec0bd0ea1031e01380070092525c0548027052a001c0638309019a0a848528fc502ba07e43dc879928ee408a063c0c7038203360038049292e009c8d68135054a529c054949504ba4e647488fc508b606844fc904d225a043488280ef009e33548a740c7804e001c02491ad018e578c06681dd01c70a5419540cd8092001c8d68027018e578c0669497063202a4ad782d2819b04d40e8832a818f06b40138007009213340db949701520b4a05ec7530d3a4fb2057c47b050617fa056c72102de5302046c227065101de88d8f95222e0d7c160405f82ba055c7a2402b88ca11848c04027801a017c0248007264600ac9e083a3004e4c9491d80e30dae1aec3128721024246b407a84ed0d560f5c0cd808d099a1f3c8cd8f251f8a408c8c78499290d017e0d0802a804f1b5c35d8049000e4c8c3128721005604849e083a3247613342b085630c56186c8d680f507f64c943728547081a07740e387cf09da06b435595dd12920d4c00f8027066a041c02f808b04c201dc38580cc80ef0cd426687cf001e084c056402b801a1c8402480072646189436b86bb09da1aac015807703824f041e893250dae0b7203bc049000e00ac8d686d70d761584ab780810bfe4bba015c7210092001c99186250dae1aec27686ab2476158c8d693c1081a5304015807703820a7c04080e52bb22dd426680bc80ef158c35d86d70092001c99193c1081a1584315861b235a48ec1fd93250a8e07dc10381b7049e017e16c84cd015e031c89640498092069c02481ab02a61d2402f8141052a0124003872100ee0fa46f584fb024101de0c7805f02a61d240808141052a0124390822b09da13ec03b86aa831f04042c7415380be001c8e194a702020a5408fc2f72339040602481c900be0a540ef87cf000e07848e1858b001a0a94ae0854700622744156834d0202047a0a0c04900be0bd42c7866b02a6) (q (ReplayFast.packedGroup 6 0x36f2077c0191a6a03bc64e4527aab2349a28fc5ad2889146600c8d408a1f079ca8242b185623722249c4930029142e69c81651b6d13fe6cd84fe82cf059c6858d428a1301440258ccc8a0334c469c8c9d148e35120b3c16702ca34da27fcd4302b633fa279c04f009a3402135c26b04ca352a278c07500de135a275d7f72fb229a21f4c6af07d1131625884cc80bb01741c884c489cf14dca9344e5846a009226ec9f5141a0e944fb44d98206479a051d0fb0146404a26ac27d0429124e22e84631bb10c6e007800c862f1a3418d4199862e066401b441989261062134c2690779132e01d803f1f6d13261be84850ae60332262c39521e1114e2298af88983306c58583a516cd12fe271846b08e214ec3468c2e8093012488e90eb05de3c02242cbfd090a2c0225cc6c32edd12de271854089270b9c2494449a2c611248b240138026305225aca9b25b22aea257cb490a7512b60a283b6844f089c8cb84652305129e4eb91188917122cb4f44a5894a44bc1329106894b09a413990e6844f118c233918481c7038c113448b8bee122a251c6b7270d124e1758ee884630a0c1184485874a2d7223dc57318e911d62b9868088d32e741d28b5088a72f141d28b54819b03345eb44498b2a4202223c46b09a910ceac7920910ed108e51887608833547477a4417966215c4593440981021912202c16b2981100e2c588eb2bc510062b8877e875f0ebc2cd43f7a462182c63943e98bbe5cd491e825c87ab1aec9ba43d38bae09721e8cc0d048a2ae20ffc4db0ae207fa1e7c6b30bd50ed636186af0c510ecebd98bf08747229c98a9270815b18e4056439f8bb20d6a1c5c8e90e190dfe2d2865d06d10df657f8b5b074a2fca1bdc6af2e690dce3249220851b15f438e865b05190db6a09940327ee29d21b5c6692dad0d4e18f8aae869b0ffc5ab431b8d36142a17fc16d29810a3621d85a509b64a3c251832b109a0304146886b05fe0c6a18cc31910990d2eb61838b0a1d0cbe34e87108657120c91492ca865345ac807851522d90c6631e8846849f10ec12742ff847648b217dccc917f50be640188af0e610bde3128a5309950bd634e870e85e305640738edc85a30b44602978918290b96c0984f505fe135a170c28104610b6e35397c1070d0b26043964c85330a644e9402980524292162c6910d321c4a161c091012e382a160c10323a90ac664d8a10852b12b4017960e850f0414a3442538e021bdc355402d9a260b140169668849727d450783e713f502562f28972812702540498878849303a4679422b96561ce210dc27b0429085e311831483db090ca4e41e38a2a20fa0d2d46728d1010e1da8042833709bc2fa4181a7f64cea0a9c0e905c104fe925932c823f2bfc1f58a64822f2ffc5ca83e71601041e60a8bb704922e2a07ecc1516c60e9458340db990a2ec40c08b8081af1d84bca40d1802a119422e8ddc819b2d5c1d28afa8163014c02c84c2814f0ffc5b140a5945a15cc50d4079881a4f8a03bc72b10b61ca2021c3b3011500ae92587291146499c8d3889e801f003c14a855b0ec237aa00ed57f1801003e0158077014a57ec3ae80a70a52149c2ac855d0002003c02980f7097e12e44ae824b000a09fc03c82f901ae02a41fc87230086064c1ea821b09de0072021c053112a0a9c1a884f90039003e2ae855b0ab201dc053852b014a57ec3ae802b00860a54286800125060b6c007407981ee014c9fd948f066a094c03c80fc814f01dc05295fb0eba00ac02182db052a15642ae80010162014c07b895d000a09fc06680a72ca20be405483f903260f5410d80db06510336015855d0ab20b6cafd875d0162094c9f3855b019a034206dc449006d03460de82b0819b00ac16d95fb0eba02c402980010aba156429680cd015204fa066c52d005615742ac82db2bf61d74058895d04c2094c07b855b00024a0cab080db005e10cc0de8c9505b608aa058c55d0ab6156424b802b0a1a130c296844f019a0bdc28f81a5042d0296015804305b601dc24b831d07c6151c28680a50ade14ac29485270b0a1d741728301020e156c06681ad042e02c418c40a58056010c16d8077092e0a5428685590ab615740008761097a0b9418082fb0986496402c852d019a045c17b8216808706b403b802b014a036407b833b066a0b24143828504c20b0c2c3829501a223ac0db81ef0a5a23740de836d008503460158077014a03642ad8761097a0342052c1ad00ee0a540db819a80ef0a5403b852b0ab615742ac8761204634a40de8fc480ef156c3b08295005601dc05291ad019a047a09fc3f908062252052c0770ab61d84052411787a6045a052c55d0ab615640de84fb014a0b0203bc55b00561d842718559052a0c741f181530dbe5b849f18077081a04fc0f181ad03d9078e07b80df03c600bc22941ed8ec200c429681b703d9054e14a81ad036e00042ad87610056054c015855d0ab2257413f826104a6156c0009283037a06fc1b6802b05e207bc8dd80d085e314b4115c8dd0085054e2ae84e30ab2054c11597a301a202a420483f885cb0cd41fa841685b705e494b40a58a5e164c0528a3e827f2d5c5e98b8f05e22ab2083c30305f61752007c1ad037a06fc00781070f9e07e409f87b68087463c852804300a2203493e429f8dbe1d4214ad5690055092e37092590ba6) (ReplayFast.packedGroup 6 0x1102054cc4115b10296a8c819881431adc04ec6b51605026e35b86b51629021635797351152218438c86510bbe0d2c2e0406986a6298a032c695065d011e23b84be808702cc17840278d920e6200dc45f16ed006608284771529005600d80150b52006200dc0150ec10066168971e802b011c00d805900ae015400a86a70b5206c400c87090e0a06dc9cd92e92af6246c48e890f013a08946b64019804e0064023862f0d4e00540d083df00d206d400d806f00a601cc19d833d196e335c16f82ad0a89009e278801b802a006c08180190c5e1a9c021802702f211dc0d881b527365174032800529be573c19a81d12ced01960218015036200642d686a7273606d4a2e8237170a009c0328705062650f42944065808600540d880190d4e4e6c0da945d170a0192013c043002a006c08182c513421254b958085034206c401394dc8087005400d8103003218bc30e8177008e11dc384808b0086221c1408b8505aa019200dc019170a005402381790d32189435381a1036206d4034809b27365a6ca2e957b252e074400d8755287a36e42ad857e813700542b0888680d300540da81b10c5e1a9c30e82d900d24e6ca1e8db480d318bc30e82d90e121c2c28f809a808f0ce400a401b8d321a7c00d40278d3218b431785ad01aa278c09184e91a0e073c17b401b83a6073c15e4019836e005601384fd004e01a400a842b0036011c00c958f2d3655ec35383850eba00345988b4f16762d045938417068a2c5a034c0471246006e00d802700321c2438595430376062c04d401b804e16b40348019008e0b6c34c87090d4e0e1c44880a1014a0cc403780150856563c0e08b850036104416e82b0814b009c38587090b5216b4a948047050a05ec5a380430002377c4f040a18ac2009a034c04700d2009a04dc0151b7e37dc65b8a471ac501a60bd933a80cb50f46df4047804e011c27e870900321a9c9cd806508ee16b4034823713be04ca034c0150856009c02387050e12006435384fd273604042d485ab2b1e5d6403280270e120064abd870501a211dc3728015007e56bc1b389df01ca14242808211034a0d5c6724065804e13f401380470e0a005421595510a32006438486a70b5216b42d5939b0202563cbac8065046e08d49748277026635bc05d80370212097cba58cee80cb00542158027008e1c1438480190d4e4e6c08095510c3a1464317957b05aa01a4a1c81c10a0209440d2952100c901a62848d41034a01961ab8cee808f011c27e8026808f011c01386990d221c3c6f584770c3a006431789df05b2147c04d4047804e1c2c0578064803306f401380192ad216a42d580270032156cbac84770c4a18b4a6681bf035a028401387050032156c02386990d3e01a415a8563099a13c42c5814f057901a60df81ad0b5216acbac8547056a1424111856f01de0344312862f00d2099c18a80a506aa4d0464d84131a761ddc67440a584ce54fc28480ef01a24ba450c8109035101a60778015007e10ac31786a70c3a16a41c2806905ae0c941fc81a507c2315c1fd91b50455028634c8691008e1c3c013801908ee5f3c26b4019808e009c34c86250b5216b42d581890ab65d640b3969b030608cc00681ad037e028405587551a82219400c81a525aa04c46f2819b014a0ab4b7183348143062401386990d22011c38781672d361a9c1c282330ab600340df81ad0b5216acbac81830c4a18bc3a380a1128a0ab42b085630152338c6a08019034a066e00a842b2aa21b9401f8775255e149c64f819b1969059e2d485ab004e011c0c4855b2eb2005421595510a3206b40b382672a7e35bc6778d27002a10ac08683ad04bd059e34c8691008e06243878233004e156c006861d037e06b431786a7070a0b5c1fc80a102ce0f8420680ab014a3792119c1890d321a44023875d0e1d06960ae81a48353005401f842b04be49f4ba581a582c63392057c5a9015d062601387051bd5059e5418d5a80cb1b9434c86a50d4e1a440328cf91b565f5420a4047835a011a04dc62f0c3a0b5c00a842b09d5011e013870b046605ec38486990b5216ac34881673002156c96a9759168603440df81a5008e015404d81891a8d069696a8015085618bc30e80ef05ae0c940c4ccf9075a34b20b3c0270e1237aa098c5a9301a320a013c189034e009c16285a9034a009c162813106ea24846a082ad195e059c00c8d810a4d060e28481a91add04c63178131004e059c162861d0b5a14646da837505b232bc1a78d411a4e356c04882b705d904c60de8188814318bc35383f92df61d72013c189034e02840c485330376550c0de818b004e1c1cbfc83130a5218bc35383df287902860c48533037a06ecaa1818b004e1c1cbfc83130a02370c07785a90b5a04c4a94818309fe02820c1c6990d4a0154a93934f1432060c25740a1802a00fc05084f314a6124c93e4027831214cc0dd9543037a062c31786a707be05cc34c86910e1a2b34c0080ef1b260acc6bd826b004e142c098943c804f013c00a803f00aa016427f849324fa345c64e80270c01142e46a80f914310ace00a803f1b6e347c2858ca71aa235fc6b584630566013c300453386ea0624aa180151bd61c1c65781bd1b6a062c6f38a471ab514060c5850100290dd60dd818884671a64352869f0d220a041ba82328a5300546538d511aba))))) (q (q (q (ReplayFast.packedGroup 6 0xfec09e80e900961edc3dc87bb0f7a4ad43d187c10fea031416380890cc61b5426d8347033a1b5433191170fb20de4072803d21790676031907502ae0b7c0408d951b22209c875922f04ae51bc3eb820b217a1f6c44782290d620ec20b8c06320ea056c800815701d205cc040813d00c641d4046815b20024d7c88b8067033a198c08783fb012e03a4063818509060a5c16f806320ea02046ca8d9102e2209c875922f042a51bc3ea90bd0ffa0eec61a863705720f8c1ae82d5149d0676031907502b640040ab815282e71ec4af4407d8a1a01f20adc08d027a018c83a80e903ce44cc08a816900c641d427e8505226244840a6859508c614345be408d80c604f40bf80c103e207ac033911d05de43ac16f80812a4e162412b82a7011904f6031907501d23e541558f9500c6570c83a411d80c641d407497ba81cb143424b823d048249ec3b4845b086e106c228912481930ab4167955b1cd9019e0319075130a019c8008157256a1edca63406780ce018c83a8985256a1edc6cb80e50192079c899815b222e223408e913102ca04f208ec1150a060474af280d082b74ad43db80632cea41d209ec59505150326072806700c641d44c292b50f6e05fc07480c103e2032427381151b2e2234b9685310a0e0342072c06320ea261495a87b701d204f2065c45f16f9019e0319075130a4ad43db80e500c641d4074898500ce43ac06590bd0f1e056c3e1819d02e60d54a0c81bb091105ce0b98081076d0676040837682b74ad43db8063027a41d2065c06320ea261495a87b701d2032c09ed7bb1f29032e0319075130a4ad43db80e901960de4072d675222d032e06590010726445c0b98c968197018c83a8169192e032688b816303f1019e875806320ea261495a87b701d207e40319075130a1e3c3e6898b217a0204033815d02c61e4c7ca911704160de411a408982ae50b2031c0612002022489981c903a6075481e8f01223a025c0ce90eb072a018c3c7878d0f4e1ec4ab88f9505ae06bc88d406380c24004044913303a6072481e81d5223a03240ce90eb00c644c478082ef012e561c06580e5092e573c8964063872a3c04177850d02b6145c09e91250f561ea43e887912b0e018c126912d0b7659820cec057010208140648061200207148988517224a11ac8964177895644b2064d12d011244cc0ea911d03a63c040ce80c900ae0dca064c0c901020812064c0612002022489981c9207a043c0bb913102221ea440881d31e02025c026808108b611e4238846b2242449401f841d01561da42dd80c90416096a0cec0612002022489981c9207a043c0bb913102221ea4408879103a63c0404b804d0102067422d847908e211ac8909125007e107405587690b760324105825905be228419e419d811244cc2c395d282ef018480080892266075488e81d31e0202040bc81c5225a040c0bb4089810202248988179033a0c520e3cbb522590676044913100c24004040819d0a3a449402c846d040906760449131033a071623b912c833b02041028061200201648928499033a1ea44458ad0833b1e4440895f1090e0d5c73641778fe6022c875831105de23ca044c19d00c240040bb903d225a040c28a810f02221ea43c887a50f6206d4736808913323c04af881b1092e081c267419d8362445c03090010a2a05dc81e810f02221e943cc8f950f8e0ce20bbc1f3222e05dc0ce81c7223a07147808061200214542a3856f01023e54085912d0206081c04587f305660dce875831105de24020f9c1c7223a01848008391033a07ca197c32f2f79022688e80612002024416b8338810344b4044808109ad0d960d38f948347068c81e4357a25a310c890435382ca5d02198c0612002043c08583312079081e7ca845b08ee11c42359131224244940b0841d0932144c21e9457103d01860b58061039a0d42030cd551e0206c47ca816b223a0d4c0e181cf207a44cc0868097040e06dc88d83c7030a1ecc3da879b0f221f1c88b8061092e126489684472249018604b94290196018417796c921d60d54afa435382d60d46a6e912c8533009403f8298869f1eec1d48556869709d41de4345834e40f219ec1b51cd90ce60db911a866306747ca432f8f721e64a3b432581d20c568968bb51e01037607280dd096244b2189c15702ba40049a78f9485ff06ac81e419386a2064c9a142f795f22c1c32a86470902244448a8b010ae64f3cb44883110ae220440984a10b365af4ba1846101d2059462c42f18d9e5b4a176c3a12a521c4a16ec66d0e9d0b6e8e9820f24265b5a16bc3c718c504f6087839502790b1617585ca85270e5414995bc857b3bc41c98ec0856b1c641b942b380aa4be2158d3492da90a0638f922684ef03a42504095812a14e2135c6db0d76138c06842678622023212fd1c303ce46b2129c65510e90946b4681c0849f0f9c57f423380ca4e6a115c7ed0739089627196e6844728244fb824513dd0846a7a887e83a31b441274015802a10120d4c01505fd069600a825282fb00540be419b802a53020ccc0151279062e00a8364831300544724183802a26920b3c01524d9053e00a897e826700542544121802a0482098c0150965048e00a94ca8203005427740ef802a4baa06ac0150c69034600a86aa817718ecb9f40af802a1c8c35d92f3146205b427040ab883a) (ReplayFast.packedGroup 6 0x27604e824a81970bdc585409d822e2bd4585809d15fa138c2c380cb2dc212f4afd8ae9151a0fec1a3829718ce191c58384230ec202dc09d96c1160a0914369837f0455032e585966315d20ffc4d38af8813b2c2c57f8c67022e15c404e931681931aec27e813707165d7a063c0f529321c3205fc575109a22e42cc85688173301c58183a516bd02de2ad800c811719b493a840b1265012e2b780af143d010e08c93928047008c78781b70096382c0118f0f01163c2402a8ec100e201cc76e804302ae07e43dc83b706ee1e641aa89931d59012e01181bf1e1d008e0118edd036a012a048d3070015012e0118edd0362382c0458f0900ae3bc402a8ec100e23ab40258ee5192e00044c0404b856e30f201ec80f0251008e011803d25d23b9201ec0551d82015c778807100e600f478c804b03763ab461e82ad01723c92025c03d1e32015c77880551d82382c15b8c3d0a0a3ab201ec0571de2098c01e80551d82055c02c8f1f09ee11740258e0b02b20adc3ba8c3d255e3ab4aad81a71d91012e02581bb1d59012e02b8ef100aa3b04038806f00e601d4048402380ae3bc402a8ec100e201bc039807502723ab4025815901e2002c0118ee5012330f415680be8047008c689404b86aa015476081391d5a264c3ce87990076055c0458f0900b23c7c02b8ef109ee09a479580911dca0dbc05b877500ae012c77840b780b23c7c038807319b2117422f8f191e4e11cc080409186aa015476081391d5a264c3ce87c50076055c02c8f1f00ae3bc4038807309ee098c6d7927b1c163c9422e96471e31022e02b8055057a24aa030c1d51225012e132800b050e3c92020c04f266d002e025907500c2400404591310016145c8928041226605dc0d9400b816e3e54025907506620184800888b18a61e940d092af0f321ec40db81b5207a446c73680910f8e0b5c0059117223a0f944cc8ca91e01010605b8f95011644c4025907500c24004020851511161e943cc81a1036e40f488d87c7222e0b0489640b7809606c483a408b809641d4020817906a102060068a1e80970104033903d009644c4040959720010206033903d034e3e54040832f1cd9020617f8067809644c403380ed225a0f247364067809644c427e84551f29012e06480c7011607dc896804b18860702025c0c9207a031c7ca810d016e012c040912108c620fc2868066819303240638f95016e022c88d85470082445c1af8a0d046627d2064d12d0096031c7ca80c9019651d480040cb80824d2a064c0410a1a2dec2c790010956145c89240c7868a04e40dd8e6d00960204045911b00820c4c0bf81f90f724abcaad8489055a27d41f289fb297208da05bc04b0082365c05b8f950192032c81e8a05018e400406ec5070311032e05b8364819302dc7ca804b01020104189911703f223244628a050f7604e42a68779075227d2063c10f016e3e5402083130a9204440dd87a3258a39b205bc04b010202dc01d86e500820c4c50285490a9a1ddc10c947506aa09841e09000810303b40408e6c816f022c88d81b9222d022e0de8f95035a40f4ae181bf1cda03b402083132bd5020602080e91e02027c06e406780960104ae18797256a163c24b84b128523c02031d4bd2851012e8998595140a01060258f01225a10e4020913100ce40040258f01011640f40ef91330a2a018c83a8595010239b407680cb2249022e0258f01225a018c83a80811cda03b4020913100ce40040ab810f08724494044c94b2b4d0206896804b1e020204020913100ce400428b843922490206896804b1e0202043d48811188610e489091250cfa121a040c0672002018c83a888b058e068c7ca4041a25a018c83a80672002012c7808081176a05d40bd8f95222e042c045911d00821e943d187990f6e55ccbde80892235022e7ca804b1e0207740f4903d226610e4033900100c641d404091250a3a222c62987a506aa0d7c1b092af223642f40648238811306fc736406780963c0404080671f2a05a40e39131225a02240258f0103ca44cc03190750b2a019c7ca816900a6020407c808b08b611ac892808d8a262df2044c06320ea019c7ca80ed037639b2033c04b1e020794899806320ea019c044808d226216540fe408d80c641d4040816f0649022603380632f7641d2033c06320ea012c78081d7089a40f2025c06320ea012c81e806703b2400407481a705763e52033c04b207a069c025903d00ce40040ed9133223a018c83a80e91f2a04743db87b9256a4abc0d681ab1cda023c45095f1016a56f416f8497091243ac071825f12a9019e031907502ae03a40fc87b70f4604ec033804b207a02040d38f9502165424ab8835525da0502033c04b207a018c83a80e922620594033913303b64004044850d034e3e544a5888a8113012c81e806320ea06ac736808f00ce44cc0f0911d03b64004898816501d2069c0d68f952236042c14985cb0492542487582df092e0d8c2c690bd23862552033c06320ea44c40b2859505161eec42087b9255e1edc95a804b207a03a46ca8d91225a06ac736808f016e02d44bb95f10c960a3c24b8663093221ec892846308d61544286851508ae400412f893e8097056c800806320ea055c074817300c6056c800907502ae03a40fc806702b640040878097030a0a5c063817106aa018c83a8157011a)) (q (ReplayFast.packedGroup 6 0x191cb1891c108fe5e94442857300621cf4250859b093a556c32d8789015506ce35a8c04835f2fec26f8bff035e2f3c18e8655040106be08b81a380022fea0cece910a8a3c920cbc2970fbd0616426817f88fe195431e882b106a21cc43c849125ee0abcb52417b866a5d5413c8ce6800f065c0034179ad4a21fc38e848304a503d63ae80f482ef15d45024173973e05dc0b98b9d0dae05ec5cd86470cda05e42b7874713f602145c98b8f051a4b2c18c8b9882f305cc5ce86d72dc627ea0b9cb9502e605e45c740c9827203220bdc17713f6103c0bd91c317322e545c9890b171d05ee2c5949682e71abc2a4817282f302144fd417797225b844fd41758d6e1abc5848001182905ce2bb883a82cf09bc1d6415b8aea160461141598a8a4bda09ecc5b18f215c4636413782d6537206ac62b0e8a4802058c2970b461904bb440a582ca3202003c00701490066003801880eb001c61d4073800e122a038c0072e6501be00389b680cf001c49b4061800e235202cc00714d5015e0038a1680ab001c4f94053800e279a01bc007006d00c62b5856d09022eea011cff321fe145c884400789e2001c4cb898112e225d431c898f0d6a25a402b8575249a4cb4314895912c21b2c92c897a800f001c0118075006202c44d64031826e0154029803080ab16142c488d080a701c403782090b120034038806f0412016402a80610b16404c8ba89a322f500c600681770052232c2c589588047001c03a91791302014c02c803100c242940b98159119601648c78053004601bc03981e10b12103c826800d0676019c95e919880eb260403a80d507f604f472e88d7118609140ac413d827a4a640ba844b001501d61fd80d5027a01d40ad88c080eb0fec06a813d1212397403a8906827b14fc4f2816681ab260406a813d11f5056e48686d70e9e19ac47f93c10ade397448393e31202056c481413d9196263c4a182970cae18ec04283fb27c625844b4813d0b4a256438c832a816302c42c588da82ef26a4502858b016101d603980750dca180c2ef919c81ab0fec390806f00ae014c03983110a7e279433685a101a905d6037807325320cca0b9c055204505c6147837e82b3015c88240078eba232c00387471cba15bc03880730b1202140ac83b712b200044f089c91376056e21d865b09064b2ca74884c82b324ac02b8055060904fe1a081fe827b39744bd400780a60164261895912d2001c2b98970800f04f409f8159232a001c02c805513761b7cad94159827a04fc02c80550a8e14f44b0413f80b2015480f850d027e003448c918a827f25c472e89e11216266a09ec137027a05640ad8171027e25c20b8c05900aa15f480f84db13aa049c426884f105622b49c1899f0c8e4c64b1897a52a56462a0adc13d02b204dc0ad89d513860acc2a397a5133d056e09e8159026e056cbdb89ba82b704f409b82b300aa160480f807100ea247c27e8d291f81056609b815b02b227020add75113d504f609e8159923e1d6a09ec9c7026e014c02c84c300aa273c49f89b5203e490445d918b0ede145c9b8413780a601642618958824f15cc9474111a7ce156c92c827d27c903d619a97c700150216027811117362d8c60b8347180a2fc4042840717c90216042858b026e5402042c111009e2e6c5b180851572305c60680f52e9a12f460a8be50d5e0b441a3871f024e136c5f840f5809e2d8c60686d3010a0f440888b9b15720ff41a38c170b161d845fd80f517ca04f41ce87e90eda05069c18c04827b125c5b1813d0a3a145c5e1968917e104f6369865d07fa0a5c1a385c310ce21bc3fe876d0ee21fbc42f829105e648bc1cb80eb04e20cb4626942881eb19742118877027610d409e40858b16525c20788ea809f0214604804f010a162c3358da907f61b5cb7180f502b2168c5b3834717fe2fd40a08be9043e2f1a0acc6b900022c2a0a0cabd16ce0d1c09b8c110bb2534409d8a30826f113c43b408581ea02141a1834700022ba2042c0f5009e021431d858b0cd636a41fd86d72dc6044400081370d6a0564546962507ce1834451888124ce471c1e68617156222145578877089e2aac1cf8ab6826f18ec2c5866b1b520fec36b96e30222050435b8a8d01960be409b4159a7c2032ca7741418b161b5cb71866b1b520fec31d81112e6a228c8e38ab5026f4f84065856682571b540ff40858c76162c36b96e316ba2acc40b80011601013e07a8111009e02141a3840317fe2ff41fd840f0c761abc55994ef0002045a042cb5d009f03d42c584030ec2103c8d684bd010a2d9c54d8b65009e2d82042c761097a00342c591ad0806103c0428abd18362fa460882450bbe15248849727233d02163b084bd0b16100c20783fb01ea044431d91ad010a5e143968001160902160428be718fa2aba042c347001a46b404282d10bf604acbb88515233d004e0098335001503d60888b8d022204dc201840f15522e7c5a88141173203d444192312cf22e5a0a0caa90cae18ec5cb93831156228c43992670cea175c9f38b9126422e4a09ec6d3048a533a09bc1111729013e2ef86570c761abc2e0973504da1b1402782e7047e22a419185490a9a4f84430892f12b65b0a08ec19103dd0446206840282032bf45ac83a517cd03e6152960681eb2e64214835a81cb195497b40cb95fe027604e80cb15f5) (q (ReplayFast.packedGroup 6 0x14023963e800b503c4769045000a00648b681cb1e1e06c47d5810d22d60584094879b036a39ec00a80970f1e1eccaf88573030d00567d5810d012e00543c787b32be2061c2be8bde802b45ac7d581610f3604a2002c01522d200140a394de800b45a423b8b330086411400a852f0a5a14340b5801922da05240e581cd1e1e456401f81ad1e1e025c081847722c20494002800b05d603ac06180170f1e11843cd916f00ea0a0c89d95a3218900168b0828500ce229400280570ba644ec8b790f525be0e3c035401780763c3c04b826100a20314031878f002e1de40af913b05120a1413d916f08321f4c87a401582d605349d188ed208a06d473d81151f5637040e58f0f01ce00fca14878f007a44ec07c87030df2005201fc01922da125c24c8c7122c100f63cd810902be04a200cc019039e04dc8b4402d836a39ea00cd087026200b401e801922d645a406c80612f42143c8229159007e079495d8250807f05b40b284f71e1e025c162911b050a02ac0828059008a45748b7846b007e01bcac3878f00820d4c87a826f218a0b6c1df406f85be0bbcb2f90f480c3421c00c916b02ca45a4098913b00c2411403781e703ca456427b8f0f012e07e412482c50f76125c88d855522de5c3438a89832ca501be03090452276421c01e801922d245ac06c8165005a04c4b468fab038200ec95d84f7048e446c143916f04ea0eb2030c02d03b6499200cc01903ca23c200cd5c1208a00b48438f0f012e01c47d5815d00c2143c8ac82c5223600648b44061ab824114787816f00de45640f388f0807b00b4843813100c2458401e97a1208a02d40478f0f0182057407840c183f61edc95a80c0816b421c016803d2f424114287915900c24584098916b02ca07ec3db92b5016a3c3c04b88cf18aa56f416f911b21ea0a14a83972c816b12ec0f291bf04a100f60309161005a00f40f2829522d100f6030916101ba45ac05a9087005a04c427b952700790376843913b02c601848b0802d0262570482281fb0f6e4ad40478f0f018350a424b8c70811f11b40f295930066567a030c0612b8241140388fab021a421c09894e680e300b4a93406f812e421c89d81630b960b14177911b22d201bc87a4061805a549c8b5845f210e014401681311f5600f4bd08643208900f67d5916b210e00ec0b28c572276421c0b28203069e0e0a016d08702621434295853522c201c4016803d1cf645ac22f8051210e05948b48061210e45ac8b4913b1f560594005808f04e23294993879d28be4112030d13b1f5600ec8b5828722de5c3413a8c80807b00b489d80711f5600ec295916b0a6a458422f8051210e0594286813122d206ac822810d048e446c143970d107d00b66e080c103121afc01e816d00e23eac295916b0a6a458422f8051210e04c48b480ff00c206ac8b79045021a00b400582732e9500b60b680ff00c245bc7d5802d02ce4312060c03d0a6e161c8b49359293d00f60b680711f5614ac8b5853522c2117c028908702ca143409880c103b6079c0f2904522b23c3c161810d058a45a488d80ab00b245748b7803d075a17b441f40c1818201c684381311b8206bc07980dd037614c429b8dc1210e04c4295916b035e03cc0b4816503b6079c0f2904522b23c3c8b482c3058a141c88d80d100b2041403883710e1a54e20d7c03f026714148ae413181da03a48b48e7b25763c3a079c169227614ac8b5853522c2117c028908702ca091c8b4911b00b249f413a916e81e3549c7d540b582b251348b4408f9e1e421c89d808f0166002c0b180f103f2172c3dc82df05d24abc87a80b528de122206cc45f0b2a45848b684ab0999027e0da8131001603cc04f80d901be127c8b084b122da421c078836722d602362ca845f0119036606c81b5210d036626684b122da036450283670b2a45aa098d439055a027c0798dc11a260afc16690c5026655042aa82df05fa45bc268843921ea45748b0820d2cb25154a5840319b8203c4074916922363c3ca1c82bf059a04c409980312a8106b60d88faa833b0de49af415988be118c8b0842122b9015e13f805681cb165450240ab850a02aa060c16d250a0702055c471020a0112037c27900dd010e0e1804280c712640314031899a06bc018875d01562f0c60b8bd5037222ac41a882b0c8e0b7c156847f2382151460c865f0af61282055c31d015603044558873178e18ecb528bb8818302ac26f8b8d178e58940008af88157137c0ac888110fe20bc0558b8f105218f416f82ad01823c942a291c08183137c06080e50ae615ec5d740ab82b222040be8de91bda18f40559179033a11fc1dd83c5079645a40d6904c833b0d345ed417d8ca619545ed4159863a0562055cdef05be0ab418e830106063c940ce854502fa11f4055888102b3153cba1865317b502ae31e8829092100c60d782ad063a5b840188bc717b20b7c18e8c170c7a1954b52888110fe20a441780ab0ae60564b6640ab8caa18f423f8c5f188a32ca018d6e109be0b7c15680ab0c7607140b981c72d4a220443f8889249220a4417876f2382151407280310aee2f720e3cbcb179a0d641f3800115f50716b7084df17762ee431d96a511021db40008c670ec60eac58840ab97862f5415680ab037306cc98d40ab8c8e0b7c45588a3115a20ac41a92670ede47042a28bf10063) (ReplayFast.packedGroup 6 0xab43ae80210006002c8568193015e158c27e814b1f9a017c81480cf0216454c0238355192d00a600880190eba012a010d4df2bee131a00dc22f0eba13348cd4009853a009400d95c907be002400c80110eba0644025919a8037002400c801b005200440c8875d004100a6012829d297259fc1ef84e505065b5200dc01900220a743ae80652f91002600c801b00121c54008875c80130094004801b00320044096807f03da1d74014819d062d00a635d870c8037006400880250e460a0c23c85ff0db21d74baf95c90226069200cc011053a006434e83d900365a041fd86c105b218dc5088a0714160254506401b804a0e2400c807f00a6006c141957508de5f7c18b401b80a6004414e87590016000c00d80250712006434e83df07b2087403f819100520b449db8d59143e3f348149153085a442a029c29d00321a749da401980360044012821d00fe006402983890ece17ec3ac91550982206c05c4053acfe069c029401980fe009439185d705a21d9c2e68389041e1afcb3f814f0242109c00c4053804a01fc00d938f07121d9c2fd8011043a014c014c02916121d648aa8c1d098202e407e86530d5e02b2014c75900524552029c02500fe006c9c783890ece0b42014c00306be3f3a00dc00900221d641dc960727320efc27a80290345004614e80110d3a0f7c0d080110dae01fc02b8741081a006c0049607077e13d4010c0291409006e14e80110d3a0f7c00d81a7271d006e03f805700221b7436b840d004a49a4a37801a802301fc3a680110ec1006e2fd82d109ba088c877401180fe009414e805700b20f7c0d0829d004a01fc02b805907be0174004819d24d251bc3a687072d3e1bf4206872300421c243728053045a09ac07782e50812604c98282a126a2018489591231f1a006c77d80111ff5018611382a10036018c0308fb91ec602347df40618736018425240639d7a38bc7f78d1b2015018608581e280373f0480f91950036462a02ec07f004a015c02c840d043a0c9c39186bb01a213b438940538e46065402986bb01a101663a6840d07ae0d24a3895c905061d84b0f96d509fa070202bd7032719011e40283ec808b1d5c0014043915a15c42a492d280830c84191927a807f0cd4048403d87f250f4001403b9736029c60c40338d2a0bd2018c06917c900b608894fc804305b40c54019832a00da00bc05d0145005634a85f2800b1b6c9784003800a00ec00a8003002e0ca401080191e1d008600280e7005900662629168800b45a400a8003201e00147d580190006403c0028fab0216055401095ed210d008601084d922c1008600a916b0006403c28b801680330ca4a3a40178006403c00294751f5500568b48003201e00147d5815508ee0054822801703ee0704a4f8497013e054c7874017a10e11dcb1f4015802a005c081830a802f00147d590870062000c15d900e802b06ac73d916d0006403c0028fab021605540d0908701da005c8b080150252539c21c87970aee02647874015a10e000c80780051f56042c00a4017a10e000c80780051f56042c28e8015aa461e8c3db97bc800b06c40dd80050006403c84381571cf603b427e850522d645742319169034e41140878017002a006404491608033002cb30801904e609948b785c721e900660018021201d005627e916922d60014001900f020a005428b91e722c1005673d81a7208a005484340179cf6069c82290870006403c076815700f90056076800305a6403a002d08722da005427e8003065245ac01e90868007000ca93803f1f560014843803322d6059400c801700823c3c145878b29cd0106002908700323eac01f8643208a000c08c81d702a100fe002803b8062421a019c019000600148439527061201047d54019800a421c00c916d0b2a45ac8b48477000605bc27e8fab02ba13e42658d230d7600c46e08309029a066c822803302461be4ae195cd22de44ec3ce834b22c1000e8b4803f22d6001484381650a1a00648b6859500764574231855110821eec001916108720a2c787403b8006090c8b04003800a421c01f916b003245b42ca8435000621dc5fe4003a2d2143401f916b08be005c002908702ca00648b685950aa220f440e843d0836121c8ae84431086010c01d80028087178ca76916e807f45a40029087008600ec01f40438ab614942978005210e37040b1815d22763eac28180d106e20ee201fc03f0a5a458402885250a5e143400b8dc109fa13e427d8fab22ba132c0688487103e20743cc876b025e0984110835528e2431201fc52d22c2117427c915c806303b40188e7a802f005c7d58005210e011c01f9045021a45a47d5803b29cd00fe01f8497023245a4164814c807f0014843801922da010c01f80e522d500fe24b803f1e1e04d48b44043802e125c00c916d09c6011c0218045235a5b9c219920927620ee4264913a808f125c0029087003245b42ca916922d600fc09a8f0e808b0514286804322d645a400b8fab092e0014843801922da00ec0468b7d29ce45842338159021a58ac8b790450b8e01640ec81d70322099c8ac4043802e3eac0029087007e3c3c0eb8041a2d2411401d8642802f13f4002908722d6005ca93850d007b45a401d8b7d08c604ca01dc0ed01d239ec04f8f0e802f0014843801922da00562ca84fd22d500168b481b10032)))) (q (q (ReplayFast.packedGroup 6 0x328432c8af7181a027e2c3802c8133305c9d38b16812f30543618c8f171500ee031801b00760fcc60b8c150d5e5a3c55c8c1916c624a45e1403b80c6305406d803b020d018e01a80631832138c36d814f17f600ee5f88c170076269c5e14063806a156c35d80630db61c5c3ae80c880c700d4031875d25e501c65f88c170aea493439288a3234e196460696c117a9018e01a801b0ab61b6c3ae87cb051212b412184b6806b006c5f28035010a305c5f88bd52596213c4568140806b2f945fd8bf1027a305c5e181b3262d000e1fa8002803f57eca54801f053e018c0d38432803f006c0f88085006a5b840c79541003e006c01a808503e25b840f78147053e0124a5487212a82018c19a826b10ee156c2198439027250f4aee844900e1007e00f80f700fd00d600d808503e207bc04b86d7053600d204bc0850ec2525caa080348093005c99f4035aa4e0702011c023012e1b5c3a7866b179600d40068be4806b008c04b8be50046025c36b8bdf17d218ec5ee808f0d7622041e9870c8047008c36b80970e9e19ac0068547006a2f540c68bf0806b470c04b8023001a3032011c0350dae5d7c35d8087012e0b748e18721137e06a4051804900160b9c01140498d761c34a4792aa806b021c04b86d70e9e19ac16e91c32b2a116422b9499006a1c54b4e948f0091021e36b874f0cd64f042b782dd238602640438ae1158e10ec04f8c4110da20dc4098ac0813f176456f4087812e026400686d70e9e193c9e0856f05ba470c0438aa9013e029c05483d5014902a65738a9707ce0f5421840a7813e1b5c16e8097013200349e0856f23861afc38685d7156e02960e883f71881027e36b82dd010e2aa404b8099001a1d3c33591c30e422b2c04f8a8f0d7e031c38880650352028e9979174813f1b4456783432c4a1adc0ff8ac4810f025c04c800d0dae1d3c335864f0c564f042b782dd2386027c31d80a3158a2b2c052867511021db4043881507c6480454740a58bb22b22051c3d50c76097444188812462023c054409f95ce2b3c56e848307aa074204cc6d705ba2ae204bd3c10b12006a002c63b07c6156c00287150d5a175c400923d0b65025632487630d022a7a00ac40b279200540de81a72d4501de42888af00ed02463b080570a92004a01ec0010079000ebb58002811f49243b69353024d01b6553806d151502360008b0900c2306c35b801b25325b945b283fb270e3072044d1b30d6e1b5409f4087a4921db403b40818d1205fa00fc01f00fd01d633291c30e0e5a7a039c2cb17fd00c617d8031260e0ecc1ac830e802f020436e86d70d82005c5fe80730d5e281404296eb090a2fe45e7807517f501ce5ff8017802e022434e89f7010a021c0c893f900e62d9a044c0172dca27da043c081010a2dba00bc01b002e1b5c041c40d03221d8405e40618ec2004a00bc0610e921cfc2b7869d2792006c34e93f301021b7436b86c103225bac1ed83e107720f8cb92836d002e22a409d883910c2020c2a483cf24ee2bfa041cb0906821adc0ff8bf280c3006c0c880830e921a741ed86d700c2306a041c01b0dae103494c8761011600fa030c6dd18222d9c04083f316161acc1a0801b010a2fd45ec871d00c1020636e86d70dbe1a740408be317ce1abc0418a63010e2abc99a83e3265622a443083f302025b0c5f240878dbe020c36b82df00ad020e34e83f500cf019c00d40818dbe2fa202bc76100ad01f66338bc680eb1954a81407395362d5c5ad868114ad01c601284cd094e299a037c483236622ac451979f056901aeb9a88ab10e620d431d8573242e4714344895680d31d7401f4057866a015a028c64b02e10136028804d0a45019e206938c80cb2e3c55683fd16ad018e3ad86df2e0d018626d86c70b4a1a2c438405f8ca6084433a405d866a0ecc00540598c761c94456876f115621cc2bb96a52d7a5bf42cd827308ce152c269401f8cda4f4400f40578062002a02ac00115fd014e3369214806f17dc04380830cd20dac039844504aa00da025d6a51a0a5af2023cabf008e2acc2ba8ab0808f1cec55c40438322006a019d6eb003500a6206801a8043161c43b401b941600a44ff801b0a8e283c01080810ab6044450686c51411008601489ff0036280c01088a3234e00cc05b855b14225c845004033941e006c5068761076a284425e800c8053006c2a38a03140a15cc0148a010ab6283462e8a0e8053280c00d850d001a5d44508401b8052283c50188c9118a281401088ab114622b441a887324ce469c3b7803313fe006c508817724c627da019c63b090619542b9825d2d4a4b2c250849b0b2e166c13980eb08c20292010c021141d006e5028a0f104200cc0238a010086006a023c029141a19ac991872109c609ac21182250286046c4fb82b1086a28242eb86512db1010e35b926714061c7426d88850c2a1df44fb4033a4ce2814501858514024c844fe4029941e280c37280471156228c4398033140a1d8401489ff097a010c50040298d5e280c23d825d07d210d42eb8028808f0dec50740339422280c8d381772e4500a6b778a088043205400dc00113e9006630d8216802354642724003836a000a004c0550305000e0018009003200443ae829d004a0644b40856329720f7c64b84e5050600ca001c029004a004400c800900361b94096807f0786) (q (ReplayFast.packedGroup 6 0x306c3438bfe802f13340028acf259637a40c2400b800a006c02784cd173e0a5c32b84810c7a37a414083690002245c08b40098036002497d85892dc21b7c5cf8abd2e0e0a5c0054009809e1334b708b9f17fe2af438f8297001200dc005cbff009e2f642668589000a2fd42b98de319261862004c04f17b216243a2886317e900165e3801b000a005c4a68951177e2be435b8035009e2ee400496e100b22eea004c005006a18ec00b800300fa2be435b87271146471c5c68aab186a2d52002cbc9006a0104397875d000a011c011802a800b1cbc3ae800900362f1c024863b0ca60104a7084df2d5a0f8cb11951100161b3c366831d0bfa4cec5b6800517750026020801b03221cbc021875d00560fec8d582a70c9a011c28d8008808f0cd402340498002026a015c001178e18ec5df8bbd15f22d5435b82f080171cbc3ae8041001650c4919802a808f50c4005404382b630ac2bd8c2080572f1c5de802b177101065aa8b8d178e005c4248af8802b01cc00a943d002600d200ad43d29c2006a009c0030ebe0054034805d01ea004c2ba83b4807f195441a887326e500ee31d808f0ae653e201bc761042500ce0768e74805f0f9c065402797d230445ec889b178d005600a8025ad02006a00ac01500690066003801a802b000c60e8019002a009c012938716c9009e0128019002a0b8a011c3fb25320e9a00cc0190006307a00ccbc70046194c1fa802f00321b0c1fd9237117221ccba1882b0c7a017c0018045091e00c432986c3246e22dc43087eb0bde1acc1e182ad07de201c0018899157a26345b3833f004e0102018c4df003500660018c9118f630dc5fe8653090218f49ad80bf17ce20ac43996cd29c65d0c05985d7063a023403f80190532109418693b6805f2c2c5848003004a0dec45191a70a722c32012c3fb00474a6400d401f809e006a00cd3dd004a0e2400c4017800200d2008cbf7172621245ad400d8022130400a84dd06fa121400684b5010a03340358034801b130400884dd06fa0054001800d0e52228c93396e1010a040496580cc8023137460e84c1002a0df422996db249e4c6c08080cd1146138c04f91a7090a15d432c8010802b1abc07d4011960a2d841d28c0e801b130404e83e708d1001e00393d51562000c55f8035157a2a340c88007235629241f5865315361b3c8d18ab2800f000c01a83fb157a011c45a876d000220545464003800e0044205800307ea4f2c151808b0cda001c2fe801b02f65b8428d800d03220534b7a400d88164f2c3b0801b0546022c003803500060c6c0ef805b26824fe499e96d4800f006c0038085081a000c1f184cd03225b940db81bf037a01dc1508031207641bc22a8f8c800f00d4206800306365b940c882a7002e1c8c33693cb0546014c03d851b27f21d84069869505da00dc0708014800700cc00d801f000e538404284cd2a32000c01a96e503222714036940107ba0f6c00687612daa135411883052a4e0e345464007803e53841dc80230dfa1024003802f010a000c00b8723006a037cb728191138a10fc03983dd158606a410d96f500ea07dc56d859b075e215c983830f279e0eca00fd51900061c8c00f80432d4650441ee818105c2188c31582a908120b940cc801b010a037c88c8e7713ae1514785401faa3200d403884cd003e010cb51940128220cd43b091190c224d84b51941100920f6c19b8589001a5b5200fc00300360644b51941100922a745518aa71542295c2b785890129000e16f8003002300fc19a4003803e00ec16f80572dca587c00183f50e8e00440cf91aa80af007c0fb803500ae0c7c16f82fb260e18ec532801b010a2984014c573011e22c200fc029002e01843aa95ad006a015c18f803b05be007c17d930714ca298431d806b0d061adca5b940b07c6035200fc06100c65b941fa801f275901860318057003600d418f82df010a16240ed806107c65b9401a82fb260e2994531873314c1018601a941127660182031c063023a006a031c03500ae0c7c16f801b010a1624b7596e500c30bec9838a6514c629841838a4e80af015c00d8085006a5bacb72807700c22f7c5808bcf14ce2fb42be806e80c301845e58b5714c22f340448afa80c318ecb5288810eda023c53291b315fd015e01a801b010a5b945ec8bf514e20a3c31f81790b46302201dc03b0052008a01dc03b007f5b9400d403b807e00d4031800d05be018401d800b063e0beca0580910772543452b403f80c60b7c0338071006a018402b803b007e002c31d86af05f60e044d7805c80e3021400d406786920fc4033406380f2006a008d3810021014e20580528077005c06b4035803600ec0428bd5006a006c01d806300e22fc460b8bfb08ea29b203bc5892df2020c3328433037a2712038d6e11571018e01a801b00765b8455c8035003600ec03183e3010a2fc460b8bfb17aa5b945b18573173601dc4018c3480c702145f88c170e32018c2068bd50906198c5cd80b11809018e27180850b121b7cb33801f2e0e1aec2ad887724125d5a01dc035003600ec0318c15012e306460b86af09c60264038931b178501c65f888a9114621848d3976100e2036c5c08c4903221cdc04f8ae310465a4c0fa923280e3305c3578bf10aea328432c8607181a027c5b883cf0a8e01c204ccbf1167615d404c88a3234e) (ReplayFast.packedGroup 5 0x15d4533400d80020044007800d0ca60014004863b002a015435b8012802b00241d184812e9e15d45ef401397da1eb45ee400d8002003c00680090e6222ac439800900221d743e585d70175003e0088007000a002408f83eb074615d4580400d8002006c00480110ca6001c3b08175007a06449de84b9001a0ee44519043234e1cd400780150089003e3b0800f036e06f40df915120fe3e8c01985950c8500460028bf7000e006c0048a7300222fac00b800900022c3460e8b6909c646cc455886b0902027c0108c13086a169432886d300a2170c45e8abf0476208c5d04011801229cc0008b0d2366228c9338018800f0014004863b000e00445fb8ba1000200bc58686b70e4e228c933801317d600669908c00802700445fb80090026005e0138c0080270044003800100122e840178005161a1adc31d87271156006c60e84e310e6161c0168c130eba289c1ad4011800e002400080110012001c0008005074615d45808b5d003a128a003c0250062001c0048bf700263002003c00901420fd4002801700360e8ca7080070aea0024002892916b9005e00d83f529c200240028aff16b61adc4948018801709cc23f80090c7620ac49d849108ca002c2d185a50b4e37a4217876110321b94429400b88fe195431d8719117a182404981968013002c60f800917d22ffcb9e88b52492005c002400997fe002400591b1183d00260058c1f0ca6002439a86cf16cd002645c80090056002c60f887300510026004800b8e5e002a004cc1b183e2ffc01b88b910e60024014d4e300090026014850d1836175c2ef8009182100a65ff8be91836307c2a48579005100de2908bf480132fa49f38bd90caa1b843b08c1b000a18f423f8bff099a37a46f68009183e15ec20f88b9106a21cc01f8879238a19a455e402b8012175c3ae87ca8013000c004400b8006002a014c6131811009e071817d0c76009c9268483011e00a401d8991106222040b282770936012cadd402781c6009c5ed40138002006c00386570322000c3ae80130c7600ac94c9343000a0fec19f89a716d22c3435b88152f5204ac2eb87cb17d500ae00180f50aea009e1d1800480472bd435b8aa900d62e3a008c01115fd002e0058c1e802f2fa49908bf480172fd4004800b002e15f42b8801b009e312a00bcc650ae6007c61f400b80122fa400280170016120400487610dae2ffc990884d0036013c41a80050c7a2af45ec80270cda00fa00bc00516ce1b545ff865709b6120431e9321080221344259267236e20ac439883910aa00e424686750cf201342cb84650642152cb6f400b96ce4bec005801b009e001400b840f010e))) (q (ReplayFast.packedGroup 2 0x40038003001a05cc00f8022801b0024002800b0002001c0018719005e0d6439888ab1146499c00d804f001a2f2cb708aad00ca5e5c57d400d824e15cc040400b8002001c0018005001218ec02a8b93049e1adc0068bcd0caa133439397a91156002c100400d803e001e0048011000e00140068a650746) (q (ReplayFast.packedGroup 1 0x7c003800300020024007802f001a002c002801b16022f3c35b93b90a22228c5ef91c72dc22acc61a8b5c801f003400380031729003600280090016) (ReplayFast.packedGroup 0 0x35000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35939 : (runProg 6 (evenMask 217) (s35939,get4 s35939 0) p35939).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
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
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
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
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h40 h64 h78 h91 h96 h106 h110 h112 h114 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35939 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3594,(R Z7237 u64 64),(R u1 Z4 1)⟩,⟨(R (R Z783 u15 15) u32 32),(R (R (R Z4982 u15 15) u32 32) u96 96),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1568,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1568,Z1568⟩,⟨(R Z2716 u114 114),Z6719,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R u68 Z169 68),Z3827,(R Z7447 u40 40),(R u68 Z169 68)⟩,⟨(R u68 Z1010 68),(R (R Z5170 u109 109) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),(R (R (R Z5839 u112 112) u114 114) u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2916 57),Z6861,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4220,(R Z7620 u40 40),(R u68 Z377 68)⟩,⟨Z1163,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1163,Z1163⟩,⟨(R u106 Z2177 106),Z6182,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3093,(R Z6981 u64 64),Z3093,Z3093⟩⟩,⟨⟨Z618,(R (R (R Z4456 u32 32) u96 96) u120 120),(R Z7802 u64 64),Z618⟩,⟨Z1336,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1336,Z1336⟩,⟨Z2415,Z6462,Z2415,Z2415⟩,⟨Z3373,(R Z7106 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3647,(R Z7281 u40 40),(R u65 Z23 65)⟩,⟨Z879,(R (R Z5022 u15 15) u112 112),Z879,Z879⟩,⟨(R u65 Z1689 65),(R (R Z5655 u102 102) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2740 117),Z6743,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3868,(R Z7476 u40 40),(R u65 Z206 65)⟩,⟨(R u117 Z1062 117),(R (R Z5214 u91 91) u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2001 u40 40),Z5978,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u121 Z2940 121),Z6892,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4309,(R Z7666 u64 64),(R u65 Z431 65)⟩,⟨Z1189,(R Z5382 u109 109),Z1189,Z1189⟩,⟨Z2212,Z6258,Z2212,Z2212⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7022 u40 40),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z4518,(R Z7852 u64 64),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1396,(R (R Z5520 u32 32) u96 96),Z1396,Z1396⟩,⟨Z2507,(R Z6510 u40 40),Z2507,Z2507⟩,⟨Z3420,Z7126,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3727,Z7351,(R u68 (R u65 Z62 65) 68)⟩,⟨Z928,(R (R Z5054 u15 15) u126 126),Z928,Z928⟩,⟨Z1789,Z5724,Z1789,Z1789⟩,⟨(R u53 Z2758 53),Z6783,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z281,(R Z4056 u15 15),Z7520,Z281⟩,⟨Z1108,(R (R Z5251 u102 102) u112 112),Z1108,Z1108⟩,⟨Z2024,Z6046,Z2024,Z2024⟩,⟨Z2999,(R Z6916 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z517,(R (R Z4371 u32 32) u96 96),(R Z7704 u64 64),Z517⟩,⟨(R u57 Z1239 57),(R (R Z5404 u114 114) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2239,(R Z6326 u40 40),Z2239,Z2239⟩,⟨Z3244,Z7048,Z3244,Z3244⟩⟩,⟨⟨(R u78 Z699 78),(R Z4616 u126 126),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1446 u96 96),(R (R (R (R Z5592 u32 32) u96 96) u102 102) u114 114),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2635,(R Z6568 u64 64),Z2635,Z2635⟩,⟨Z3489,(R Z7160 u40 40),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3778,(R Z7417 u40 40),(R u4 Z152 4)⟩,⟨Z970,(R (R Z5116 u32 32) u96 96),Z970,Z970⟩,⟨(R u4 Z1828 4),(R Z5795 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2821 53),Z6818,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z332,(R (R Z4139 u32 32) u96 96),Z7567,Z332⟩,⟨Z1130,(R Z5293 u112 112),Z1130,Z1130⟩,⟨(R u57 Z2102 57),Z6118,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3039 121),(R Z6953 u40 40),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4436 u32 32) u96 96),(R Z7753 u64 64),(R u4 Z561 4)⟩,⟨Z1302,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1302,Z1302⟩,⟨(R u106 Z2282 106),Z6394,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126),Z7075,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126)⟩⟩,⟨⟨Z747,(R Z4696 u120 120),Z747,Z747⟩,⟨Z1499,(R (R (R Z5619 u32 32) u96 96) u114 114),Z1499,Z1499⟩,⟨Z2673,(R Z6654 u40 40),Z2673,Z2673⟩,⟨Z3547,(R Z7196 u40 40),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3603,(R Z7247 u64 64),(R u1 Z10 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R (R Z4986 u15 15) u32 32) u96 96),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1593,(R (R (R (R Z5641 u32 32) u96 96) u114 114) u126 126),Z1593,Z1593⟩,⟨(R u53 Z2722 53),Z6729,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3831,(R Z7455 u40 40),(R u68 Z173 68)⟩,⟨(R u68 Z1016 68),(R Z5192 u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z5855 u114 114) u126 126),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u57 Z2926 57),(R Z6868 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z387,(R Z4240 u120 120),(R Z7626 u64 64),Z387⟩,⟨Z1167,(R (R Z5349 u32 32) u96 96),Z1167,Z1167⟩,⟨(R u106 Z2182 106),Z6202,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3097,(R Z6991 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R (R Z4461 u32 32) u96 96) u126 126),(R Z7817 u64 64),(R (R Z622 u14 14) u15 15)⟩,⟨Z1340,(R Z5500 u91 91),Z1340,Z1340⟩,⟨Z2446,(R Z6471 u40 40),Z2446,Z2446⟩,⟨Z3380,Z7110,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3672,(R Z7291 u64 64),(R u65 Z27 65)⟩,⟨Z888,(R (R (R Z5029 u15 15) u109 109) u112 112),Z888,Z888⟩,⟨Z1706,(R (R Z5678 u102 102) u126 126),Z1706,Z1706⟩,⟨(R u117 Z2744 117),Z6752,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3876,(R Z7482 u64 64),(R u65 Z213 65)⟩,⟨(R u117 Z1069 117),(R (R Z5222 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2007,Z5994,Z2007,Z2007⟩,⟨(R u121 Z2944 121),Z6898,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z7675 u40 40),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1203 u32 32),(R Z5388 u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2221,Z6282,Z2221,Z2221⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7035 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4528 u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1409,(R (R Z5562 u109 109) u120 120),Z1409,Z1409⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6529 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3427,Z7135,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z88,Z3735,(R Z7383 u40 40),Z88⟩,⟨Z940,(R (R Z5060 u32 32) u96 96),Z940,Z940⟩,⟨Z1802,(R (R Z5734 u112 112) u120 120),Z1802,Z1802⟩,⟨(R u53 Z2762 53),Z6788,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z306 u15 15),(R (R (R Z4071 u15 15) u32 32) u96 96),(R Z7538 u64 64),(R Z306 u15 15)⟩,⟨Z1116,(R Z5262 u114 114),Z1116,Z1116⟩,⟨Z2028,Z6062,Z2028,Z2028⟩,⟨(R u57 Z3003 57),(R Z6931 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z540 u91 91),Z4411,(R Z7718 u40 40),(R Z540 u91 91)⟩,⟨(R u121 Z1268 121),(R Z5408 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2248,(R Z6348 u64 64),Z2248,Z2248⟩,⟨Z3256,Z7056,Z3256,Z3256⟩⟩,⟨⟨Z735,(R (R Z4636 u109 109) u120 120),Z735,Z735⟩,⟨Z1459,(R (R (R Z5597 u32 32) u96 96) u102 102),Z1459,Z1459⟩,⟨Z2658,(R Z6598 u64 64),Z2658,Z2658⟩,⟨Z3498,(R Z7166 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3787,Z7423,(R u4 Z156 4)⟩,⟨(R u4 Z980 4),(R (R (R Z5121 u32 32) u96 96) u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1848 68),(R Z5802 u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2845 117),Z6824,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4179,Z7576,(R u4 Z339 4)⟩,⟨Z1135,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1135,Z1135⟩,⟨(R u121 Z2123 121),Z6134,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3073 u64 64),Z6961,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4440 u32 32) u96 96) u109 109),(R (R Z7758 u40 40) u64 64),(R u68 Z574 68)⟩,⟨Z1311,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1311,Z1311⟩,⟨(R Z2316 u46 46),Z6406,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3323,(R Z7081 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z751,Z4727,Z751,Z751⟩,⟨Z1509,(R (R (R Z5623 u32 32) u96 96) u126 126),Z1509,Z1509⟩,⟨Z2679,(R (R Z6669 u40 40) u64 64),Z2679,Z2679⟩,⟨Z3574,(R Z7209 u40 40),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3620,(R Z7259 u40 40),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4990 u15 15) u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R (R Z5645 u32 32) u96 96) u126 126),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u53 Z2728 53),Z6733,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3839,(R Z7462 u40 40),(R u1 Z180 1)⟩,⟨(R u53 Z1032 53),Z5199,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5872 u126 126),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u121 Z2932 121),(R (R Z6873 u40 40) u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4261 u32 32) u96 96),Z7635,(R u1 Z401 1)⟩,⟨Z1176,(R (R Z5355 u102 102) u109 109),Z1176,Z1176⟩,⟨Z2193,Z6222,Z2193,Z2193⟩,⟨Z3101,(R Z7003 u40 40),Z3101,Z3101⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4465 u32 32) u96 96),(R Z7826 u64 64),(R u78 Z628 78)⟩,⟨Z1347,(R (R Z5512 u32 32) u96 96),Z1347,Z1347⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z6489 u64 64),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3386,Z7115,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3682,(R Z7301 u40 40),(R u65 Z31 65)⟩,⟨Z911,(R (R Z5035 u15 15) u109 109),Z911,Z911⟩,⟨(R u106 Z1740 106),(R (R (R Z5691 u102 102) u112 112) u126 126),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u117 Z2749 117),Z6762,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z225,Z3880,(R Z7495 u40 40),Z225⟩,⟨Z1087,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1087,Z1087⟩,⟨Z2012,Z6010,Z2012,Z2012⟩,⟨(R u57 Z2948 57),Z6902,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4334 u91 91),(R Z7681 u64 64),(R u78 Z472 78)⟩,⟨Z1211,(R (R Z5393 u109 109) u120 120),Z1211,Z1211⟩,⟨Z2228,Z6294,Z2228,Z2228⟩,⟨Z3230,Z7039,Z3230,Z3230⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z4543,(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R Z1420 u32 32),(R (R Z5568 u112 112) u120 120),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2576,Z6538,Z2576,Z2576⟩,⟨Z3443,(R Z7144 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3741,Z7398,(R u4 (R u1 Z92 1) 4)⟩,⟨Z947,(R Z5082 u114 114),Z947,Z947⟩,⟨Z1813,(R Z5740 u114 114),Z1813,Z1813⟩,⟨(R u53 Z2807 53),Z6798,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z317,(R Z4080 u15 15),(R Z7551 u64 64),Z317⟩,⟨Z1121,(R Z5277 u109 109),Z1121,Z1121⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z6078 u40 40),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u57 Z3013 57),Z6935,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z545 u91 91),(R (R (R Z4423 u32 32) u96 96) u102 102),(R Z7726 u64 64),(R Z545 u91 91)⟩,⟨(R u121 Z1280 121),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2264 u42 42),Z6362,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3260,(R Z7067 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z739,(R (R Z4650 u112 112) u114 114),Z739,Z739⟩,⟨Z1474,(R (R (R Z5602 u32 32) u96 96) u114 114),Z1474,Z1474⟩,⟨Z2662,Z6618,Z2662,Z2662⟩,⟨Z3505,Z7173,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3794,Z7429,(R u68 Z161 68)⟩,⟨(R u4 Z987 4),(R (R (R Z5125 u32 32) u96 96) u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1857 68),(R (R (R Z5819 u109 109) u112 112) u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2866,(R Z6833 u40 40),Z2866,Z2866⟩⟩,⟨⟨(R u4 Z351 4),(R Z4194 u91 91),(R Z7587 u64 64),(R u4 Z351 4)⟩,⟨Z1151,(R Z5322 u91 91),Z1151,Z1151⟩,⟨(R u106 Z2166 106),Z6150,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3084,(R Z6970 u64 64),Z3084,Z3084⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4444 u32 32) u96 96) u112 112),(R Z7770 u40 40),(R u68 Z583 68)⟩,⟨Z1317,(R (R Z5460 u91 91) u120 120),Z1317,Z1317⟩,⟨Z2402,Z6422,Z2402,Z2402⟩,⟨Z3339,Z7088,Z3339,Z3339⟩⟩,⟨⟨Z755,(R (R Z4925 u15 15) u102 102),Z755,Z755⟩,⟨Z1531,(R (R (R (R Z5628 u32 32) u96 96) u109 109) u120 120),Z1531,Z1531⟩,⟨Z2684,Z6678,Z2684,Z2684⟩,⟨Z3581,Z7225,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,Z7270,(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R Z5007 u15 15),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R (R Z5649 u32 32) u96 96) u120 120),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u53 Z2736 53),Z6737,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z187 1),Z3859,Z7469,(R u1 Z187 1)⟩,⟨(R u117 Z1053 117),(R Z5204 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1995,Z5962,Z1995,Z1995⟩,⟨(R u121 Z2936 121),Z6886,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4291 u114 114),(R Z7646 u40 40),(R u65 Z424 65)⟩,⟨Z1180,(R Z5360 u102 102),Z1180,Z1180⟩,⟨Z2200,Z6238,Z2200,Z2200⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7015 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z639,(R (R Z4490 u102 102) u114 114),(R (R Z7836 u40 40) u64 64),Z639⟩,⟨Z1364,(R (R Z5516 u32 32) u96 96),Z1364,Z1364⟩,⟨(R (R Z2477 u46 46) u64 64),Z6494,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3413,Z7119,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3719,Z7330,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z916 u114 114),(R (R Z5044 u15 15) u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1773,(R Z5717 u109 109),Z1773,Z1773⟩,⟨(R u53 Z2754 53),Z6779,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z256 78),Z3884,(R Z7506 u40 40),(R u78 Z256 78)⟩,⟨Z1094,(R (R (R Z5243 u32 32) u96 96) u120 120),Z1094,Z1094⟩,⟨Z2018,(R Z6028 u64 64),Z2018,Z2018⟩,⟨(R u57 Z2955 57),Z6909,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4359 u91 91),Z7695,(R u106 (R u78 Z485 78) 106)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5397 u112 112) u114 114),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2235,Z6310,Z2235,Z2235⟩,⟨(R Z3234 u64 64),Z7043,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4598 u114 114),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R (R Z5587 u32 32) u96 96) u102 102),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2584,Z6558,Z2584,Z2584⟩,⟨Z3470,(R Z7152 u40 40),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3761,(R Z7410 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z966,(R Z5101 u91 91),Z966,Z966⟩,⟨Z1817,(R (R Z5790 u109 109) u114 114),Z1817,Z1817⟩,⟨(R u53 Z2817 53),Z6806,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z327,(R (R Z4106 u15 15) u120 120),(R (R Z7556 u40 40) u64 64),Z327⟩,⟨Z1126,(R Z5287 u109 109),Z1126,Z1126⟩,⟨Z2083,(R Z6100 u64 64),Z2083,Z2083⟩,⟨(R u121 Z3027 121),Z6941,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4428 u32 32) u96 96),(R Z7740 u64 64),(R u4 Z554 4)⟩,⟨Z1293,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1293,Z1293⟩,⟨(R u106 Z2270 106),(R Z6377 u40 40),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u126 126),Z7071,(R (R (R Z3312 u96 96) u120 120) u126 126),(R (R (R Z3312 u96 96) u120 120) u126 126)⟩⟩,⟨⟨Z743,(R Z4676 u114 114),Z743,Z743⟩,⟨Z1495,(R (R (R Z5606 u32 32) u96 96) u126 126),Z1495,Z1495⟩,⟨Z2667,Z6634,Z2667,Z2667⟩,⟨Z3540,Z7190,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3806,Z7436,(R u68 Z165 68)⟩,⟨(R u68 Z1002 68),(R Z5142 u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1863 68),(R (R Z5834 u109 109) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2883 u40 40) u64 64),Z6846,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4203 u32 32) u96 96),Z7603,(R u68 Z367 68)⟩,⟨Z1158,(R (R (R Z5340 u32 32) u96 96) u102 102),Z1158,Z1158⟩,⟨(R u110 (R u106 Z2173 106) 110),(R Z6166 u64 64),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨Z3088,Z6975,Z3088,Z3088⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4450 u32 32) u96 96),(R (R Z7786 u40 40) u64 64),(R u68 Z590 68)⟩,⟨Z1328,(R (R Z5479 u91 91) u126 126),Z1328,Z1328⟩,⟨Z2407,Z6442,Z2407,Z2407⟩,⟨Z3353,Z7095,Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z4954 u15 15) u91 91) u102 102),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R (R Z1548 u96 96) u126 126),(R (R (R Z5633 u32 32) u96 96) u112 112),(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨Z2701,(R Z6712 u64 64),Z2701,Z2701⟩,⟨Z3586,Z7230,Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3596,Z7240,(R u1 Z7 1)⟩,⟨(R (R Z784 u14 14) u32 32),(R (R (R (R Z4983 u15 15) u32 32) u96 96) u109 109),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1571,(R (R (R Z5638 u32 32) u96 96) u114 114),Z1571,Z1571⟩,⟨(R Z2717 u120 120),Z6720,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u68 Z170 68),Z3828,Z7448,(R u68 Z170 68)⟩,⟨(R u68 Z1012 68),(R (R Z5174 u112 112) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1885 53),(R (R Z5843 u112 112) u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2917 57),(R Z6862 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4224 u109 109),(R Z7621 u40 40),(R u68 Z378 68)⟩,⟨Z1164,(R (R (R Z5346 u32 32) u96 96) u114 114),Z1164,Z1164⟩,⟨(R u106 Z2178 106),Z6186,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3094,Z6984,Z3094,Z3094⟩⟩,⟨⟨Z619,(R (R Z4457 u32 32) u96 96),(R Z7803 u40 40),Z619⟩,⟨Z1337,(R (R (R Z5492 u91 91) u112 112) u126 126),Z1337,Z1337⟩,⟨Z2418,Z6466,Z2418,Z2418⟩,⟨Z3375,Z7107,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3649,(R (R Z7282 u40 40) u64 64),(R u65 Z24 65)⟩,⟨Z882,(R (R Z5023 u15 15) u114 114),Z882,Z882⟩,⟨(R u65 Z1692 65),(R (R Z5656 u102 102) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2741 117),Z6746,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3873,(R Z7477 u40 40),(R u65 Z207 65)⟩,⟨(R u117 Z1064 117),(R (R Z5215 u91 91) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2003,Z5982,Z2003,Z2003⟩,⟨(R u121 Z2941 121),Z6893,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z436,Z4310,(R Z7667 u40 40),Z436⟩,⟨Z1192,(R Z5383 u112 112),Z1192,Z1192⟩,⟨Z2215,Z6262,Z2215,Z2215⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7025 u40 40),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4520,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1397,(R Z5536 u114 114),Z1397,Z1397⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6514,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3422,(R Z7127 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3729,(R Z7352 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z932,(R Z5055 u15 15),Z932,Z932⟩,⟨Z1790,(R (R Z5725 u109 109) u112 112),Z1790,Z1790⟩,⟨(R u53 Z2759 53),Z6785,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4064 u15 15) u91 91),(R Z7525 u40 40),(R Z302 u15 15)⟩,⟨Z1113,Z5259,Z1113,Z1113⟩,⟨Z2025,Z6050,Z2025,Z2025⟩,⟨(R u57 Z3000 57),Z6917,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4372 u32 32) u96 96),(R Z7706 u40 40),(R Z518 u15 15)⟩,⟨(R u57 Z1242 57),(R Z5405 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2240,Z6330,Z2240,Z2240⟩,⟨Z3245,Z7051,Z3245,Z3245⟩⟩,⟨⟨Z732,Z4620,Z732,Z732⟩,⟨Z1447,(R (R (R (R Z5594 u32 32) u96 96) u102 102) u120 120),Z1447,Z1447⟩,⟨Z2639,Z6570,Z2639,Z2639⟩,⟨Z3491,(R Z7161 u40 40),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3780,Z7420,(R u4 Z153 4)⟩,⟨(R u4 Z973 4),(R (R Z5118 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1833 4),(R (R Z5798 u112 112) u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2822 53),Z6821,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z333,(R (R Z4140 u32 32) u96 96),Z7568,Z333⟩,⟨Z1131,(R (R Z5294 u112 112) u120 120),Z1131,Z1131⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6122,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z3050 u91 91),Z6957,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4437 u32 32) u96 96) u109 109),(R Z7754 u40 40),(R u4 Z563 4)⟩,⟨Z1305,(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),Z1305,Z1305⟩,⟨(R u106 Z2284 106),(R Z6398 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3317,(R Z7076 u40 40),Z3317,Z3317⟩⟩,⟨⟨Z748,Z4698,Z748,Z748⟩,⟨Z1500,(R (R Z5620 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2675,(R Z6661 u40 40),Z2675,Z2675⟩,⟨Z3548,Z7197,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3609,(R Z7251 u40 40),(R u1 Z11 1)⟩,⟨Z811,(R (R (R (R Z4987 u15 15) u32 32) u96 96) u120 120),Z811,Z811⟩,⟨Z1594,(R (R (R Z5642 u32 32) u96 96) u114 114),Z1594,Z1594⟩,⟨(R u53 Z2724 53),(R Z6730 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3833,Z7459,(R u68 Z174 68)⟩,⟨Z1018,(R Z5193 u91 91),Z1018,Z1018⟩,⟨Z1931,(R (R Z5860 u114 114) u126 126),Z1931,Z1931⟩,⟨(R u57 Z2929 57),(R Z6869 u40 40),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4242,(R Z7631 u64 64),(R u1 Z389 1)⟩,⟨Z1169,(R (R (R Z5350 u32 32) u96 96) u126 126),Z1169,Z1169⟩,⟨(R u106 Z2186 106),Z6206,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3098,(R Z6995 u40 40),Z3098,Z3098⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R (R Z4462 u32 32) u96 96) u126 126),(R Z7820 u40 40),(R (R Z623 u14 14) u15 15)⟩,⟨Z1343,(R (R Z5505 u91 91) u120 120),Z1343,Z1343⟩,⟨Z2447,Z6474,Z2447,Z2447⟩,⟨Z3382,Z7111,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3675,(R Z7292 u64 64),(R u65 Z28 65)⟩,⟨Z890,(R (R (R Z5030 u15 15) u109 109) u114 114),Z890,Z890⟩,⟨Z1712,(R (R (R Z5680 u102 102) u109 109) u112 112),Z1712,Z1712⟩,⟨(R u117 Z2745 117),Z6753,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3877,Z7486,(R u65 Z214 65)⟩,⟨Z1070,(R (R (R Z5235 u32 32) u96 96) u102 102),Z1070,Z1070⟩,⟨Z2008,Z5998,Z2008,Z2008⟩,⟨(R u121 Z2945 121),Z6899,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z464 u42 42),(R (R (R Z4320 u32 32) u91 91) u96 96),(R Z7676 u40 40),(R Z464 u42 42)⟩,⟨(R Z1207 u32 32),Z5389,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2222,Z6286,Z2222,Z2222⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7036 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z4536,(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R Z1415 u32 32),(R Z5563 u109 109),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6530 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3428,(R Z7136 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3737,(R Z7386 u40 40),(R u4 (R u1 Z89 1) 4)⟩,⟨Z941,Z5068,Z941,Z941⟩,⟨Z1803,(R (R Z5736 u112 112) u126 126),Z1803,Z1803⟩,⟨(R u53 Z2763 53),Z6790,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z307 u15 15),(R (R (R Z4072 u15 15) u32 32) u96 96),(R Z7540 u40 40),(R Z307 u15 15)⟩,⟨Z1117,Z5263,Z1117,Z1117⟩,⟨Z2029,Z6070,Z2029,Z2029⟩,⟨(R u57 Z3010 57),Z6932,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z541,Z4420,(R Z7720 u40 40),Z541⟩,⟨(R u121 Z1270 121),(R Z5410 u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2249,Z6350,Z2249,Z2249⟩,⟨Z3257,Z7061,Z3257,Z3257⟩⟩,⟨⟨Z736,(R Z4638 u109 109),Z736,Z736⟩,⟨Z1461,(R (R Z5599 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2659,Z6602,Z2659,Z2659⟩,⟨Z3500,Z7170,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3789,Z7426,(R u4 Z157 4)⟩,⟨(R u4 Z982 4),(R (R Z5122 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1851 68),(R (R Z5805 u114 114) u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2846 117),Z6827,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4182 u126 126),(R Z7577 u64 64),(R u4 Z340 4)⟩,⟨Z1137,(R Z5316 u91 91),Z1137,Z1137⟩,⟨(R u121 Z2125 121),Z6138,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3074 u64 64),Z6964,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4441 u32 32) u96 96) u112 112),(R Z7762 u64 64),(R u68 Z577 68)⟩,⟨Z1312,(R (R Z5445 u91 91) u102 102),Z1312,Z1312⟩,⟨(R Z2318 u46 46),Z6410,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3327,Z7083,Z3327,Z3327⟩⟩,⟨⟨Z752,(R Z4732 u126 126),Z752,Z752⟩,⟨Z1518,(R (R Z5624 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2680,(R (R Z6670 u40 40) u64 64),Z2680,Z2680⟩,⟨Z3575,(R Z7214 u64 64),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3632,(R Z7264 u64 64),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5000 u15 15) u102 102) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5646 u32 32) u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2729 53),Z6734,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3840,Z7466,(R u1 Z181 1)⟩,⟨(R u53 Z1033 53),(R Z5200 u109 109),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z1949 u46 46),Z5947,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2933 121),(R Z6882 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4262 u32 32) u96 96),(R Z7637 u40 40),(R u1 Z405 1)⟩,⟨Z1177,(R (R Z5356 u102 102) u112 112),Z1177,Z1177⟩,⟨Z2194,Z6226,Z2194,Z2194⟩,⟨Z3102,Z7007,Z3102,Z3102⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4466 u32 32) u96 96),(R Z7832 u64 64),(R u78 Z631 78)⟩,⟨Z1349,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1349,Z1349⟩,⟨(R (R Z2451 u109 109) u112 112),(R Z6490 u64 64),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3388,Z7116,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3683,Z7305,(R u65 Z32 65)⟩,⟨(R Z913 u114 114),(R (R (R Z5036 u15 15) u112 112) u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R Z1761 u102 102) u114 114),(R (R (R Z5696 u102 102) u114 114) u126 126),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u117 Z2751 117),Z6764,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z228,Z3881,(R Z7500 u64 64),Z228⟩,⟨Z1088,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1088,Z1088⟩,⟨Z2013,Z6018,Z2013,Z2013⟩,⟨(R u57 Z2950 57),Z6905,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R (R Z4342 u91 91) u112 112),(R Z7686 u64 64),(R u106 (R u78 Z473 78) 106)⟩,⟨(R Z1229 u96 96),(R Z5394 u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2230,Z6298,Z2230,Z2230⟩,⟨Z3231,Z7040,Z3231,Z3231⟩⟩,⟨⟨(R u78 Z692 78),(R Z4590 u109 109),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1435,(R (R Z5570 u112 112) u126 126),Z1435,Z1435⟩,⟨Z2580,Z6542,Z2580,Z2580⟩,⟨Z3445,(R Z7146 u40 40),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3756,Z7403,(R u68 (R u65 Z115 65) 68)⟩,⟨Z950,Z5083,Z950,Z950⟩,⟨Z1814,(R (R Z5741 u114 114) u126 126),Z1814,Z1814⟩,⟨(R u53 Z2808 53),(R Z6800 u40 40),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z321,(R (R Z4090 u15 15) u109 109),(R Z7552 u40 40),Z321⟩,⟨Z1123,(R Z5278 u112 112),Z1123,Z1123⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),Z6082,(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨(R u57 Z3014 57),Z6938,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z546,(R (R (R Z4424 u32 32) u96 96) u102 102),(R Z7731 u64 64),Z546⟩,⟨(R Z1282 u91 91),(R (R Z5429 u91 91) u126 126),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2266 u42 42),Z6366,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3261,Z7068,Z3261,Z3261⟩⟩,⟨⟨Z740,(R Z4663 u112 112),Z740,Z740⟩,⟨Z1476,(R (R Z5603 u32 32) u96 96),Z1476,Z1476⟩,⟨Z2663,Z6622,Z2663,Z2663⟩,⟨Z3506,(R Z7182 u40 40),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3799,Z7432,(R u68 Z162 68)⟩,⟨(R u4 Z989 4),(R (R Z5126 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1859 68),(R (R (R Z5821 u109 109) u112 112) u126 126),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2872,Z6837,Z2872,Z2872⟩⟩,⟨⟨(R u68 Z361 68),(R Z4196 u91 91),(R Z7591 u40 40),(R u68 Z361 68)⟩,⟨Z1155,(R (R Z5323 u91 91) u120 120),Z1155,Z1155⟩,⟨(R u110 (R u106 Z2167 106) 110),Z6158,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨Z3085,Z6971,Z3085,Z3085⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4446 u32 32) u96 96) u114 114),(R Z7776 u40 40),(R u68 Z586 68)⟩,⟨Z1319,(R (R Z5473 u91 91) u109 109),Z1319,Z1319⟩,⟨Z2403,(R Z6425 u40 40),Z2403,Z2403⟩,⟨Z3341,(R Z7089 u40 40),Z3341,Z3341⟩⟩,⟨⟨Z756,(R Z4938 u15 15),Z756,Z756⟩,⟨(R u78 Z1532 78),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2690,Z6702,Z2690,Z2690⟩,⟨Z3582,(R Z7226 u64 64),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R Z7272 u40 40),(R u65 Z20 65)⟩,⟨Z859,(R (R Z5008 u15 15) u120 120),Z859,Z859⟩,⟨Z1659,(R (R (R Z5650 u32 32) u96 96) u126 126),Z1659,Z1659⟩,⟨(R u117 Z2737 117),Z6740,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z192 1),Z3860,Z7472,(R u1 Z192 1)⟩,⟨(R u117 Z1056 117),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1998 u40 40),Z5966,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u121 Z2937 121),Z6888,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4292 u114 114),(R Z7651 u64 64),(R u65 Z427 65)⟩,⟨Z1181,Z5368,Z1181,Z1181⟩,⟨Z2204,Z6242,Z2204,Z2204⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7016 u40 40),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4500 u102 102) u120 120),(R (R Z7841 u40 40) u64 64),(R Z651 u109 109)⟩,⟨Z1365,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1365,Z1365⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6498,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3415,Z7120,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3722,(R Z7337 u40 40),(R u4 (R u1 Z37 1) 4)⟩,⟨Z917,(R Z5048 u15 15),Z917,Z917⟩,⟨Z1782,(R Z5718 u112 112),Z1782,Z1782⟩,⟨(R u53 Z2755 53),Z6780,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3885,Z7510,(R u78 Z262 78)⟩,⟨Z1103,(R (R Z5244 u32 32) u96 96),Z1103,Z1103⟩,⟨Z2021,Z6030,Z2021,Z2021⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6910,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z493,(R (R Z4362 u91 91) u126 126),(R Z7696 u64 64),Z493⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5399 u112 112) u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2236,Z6314,Z2236,Z2236⟩,⟨(R Z3235 u64 64),Z7045,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z4608 u120 120),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R (R Z5589 u32 32) u96 96) u102 102),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2613,Z6561,Z2613,Z2613⟩,⟨Z3471,Z7153,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3762,Z7412,(R u4 Z144 4)⟩,⟨(R Z967 u91 91),(R (R Z5102 u32 32) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1818,(R (R Z5792 u109 109) u120 120),Z1818,Z1818⟩,⟨(R u53 Z2818 53),Z6810,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z328,(R (R Z4108 u15 15) u120 120),(R Z7560 u64 64),Z328⟩,⟨Z1127,(R Z5289 u109 109),Z1127,Z1127⟩,⟨(R u57 Z2095 57),Z6110,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3028 121),Z6944,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4433 u32 32) u96 96),(R Z7742 u40 40),(R u4 Z555 4)⟩,⟨Z1296,(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),Z1296,Z1296⟩,⟨(R u106 Z2271 106),(R Z6378 u40 40),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u126 126),Z7072,(R (R (R Z3313 u96 96) u112 112) u126 126),(R (R (R Z3313 u96 96) u112 112) u126 126)⟩⟩,⟨⟨Z744,(R (R Z4678 u114 114) u120 120),Z744,Z744⟩,⟨Z1496,(R (R Z5607 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2668,Z6642,Z2668,Z2668⟩,⟨Z3543,Z7191,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3808,(R Z7438 u40 40),(R u68 Z166 68)⟩,⟨(R u68 Z1004 68),(R Z5146 u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1864 68),(R (R Z5835 u109 109) u126 126),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R Z2884 u40 40) u64 64),(R Z6847 u64 64),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4204 u32 32) u96 96),(R Z7604 u64 64),(R u68 Z371 68)⟩,⟨Z1160,(R (R Z5341 u32 32) u96 96),Z1160,Z1160⟩,⟨(R u110 (R u106 Z2174 106) 110),(R Z6168 u64 64),(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨Z3090,(R Z6976 u40 40),Z3090,Z3090⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4452 u32 32) u96 96),(R Z7790 u64 64),(R u68 Z592 68)⟩,⟨Z1329,(R (R Z5483 u91 91) u109 109),Z1329,Z1329⟩,⟨Z2409,(R Z6446 u64 64),Z2409,Z2409⟩,⟨Z3355,Z7097,Z3355,Z3355⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R (R Z4966 u15 15) u32 32) u96 96),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1553,(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),Z1553,Z1553⟩,⟨(R (R Z2713 u114 114) u120 120),Z6713,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3589,(R Z7232 u40 40),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3601,(R Z7242 u40 40),(R u1 Z8 1)⟩,⟨(R u78 Z785 78),(R (R (R (R Z4984 u15 15) u32 32) u96 96) u112 112),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R (R (R Z5639 u32 32) u96 96) u114 114) u120 120),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R (R Z2718 u114 114) u120 120),Z6723,(R (R Z2718 u114 114) u120 120),(R (R Z2718 u114 114) u120 120)⟩⟩,⟨⟨(R u68 Z171 68),Z3829,Z7451,(R u68 Z171 68)⟩,⟨(R u68 Z1013 68),(R (R Z5176 u112 112) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1909 117),(R (R Z5849 u112 112) u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2918 57),(R Z6863 u40 40),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4230 u114 114),(R (R Z7622 u40 40) u64 64),(R u68 Z379 68)⟩,⟨Z1165,(R (R Z5347 u32 32) u96 96),Z1165,Z1165⟩,⟨(R u110 (R u106 Z2180 106) 110),Z6190,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨Z3095,(R Z6986 u40 40),Z3095,Z3095⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4458 u32 32) u96 96),(R Z7806 u40 40),(R (R Z620 u14 14) u15 15)⟩,⟨Z1338,(R (R Z5494 u91 91) u114 114),Z1338,Z1338⟩,⟨Z2444,(R Z6469 u40 40),Z2444,Z2444⟩,⟨Z3376,Z7108,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3651,Z7285,(R u65 Z25 65)⟩,⟨Z885,(R (R Z5027 u15 15) u126 126),Z885,Z885⟩,⟨(R u65 Z1698 65),(R (R Z5674 u102 102) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2742 117),(R Z6747 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3874,(R (R Z7478 u40 40) u64 64),(R u65 Z208 65)⟩,⟨(R u117 Z1065 117),(R Z5217 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2004,Z5986,Z2004,Z2004⟩,⟨(R u121 Z2942 121),(R Z6895 u40 40),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z440,Z4312,(R Z7672 u64 64),Z440⟩,⟨Z1195,(R Z5384 u114 114),Z1195,Z1195⟩,⟨Z2219,Z6266,Z2219,Z2219⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7026 u40 40) u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4522 u109 109),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1398,(R Z5540 u126 126),Z1398,Z1398⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6526,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3424,Z7128,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3732,(R Z7361 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z935,(R Z5058 u91 91),Z935,Z935⟩,⟨Z1794,(R (R Z5730 u109 109) u126 126),Z1794,Z1794⟩,⟨(R u53 Z2760 53),Z6786,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z303 u15 15),(R (R (R Z4069 u15 15) u32 32) u96 96),(R Z7530 u64 64),(R Z303 u15 15)⟩,⟨Z1114,(R Z5260 u109 109),Z1114,Z1114⟩,⟨Z2026,Z6054,Z2026,Z2026⟩,⟨(R u57 Z3001 57),Z6920,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z526,(R Z4406 u120 120),(R Z7712 u40 40),Z526⟩,⟨(R u57 Z1245 57),(R (R Z5406 u114 114) u126 126),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2241,Z6342,Z2241,Z2241⟩,⟨Z3246,(R Z7052 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z733,(R (R Z4622 u109 109) u112 112),Z733,Z733⟩,⟨Z1449,(R (R (R Z5595 u32 32) u96 96) u102 102),Z1449,Z1449⟩,⟨Z2646,(R Z6578 u40 40),Z2646,Z2646⟩,⟨Z3493,(R (R Z7162 u40 40) u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3784,Z7421,(R u4 Z154 4)⟩,⟨(R u4 Z976 4),(R (R (R Z5119 u32 32) u96 96) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1834 4),(R (R Z5800 u112 112) u126 126),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2843 117),Z6822,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z334,(R Z4166 u114 114),(R Z7572 u40 40),Z334⟩,⟨Z1132,(R (R Z5296 u112 112) u126 126),Z1132,Z1132⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6126,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3052,(R Z6958 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4438 u32 32) u96 96) u109 109),(R Z7756 u40 40),(R u4 Z564 4)⟩,⟨Z1308,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1308,Z1308⟩,⟨(R Z2293 u112 112),(R Z6400 u64 64),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3319,Z7077,Z3319,Z3319⟩⟩,⟨⟨Z749,Z4699,Z749,Z749⟩,⟨Z1505,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1505,Z1505⟩,⟨Z2677,(R Z6662 u40 40),Z2677,Z2677⟩,⟨Z3550,Z7200,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3611,Z7255,(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R (R (R Z4988 u15 15) u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1595,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1595,Z1595⟩,⟨(R u53 Z2725 53),Z6731,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z175,Z3835,(R Z7460 u64 64),Z175⟩,⟨Z1023,(R (R Z5195 u32 32) u96 96),Z1023,Z1023⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5866 u126 126),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u121 Z2930 121),(R Z6871 u40 40),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4244,(R Z7632 u64 64),(R u1 Z392 1)⟩,⟨Z1172,(R (R Z5351 u32 32) u96 96),Z1172,Z1172⟩,⟨Z2189,(R Z6210 u40 40),Z2189,Z2189⟩,⟨Z3099,Z6999,Z3099,Z3099⟩⟩,⟨⟨(R u78 Z626 78),(R (R (R Z4463 u32 32) u96 96) u126 126),(R Z7821 u40 40),(R u78 Z626 78)⟩,⟨Z1344,(R (R (R Z5509 u32 32) u96 96) u102 102),Z1344,Z1344⟩,⟨(R (R Z2448 u109 109) u112 112),Z6482,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3384,(R Z7112 u40 40),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3677,Z7294,(R u65 Z29 65)⟩,⟨Z895,(R (R (R Z5032 u15 15) u109 109) u120 120),Z895,Z895⟩,⟨(R Z1734 u42 42),(R (R (R Z5683 u102 102) u109 109) u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2747 117),Z6756,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3878,(R Z7487 u64 64),(R u65 Z218 65)⟩,⟨Z1076,(R (R Z5236 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2010,Z6002,Z2010,Z2010⟩,⟨Z2946,(R Z6900 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R Z4322 u91 91) u102 102),(R (R Z7677 u40 40) u64 64),(R (R Z465 u14 14) u42 42)⟩,⟨(R Z1208 u32 32),(R (R Z5390 u109 109) u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2224,(R Z6290 u64 64),Z2224,Z2224⟩,⟨(R Z3183 u46 46),Z7037,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R Z4540 u120 120),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1418,(R (R Z5564 u109 109) u126 126),Z1418,Z1418⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6532 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3430,(R Z7139 u40 40),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3738,(R (R Z7387 u40 40) u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z942,Z5072,Z942,Z942⟩,⟨Z1805,(R Z5737 u112 112),Z1805,Z1805⟩,⟨(R (R (R (R Z2805 u102 102) u114 114) u120 120) u126 126),Z6791,(R (R (R (R Z2805 u102 102) u114 114) u120 120) u126 126),(R (R (R (R Z2805 u102 102) u114 114) u120 120) u126 126)⟩⟩,⟨⟨Z315,(R (R Z4074 u15 15) u102 102),(R Z7545 u64 64),Z315⟩,⟨Z1118,(R Z5264 u120 120),Z1118,Z1118⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),Z6074,(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,⟨(R u57 Z3011 57),Z6933,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4421 u32 32) u96 96) u102 102),(R Z7721 u40 40),(R Z543 u91 91)⟩,⟨(R u121 Z1271 121),Z5411,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2259,Z6354,Z2259,Z2259⟩,⟨Z3258,(R Z7062 u40 40),Z3258,Z3258⟩⟩,⟨⟨Z737,(R (R Z4642 u109 109) u126 126),Z737,Z737⟩,⟨Z1469,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1469,Z1469⟩,⟨Z2660,(R Z6606 u40 40),Z2660,Z2660⟩,⟨Z3501,(R Z7171 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3791,Z7427,(R u4 Z158 4)⟩,⟨(R u4 Z984 4),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1853 68),(R Z5813 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2847 117),(R Z6828 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4186,(R Z7582 u40 40),(R u4 Z345 4)⟩,⟨Z1143,(R Z5318 u91 91),Z1143,Z1143⟩,⟨(R u110 (R u106 Z2163 106) 110),Z6142,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R Z3075 u64 64),(R Z6965 u40 40),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4442 u32 32) u96 96) u112 112),(R Z7767 u64 64),(R u68 Z580 68)⟩,⟨Z1315,(R (R Z5451 u91 91) u102 102),Z1315,Z1315⟩,⟨(R Z2319 u46 46),Z6414,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3331,Z7084,Z3331,Z3331⟩⟩,⟨⟨Z753,(R (R (R Z4908 u15 15) u32 32) u96 96),Z753,Z753⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R (R (R Z5625 u32 32) u96 96) u109 109) u112 112),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2681,(R (R Z6671 u40 40) u64 64),Z2681,Z2681⟩,⟨Z3577,Z7220,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3633,Z7265,(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R (R Z5004 u15 15) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R (R Z5647 u32 32) u96 96) u120 120),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u53 Z2731 53),Z6735,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3854,(R Z7467 u64 64),(R u1 Z182 1)⟩,⟨(R u53 Z1036 53),(R Z5202 u114 114),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R (R Z1950 u40 40) u46 46),Z5954,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u121 Z2934 121),(R Z6883 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4263 u32 32) u96 96),Z7641,(R u65 Z415 65)⟩,⟨Z1178,(R (R Z5357 u102 102) u114 114),Z1178,Z1178⟩,⟨Z2196,(R Z6230 u64 64),Z2196,Z2196⟩,⟨Z3103,(R Z7008 u64 64),Z3103,Z3103⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4467 u32 32) u96 96),(R Z7834 u40 40),(R u78 Z633 78)⟩,⟨Z1358,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1358,Z1358⟩,⟨Z2461,(R Z6491 u64 64),Z2461,Z2461⟩,⟨Z3390,(R Z7117 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3684,(R Z7306 u64 64),(R u65 Z33 65)⟩,⟨(R Z914 u114 114),(R (R Z5041 u15 15) u112 112),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1765,(R (R Z5704 u102 102) u120 120),Z1765,Z1765⟩,⟨(R u117 Z2752 117),(R Z6773 u40 40),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3882,Z7501,(R Z249 u14 14)⟩,⟨Z1090,(R (R (R Z5241 u32 32) u96 96) u114 114),Z1090,Z1090⟩,⟨Z2014,Z6022,Z2014,Z2014⟩,⟨(R u57 Z2951 57),Z6906,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4354 u91 91) u120 120),(R Z7687 u64 64),(R u106 Z476 106)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5395 u109 109) u126 126),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2233,Z6302,Z2233,Z2233⟩,⟨(R Z3232 u64 64),Z7041,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z4592 u109 109),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1436,(R Z5572 u114 114),Z1436,Z1436⟩,⟨Z2581,(R Z6546 u40 40),Z2581,Z2581⟩,⟨Z3446,Z7147,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3758,(R Z7405 u40 40),(R u68 (R u65 Z116 65) 68)⟩,⟨Z956,(R Z5088 u91 91),Z956,Z956⟩,⟨Z1815,Z5744,Z1815,Z1815⟩,⟨(R u53 Z2809 53),Z6804,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z322,(R (R Z4094 u15 15) u112 112),(R Z7554 u40 40),Z322⟩,⟨Z1124,(R Z5283 u126 126),Z1124,Z1124⟩,⟨(R (R Z2081 u112 112) u120 120),Z6094,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 Z3015 57),Z6939,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4425 u32 32) u96 96),(R Z7732 u64 64),(R u4 Z548 4)⟩,⟨Z1288,(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),Z1288,Z1288⟩,⟨Z2267,Z6370,Z2267,Z2267⟩,⟨Z3263,Z7069,Z3263,Z3263⟩⟩,⟨⟨Z741,(R Z4672 u112 112),Z741,Z741⟩,⟨Z1479,(R (R (R Z5604 u32 32) u96 96) u120 120),Z1479,Z1479⟩,⟨Z2665,(R Z6626 u64 64),Z2665,Z2665⟩,⟨Z3538,(R Z7187 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3801,(R Z7433 u64 64),(R u68 Z163 68)⟩,⟨(R u4 Z990 4),(R Z5135 u102 102),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1860 68),(R (R Z5822 u109 109) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z6838 u64 64),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4201 u32 32) u96 96),(R Z7596 u64 64),(R u68 Z365 68)⟩,⟨Z1156,(R (R Z5327 u32 32) u96 96),Z1156,Z1156⟩,⟨(R u110 (R u106 Z2169 106) 110),Z6162,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨Z3086,Z6972,Z3086,Z3086⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4448 u32 32) u96 96) u114 114),(R Z7781 u64 64),(R u68 Z587 68)⟩,⟨Z1325,(R (R Z5474 u91 91) u112 112),Z1325,Z1325⟩,⟨Z2404,(R Z6426 u40 40),Z2404,Z2404⟩,⟨Z3351,Z7093,Z3351,Z3351⟩⟩,⟨⟨Z757,(R (R (R Z4939 u15 15) u32 32) u96 96),Z757,Z757⟩,⟨(R u78 Z1534 78),(R (R (R (R Z5630 u32 32) u96 96) u109 109) u126 126),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2692,(R Z6708 u64 64),Z2692,Z2692⟩,⟨Z3583,Z7227,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R Z7278 u40 40),(R u65 Z21 65)⟩,⟨Z864,(R Z5011 u15 15),Z864,Z864⟩,⟨(R u1 Z1663 1),(R (R Z5651 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2738 117),Z6741,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z193 1),Z3861,(R Z7473 u64 64),(R u1 Z193 1)⟩,⟨(R u117 Z1058 117),(R Z5211 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1999 u40 40),Z5970,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u121 Z2938 121),Z6889,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4296,(R Z7659 u64 64),(R u65 Z428 65)⟩,⟨Z1182,(R Z5369 u120 120),Z1182,Z1182⟩,⟨Z2207,Z6246,Z2207,Z2207⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7020,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4506 u102 102) u126 126),(R (R Z7842 u40 40) u64 64),(R u78 Z679 78)⟩,⟨Z1367,(R (R Z5518 u32 32) u96 96),Z1367,Z1367⟩,⟨(R (R Z2479 u40 40) u64 64),Z6502,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3417,(R Z7122 u40 40),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3725,(R Z7342 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z922,(R (R Z5049 u15 15) u126 126),Z922,Z922⟩,⟨Z1787,(R Z5719 u114 114),Z1787,Z1787⟩,⟨(R u53 Z2756 53),Z6781,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3886,(R Z7511 u64 64),(R u78 Z268 78)⟩,⟨Z1104,(R (R (R Z5245 u32 32) u96 96) u126 126),Z1104,Z1104⟩,⟨Z2022,Z6034,Z2022,Z2022⟩,⟨(R u121 Z2976 121),(R Z6911 u40 40),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4369 u32 32) u96 96),(R Z7699 u40 40),(R Z514 u15 15)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5402 u112 112),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2237,Z6318,Z2237,Z2237⟩,⟨Z3237,Z7046,Z3237,Z3237⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z4610,(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R Z1444 u91 91),(R (R (R (R Z5590 u32 32) u96 96) u102 102) u109 109),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2623,Z6562,Z2623,Z2623⟩,⟨Z3472,(R Z7157 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3763,Z7415,(R u4 Z145 4)⟩,⟨(R Z968 u91 91),Z5114,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1822 4),(R Z5793 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2819 53),(R Z6812 u40 40),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z329,(R Z4110 u15 15),(R Z7565 u64 64),Z329⟩,⟨Z1128,(R (R Z5290 u109 109) u126 126),Z1128,Z1128⟩,⟨(R u57 Z2099 57),Z6112,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3036 121),(R Z6945 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4434 u32 32) u96 96),(R Z7747 u64 64),(R u4 Z557 4)⟩,⟨Z1299,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1299,Z1299⟩,⟨(R u106 Z2272 106),Z6382,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126),Z7073,(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126),(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126)⟩⟩,⟨⟨Z745,(R Z4682 u114 114),Z745,Z745⟩,⟨Z1497,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1497,Z1497⟩,⟨Z2669,Z6646,Z2669,Z2669⟩,⟨Z3545,Z7194,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3823,Z7442,(R u68 Z167 68)⟩,⟨(R u68 Z1006 68),(R Z5163 u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1871,(R (R Z5837 u109 109) u126 126),Z1871,Z1871⟩,⟨(R (R Z2885 u40 40) u64 64),(R Z6850 u40 40),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4206 u102 102),(R Z7606 u40 40),(R u68 Z372 68)⟩,⟨Z1161,(R (R Z5343 u32 32) u96 96),Z1161,Z1161⟩,⟨(R u110 (R u106 Z2175 106) 110),Z6170,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨Z3091,Z6977,Z3091,Z3091⟩⟩,⟨⟨Z595,(R (R (R Z4453 u32 32) u96 96) u120 120),(R Z7796 u64 64),Z595⟩,⟨Z1331,(R (R (R Z5484 u91 91) u109 109) u120 120),Z1331,Z1331⟩,⟨Z2412,Z6450,Z2412,Z2412⟩,⟨Z3357,(R Z7101 u40 40),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R (R Z4979 u15 15) u32 32) u96 96) u102 102),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1564,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1564,Z1564⟩,⟨(R (R Z2714 u114 114) u120 120),Z6714,(R (R Z2714 u114 114) u120 120),(R (R Z2714 u114 114) u120 120)⟩,⟨Z3591,Z7233,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3602,Z7246,(R u1 Z9 1)⟩,⟨(R u78 Z786 78),(R (R (R (R Z4985 u15 15) u32 32) u96 96) u114 114),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R (R Z1577 u15 15) u32 32),(R (R (R Z5640 u32 32) u96 96) u114 114),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R u53 Z2721 53),(R Z6725 u40 40),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3830,(R Z7452 u64 64),(R u68 Z172 68)⟩,⟨(R u68 Z1015 68),(R Z5185 u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1913 117),(R Z5854 u114 114),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2921 57),Z6867,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z384,Z4236,Z7625,Z384⟩,⟨Z1166,(R (R (R Z5348 u32 32) u96 96) u120 120),Z1166,Z1166⟩,⟨(R u110 (R u106 Z2181 106) 110),Z6194,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨Z3096,Z6990,Z3096,Z3096⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4459 u32 32) u96 96),(R (R Z7807 u40 40) u64 64),(R (R Z621 u14 14) u15 15)⟩,⟨Z1339,(R (R Z5496 u91 91) u114 114),Z1339,Z1339⟩,⟨Z2445,(R Z6470 u40 40),Z2445,Z2445⟩,⟨Z3378,Z7109,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3671,(R Z7286 u64 64),(R u65 Z26 65)⟩,⟨Z887,(R Z5028 u15 15),Z887,Z887⟩,⟨(R u65 Z1700 65),(R Z5677 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2743 117),Z6749,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3875,Z7481,(R u65 Z212 65)⟩,⟨(R u117 Z1067 117),(R (R Z5220 u91 91) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2005,Z5990,Z2005,Z2005⟩,⟨(R u121 Z2943 121),Z6896,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4314 u91 91),(R Z7673 u40 40),(R Z461 u14 14)⟩,⟨Z1198,(R Z5386 u120 120),Z1198,Z1198⟩,⟨Z2220,(R Z6270 u40 40),Z2220,Z2220⟩,⟨(R Z3180 u64 64),(R Z7030 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z4526 u112 112),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1404,(R Z5557 u126 126),Z1404,Z1404⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6528,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3425,(R Z7131 u40 40),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3733,Z7368,(R u68 (R u65 Z65 65) 68)⟩,⟨Z938,Z5059,Z938,Z938⟩,⟨Z1799,(R Z5731 u109 109),Z1799,Z1799⟩,⟨(R u53 Z2761 53),(R Z6787 u40 40),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z304,(R (R (R Z4070 u15 15) u32 32) u96 96),(R Z7533 u40 40),Z304⟩,⟨Z1115,(R Z5261 u112 112),Z1115,Z1115⟩,⟨Z2027,Z6058,Z2027,Z2027⟩,⟨(R u57 Z3002 57),(R Z6926 u40 40),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z532,Z4410,(R Z7717 u64 64),Z532⟩,⟨(R u57 Z1248 57),(R Z5407 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,(R Z6346 u64 64),Z2242,Z2242⟩,⟨Z3247,Z7053,Z3247,Z3247⟩⟩,⟨⟨Z734,(R (R Z4624 u109 109) u112 112),Z734,Z734⟩,⟨Z1450,(R (R (R (R Z5596 u32 32) u96 96) u102 102) u126 126),Z1450,Z1450⟩,⟨Z2649,Z6594,Z2649,Z2649⟩,⟨Z3495,Z7165,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3786,(R Z7422 u64 64),(R u4 Z155 4)⟩,⟨(R u4 Z978 4),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1838 4),(R Z5801 u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2844 117),(R Z6823 u40 40),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4174 u120 120),Z7573,(R u4 Z335 4)⟩,⟨Z1134,(R Z5305 u126 126),Z1134,Z1134⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6130,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3072,Z6959,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4439 u32 32) u96 96) u109 109),(R Z7757 u40 40),(R u4 Z566 4)⟩,⟨Z1310,(R (R (R (R Z5441 u32 32) u91 91) u96 96) u126 126),Z1310,Z1310⟩,⟨Z2308,Z6402,Z2308,Z2308⟩,⟨Z3321,Z7080,Z3321,Z3321⟩⟩,⟨⟨Z750,(R (R Z4714 u120 120) u126 126),Z750,Z750⟩,⟨Z1507,(R (R Z5622 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2678,(R Z6666 u40 40),Z2678,Z2678⟩,⟨Z3566,(R Z7201 u64 64),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3613,(R Z7256 u64 64),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R (R (R (R Z4989 u15 15) u32 32) u96 96) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1599,(R (R Z5644 u32 32) u96 96),Z1599,Z1599⟩,⟨(R u53 Z2726 53),Z6732,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3837,Z7461,(R u1 Z176 1)⟩,⟨(R u53 Z1027 53),Z5197,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5870 u120 120),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u121 Z2931 121),(R Z6872 u40 40),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4256 u91 91),Z7633,(R u1 Z398 1)⟩,⟨Z1174,(R Z5354 u102 102),Z1174,Z1174⟩,⟨Z2191,Z6214,Z2191,Z2191⟩,⟨Z3100,(R Z7000 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u78 Z627 78),(R (R (R Z4464 u32 32) u96 96) u126 126),(R (R Z7822 u40 40) u64 64),(R u78 Z627 78)⟩,⟨Z1346,(R (R Z5510 u32 32) u96 96),Z1346,Z1346⟩,⟨(R (R Z2449 u109 109) u112 112),Z6486,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3385,Z7113,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3680,Z7296,(R u65 Z30 65)⟩,⟨Z901,(R (R (R Z5034 u15 15) u109 109) u126 126),Z901,Z901⟩,⟨(R Z1736 u42 42),(R (R Z5684 u102 102) u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2748 117),(R Z6758 u40 40),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3879,(R Z7488 u64 64),(R u65 Z219 65)⟩,⟨Z1079,(R (R Z5238 u32 32) u96 96),Z1079,Z1079⟩,⟨Z2011,(R Z6006 u40 40),Z2011,Z2011⟩,⟨(R u57 Z2947 57),Z6901,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4333 u91 91),Z7680,(R (R Z466 u14 14) u42 42)⟩,⟨Z1209,(R (R Z5391 u109 109) u114 114),Z1209,Z1209⟩,⟨Z2225,(R Z6292 u64 64),Z2225,Z2225⟩,⟨Z3211,Z7038,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z690 78),Z4542,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1419 u32 32),(R Z5565 u109 109),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2572,Z6534,Z2572,Z2572⟩,⟨Z3441,Z7143,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3739,(R Z7397 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z944,(R (R Z5075 u32 32) u96 96),Z944,Z944⟩,⟨Z1808,(R Z5738 u114 114),Z1808,Z1808⟩,⟨Z2806,(R Z6792 u64 64),Z2806,Z2806⟩⟩,⟨⟨Z316,(R Z4078 u15 15),(R Z7546 u40 40),Z316⟩,⟨Z1119,(R Z5266 u126 126),Z1119,Z1119⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z6077 u40 40),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u57 Z3012 57),Z6934,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z544 u91 91),(R (R (R Z4422 u32 32) u96 96) u102 102),(R (R Z7722 u40 40) u64 64),(R Z544 u91 91)⟩,⟨(R u121 Z1279 121),(R (R Z5413 u120 120) u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2261,Z6358,Z2261,Z2261⟩,⟨Z3259,Z7066,Z3259,Z3259⟩⟩,⟨⟨Z738,(R Z4648 u109 109),Z738,Z738⟩,⟨Z1473,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1473,Z1473⟩,⟨Z2661,Z6610,Z2661,Z2661⟩,⟨Z3503,(R Z7172 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3792,(R Z7428 u40 40),(R u68 Z160 68)⟩,⟨(R u4 Z986 4),(R (R Z5124 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1854 68),(R (R (R Z5817 u109 109) u112 112) u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2848 117),Z6831,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4188,Z7586,(R u4 Z346 4)⟩,⟨Z1146,(R (R Z5319 u91 91) u109 109),Z1146,Z1146⟩,⟨(R u106 Z2164 106),(R Z6146 u40 40),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3083,Z6969,Z3083,Z3083⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4443 u32 32) u96 96) u112 112),(R Z7768 u64 64),(R u68 Z581 68)⟩,⟨Z1316,(R (R Z5456 u91 91) u109 109),Z1316,Z1316⟩,⟨Z2401,Z6418,Z2401,Z2401⟩,⟨Z3337,Z7087,Z3337,Z3337⟩⟩,⟨⟨Z754,(R (R (R Z4924 u15 15) u32 32) u96 96),Z754,Z754⟩,⟨(R (R Z1524 u14 14) u32 32),(R (R (R (R Z5626 u32 32) u96 96) u109 109) u114 114),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2683,(R (R Z6672 u40 40) u64 64),Z2683,Z2683⟩,⟨Z3579,(R Z7221 u40 40),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3637,(R Z7266 u40 40),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R (R Z5005 u15 15) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1603 u96 96),(R (R (R (R Z5648 u32 32) u96 96) u120 120) u126 126),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2735 53),Z6736,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3858,(R Z7468 u40 40),(R u1 Z186 1)⟩,⟨(R u53 Z1038 53),Z5203,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1977,Z5958,Z1977,Z1977⟩,⟨(R u121 Z2935 121),Z6884,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4268 u102 102),(R Z7642 u64 64),(R u65 Z418 65)⟩,⟨Z1179,(R (R Z5359 u102 102) u120 120),Z1179,Z1179⟩,⟨Z2198,Z6234,Z2198,Z2198⟩,⟨Z3104,(R Z7010 u40 40),Z3104,Z3104⟩⟩,⟨⟨Z637,(R (R Z4468 u32 32) u96 96),(R Z7835 u40 40),Z637⟩,⟨Z1363,(R (R (R Z5515 u32 32) u96 96) u114 114),Z1363,Z1363⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6492 u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3412,Z7118,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3686,(R Z7319 u64 64),(R u65 Z34 65)⟩,⟨(R Z915 u114 114),(R (R Z5042 u15 15) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1770,(R (R Z5705 u102 102) u126 126),Z1770,Z1770⟩,⟨Z2753,Z6777,Z2753,Z2753⟩⟩,⟨⟨(R Z250 u14 14),Z3883,Z7502,(R Z250 u14 14)⟩,⟨Z1093,(R (R Z5242 u32 32) u96 96),Z1093,Z1093⟩,⟨Z2016,(R Z6026 u64 64),Z2016,Z2016⟩,⟨(R u57 Z2953 57),Z6907,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4358 u91 91),(R Z7691 u40 40),(R u106 (R u78 Z479 78) 106)⟩,⟨(R Z1231 u120 120),(R Z5396 u109 109),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2234,Z6306,Z2234,Z2234⟩,⟨(R Z3233 u64 64),Z7042,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R Z4594 u112 112),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5583 u120 120),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2582,Z6550,Z2582,Z2582⟩,⟨Z3469,(R Z7151 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3759,Z7409,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z964 u91 91),(R (R (R Z5089 u32 32) u91 91) u96 96),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1816,(R (R Z5789 u109 109) u112 112),Z1816,Z1816⟩,⟨(R u53 Z2810 53),(R Z6805 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z323,(R Z4104 u15 15),(R Z7555 u40 40),Z323⟩,⟨Z1125,(R (R Z5285 u109 109) u112 112),Z1125,Z1125⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),(R Z6098 u64 64),(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,⟨(R u121 Z3026 121),(R Z6940 u40 40),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4426 u32 32) u96 96),(R Z7735 u40 40),(R u4 Z551 4)⟩,⟨Z1290,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1290,Z1290⟩,⟨(R Z2268 u42 42),Z6374,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R (R (R Z3311 u112 112) u120 120) u126 126),Z7070,(R (R (R Z3311 u112 112) u120 120) u126 126),(R (R (R Z3311 u112 112) u120 120) u126 126)⟩⟩,⟨⟨Z742,(R Z4674 u114 114),Z742,Z742⟩,⟨Z1485,(R (R Z5605 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2666,(R Z6630 u40 40),Z2666,Z2666⟩,⟨Z3539,Z7189,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3803,Z7435,(R u68 Z164 68)⟩,⟨(R u68 Z999 68),(R (R Z5136 u102 102) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1862 68),(R (R Z5823 u109 109) u114 114),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2881 u64 64),(R Z6842 u40 40),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4202 u32 32) u96 96),(R Z7599 u40 40),(R u68 Z366 68)⟩,⟨Z1157,(R Z5336 u120 120),Z1157,Z1157⟩,⟨(R u106 Z2171 106),Z6164,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3087,Z6974,Z3087,Z3087⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4449 u32 32) u96 96),(R Z7785 u40 40),(R u68 Z589 68)⟩,⟨Z1326,(R Z5476 u91 91),Z1326,Z1326⟩,⟨Z2406,Z6438,Z2406,Z2406⟩,⟨Z3352,(R Z7094 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z758,(R (R (R (R Z4953 u15 15) u32 32) u91 91) u96 96),Z758,Z758⟩,⟨(R u78 Z1543 78),(R (R (R Z5631 u32 32) u96 96) u109 109),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2700,(R Z6710 u64 64),Z2700,Z2700⟩,⟨Z3585,Z7228,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R Z7280 u40 40),(R u65 Z22 65)⟩,⟨Z869,(R (R Z5021 u15 15) u109 109),Z869,Z869⟩,⟨(R u1 Z1672 1),(R (R (R Z5652 u32 32) u96 96) u126 126),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2739 117),(R Z6742 u40 40),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3866,(R Z7474 u40 40),(R u65 Z202 65)⟩,⟨(R u117 Z1059 117),(R Z5213 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2000 u40 40),Z5974,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u121 Z2939 121),Z6890,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4303,(R Z7661 u40 40),(R u65 Z430 65)⟩,⟨Z1186,(R Z5371 u126 126),Z1186,Z1186⟩,⟨Z2210,Z6254,Z2210,Z2210⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7021 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4512 u102 102),(R Z7848 u64 64),(R u78 Z680 78)⟩,⟨Z1394,(R (R (R Z5519 u32 32) u96 96) u126 126),Z1394,Z1394⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6506,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3418,Z7123,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3726,(R Z7347 u40 40),(R u4 (R u1 Z39 1) 4)⟩,⟨Z924,(R (R (R Z5052 u15 15) u120 120) u126 126),Z924,Z924⟩,⟨Z1788,(R Z5723 u126 126),Z1788,Z1788⟩,⟨(R u53 Z2757 53),Z6782,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z277 u102 102),(R Z4049 u15 15),(R Z7516 u40 40),(R Z277 u102 102)⟩,⟨Z1105,(R (R Z5246 u32 32) u96 96),Z1105,Z1105⟩,⟨Z2023,Z6042,Z2023,Z2023⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6915,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4370 u32 32) u96 96),Z7703,(R Z515 u15 15)⟩,⟨Z1235,(R Z5403 u114 114),Z1235,Z1235⟩,⟨Z2238,Z6322,Z2238,Z2238⟩,⟨Z3243,(R Z7047 u40 40),Z3243,Z3243⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R Z4614 u126 126),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R (R (R Z5591 u32 32) u96 96) u102 102) u112 112),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2634,(R Z6566 u64 64),Z2634,Z2634⟩,⟨Z3488,(R Z7158 u40 40),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3776,Z7416,(R u4 Z147 4)⟩,⟨(R Z969 u91 91),(R (R (R Z5115 u32 32) u96 96) u102 102),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1827 4),(R (R Z5794 u109 109) u126 126),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2820 53),Z6816,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z330,(R (R Z4138 u32 32) u96 96),(R Z7566 u64 64),Z330⟩,⟨Z1129,(R (R Z5292 u112 112) u114 114),Z1129,Z1129⟩,⟨(R u57 Z2100 57),Z6114,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3037 121),Z6947,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4435 u32 32) u96 96),(R Z7748 u40 40),(R u4 Z560 4)⟩,⟨Z1300,(R (R (R (R Z5437 u32 32) u91 91) u96 96) u114 114),Z1300,Z1300⟩,⟨Z2278,Z6390,Z2278,Z2278⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),Z7074,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z746,(R Z4683 u114 114),Z746,Z746⟩,⟨Z1498,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1498,Z1498⟩,⟨Z2671,(R Z6650 u64 64),Z2671,Z2671⟩,⟨Z3546,Z7195,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3826,(R Z7443 u64 64),(R u68 Z168 68)⟩,⟨(R u68 Z1008 68),(R (R Z5168 u109 109) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1874 53),(R (R Z5838 u112 112) u114 114),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2914 57),(R Z6857 u40 40),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4212,(R Z7617 u64 64),(R u68 Z373 68)⟩,⟨Z1162,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1162,Z1162⟩,⟨(R u106 Z2176 106),Z6174,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3092,Z6980,Z3092,Z3092⟩⟩,⟨⟨Z599,(R (R (R Z4454 u32 32) u96 96) u120 120),(R Z7797 u40 40),Z599⟩,⟨Z1335,(R (R (R Z5486 u91 91) u109 109) u126 126),Z1335,Z1335⟩,⟨Z2413,Z6454,Z2413,Z2413⟩,⟨Z3359,Z7105,Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z4980 u15 15) u32 32) u96 96),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1566,(R (R (R (R Z5636 u32 32) u96 96) u112 112) u126 126),Z1566,Z1566⟩,⟨(R (R Z2715 u114 114) u120 120),Z6716,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,⟨Z3593,Z7236,Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35939 ok35939)
