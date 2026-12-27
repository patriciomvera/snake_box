import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s35986 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3416479) (lf 1130524464560963632) (lf 286725)) (node (lf 2617548835) (lf 1026922978548154426) (lf 882793498230161440) (lf 2617548835)) (node (lf 69823216607263) (lf 1144001175227105310) (lf 69823216607263) (lf 69823216607263)) (node (lf 138553499295948) (lf 1026932871938080844) (lf 138553499295948) (lf 138553499295948))) (node (node (lf 13624254603) (lf 3408183) (lf 675616916227932172) (lf 13624254603)) (node (lf 11745452171) (lf 119855693889626) (lf 8560036937906308562980) (lf 11745452171)) (node (lf 98531217821735768226848774) (lf 8265105209906579554348) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563847118798918) (lf 1135026961187029076) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 12013723795) (lf 3359079) (lf 675618015739559950) (lf 12013723795)) (node (lf 97318524526737) (lf 918834384642424860) (lf 990900775981645894) (lf 97318524526737)) (node (lf 43435743043599) (lf 8265105211006091182126) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906676909) (lf 9372081023002843512934) (lf 15906676909) (lf 15906676909))) (node (node (lf 981886983952621706) (lf 783713205641134110) (lf 7010555462912068419604) (lf 981886983952621706)) (node (lf 9076653868811560468630) (lf 126451891093532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108003719927611542) (lf 9298194941127789690934) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023543) (lf 1022425977131155478) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335435) (lf 3244303) (lf 1022435875286089788) (lf 1335435)) (node (lf 1368103) (lf 112159112495180) (lf 972880883940524092) (lf 1368103)) (node (lf 4228358201) (lf 1026907584512950302) (lf 4228358201) (lf 4228358201)) (node (lf 69825364451359) (lf 8486511192379956658252) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 918813498284261508) (lf 3195205) (lf 6936696424625011425292) (lf 918813498284261508)) (node (lf 103915460059277) (lf 1135033558995271782) (lf 8560262118987189125158) (lf 103915460059277)) (node (lf 7047028805) (lf 8486529189186280128556) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755045) (lf 8486484176279750525014) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 84023517438318590189256710) (lf 3391859) (lf 8117315068041846112270) (lf 84023517438318590189256710)) (node (lf 12550824099) (lf 1008908577555300380) (lf 12550824099) (lf 12550824099)) (node (lf 1695949) (lf 7600896327959819272246) (lf 1695949) (lf 1695949)) (node (lf 16040911055) (lf 1022425976460066828) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302559) (lf 1008893187010068510) (lf 828747003898298390) (lf 1302559)) (node (lf 11585104751532957909034) (lf 9371720695450234617886) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1008925627905540248) (lf 8265069188806141919290) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16577650871) (lf 124807724351556) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 188423) (lf 3522845) (lf 1022438074980466758) (lf 188423)) (node (lf 8486322024707295297670) (lf 1144027563976278094) (lf 738678306127511584) (lf 8486322024707295297670)) (node (lf 3825606689) (lf 9371729710346070769708) (lf 3825606689) (lf 3825606689)) (node (lf 6510321697) (lf 1144027563506171982) (lf 6510321697) (lf 6510321697))) (node (node (lf 113810124955787) (lf 3440975) (lf 7969822179145682452492) (lf 113810124955787)) (node (lf 1433647) (lf 927828389891653660) (lf 990888681353740336) (lf 1433647)) (node (lf 13758980291) (lf 819750797746552878) (lf 13758980291) (lf 13758980291)) (node (lf 909387) (lf 1144031961552978006) (lf 909387) (lf 909387))) (node (node (lf 1253401) (lf 3473789) (lf 8117450176030667472910) (lf 1253401)) (node (lf 1098981675520901284) (lf 963883575726948380) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 6107603027) (lf 927841584434233398) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 1022424877082640398) (lf 974899) (lf 974899))) (node (node (lf 105014166282395) (lf 1135001673023848492) (lf 720658410059857942) (lf 105014166282395)) (node (lf 8389107771) (lf 9371765731446508404766) (lf 8389107771) (lf 8389107771)) (node (lf 9224362949183415074970) (lf 963872582892437562) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2056379) (lf 1022438072430329888) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1646727) (lf 3260711) (lf 693635715870916620) (lf 1646727)) (node (lf 11879653541) (lf 981902375571374166) (lf 8560118000500578123808) (lf 11879653541)) (node (lf 55531042086981) (lf 9297996777246626889772) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930162274341) (lf 9371972923417646891086) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 10805715087) (lf 3359067) (lf 5534689832924518449166) (lf 10805715087)) (node (lf 96218744414351) (lf 94566053412892) (lf 891816086621175868) (lf 96218744414351)) (node (lf 12249124504285601103884) (lf 918829989548884014) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1859755) (lf 9298185957018279116896) (lf 1859755) (lf 1859755))) (node (node (lf 12416393365) (lf 102263641554972) (lf 972862191840198676) (lf 12416393365)) (node (lf 105015777091763) (lf 117655797940252) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232775721031) (lf 9298122883533751631926) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056403) (lf 1022425976996937748) (lf 2056403) (lf 2056403))) (node (node (lf 53328528793629) (lf 963870384741597238) (lf 855766398881218582) (lf 53328528793629)) (node (lf 4228341791) (lf 8265060166213724373022) (lf 4228341791) (lf 4228341791)) (node (lf 68725987057741) (lf 1035930176930496570) (lf 68725987057741) (lf 68725987057741)) (node (lf 140204511772910) (lf 1022420480646676518) (lf 140204511772910) (lf 140204511772910))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 1022421581366280248) (lf 286739)) (node (lf 11476983971) (lf 102263642062906) (lf 87971265757216) (lf 11476983971)) (node (lf 105015911243935) (lf 8486466131094915432478) (lf 105015911243935) (lf 105015911243935)) (node (lf 53332690034719) (lf 1144026463994544204) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 11476885643) (lf 3178809) (lf 828747003227209740) (lf 11476885643)) (node (lf 1417261) (lf 123154228772960) (lf 8117396144929766834212) (lf 1417261)) (node (lf 127008023044291) (lf 9298122878036193493036) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777095) (lf 123153356161108) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7748434236364146507923) (lf 3506535) (lf 882790198889971726) (lf 7748434236364146507923)) (node (lf 11879686313) (lf 981884780365135900) (lf 11879686313) (lf 11879686313)) (node (lf 12322920488879339945998) (lf 981880384332185646) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1957999) (lf 1022399588180606988) (lf 1957999) (lf 1957999))) (node (node (lf 33537319477269) (lf 837756401169678366) (lf 8117396136133673811988) (lf 33537319477269)) (node (lf 8120639543) (lf 139646433427484) (lf 8120639543) (lf 8120639543)) (node (lf 66526426882133) (lf 9372080996614564446262) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147447) (lf 1044959918186889238) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1597603) (lf 3195157) (lf 1022435875420307518) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 1144026464598868044) (lf 990896381961666622) (lf 88859811120682653817520134)) (node (lf 4228325425) (lf 9371981904228622581790) (lf 4228325425) (lf 4228325425)) (node (lf 69825364353055) (lf 9371972922318135263308) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 1171471) (lf 3211591) (lf 720652912501719052) (lf 1171471)) (node (lf 103915728511117) (lf 138547525812344) (lf 8117396151526836600880) (lf 103915728511117)) (node (lf 14564270279) (lf 1035922480349102124) (lf 14564270279) (lf 14564270279)) (node (lf 13282196222757367775272) (lf 8412724221582542372950) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 100615985504407) (lf 3539315) (lf 8117360104038119899150) (lf 100615985504407)) (node (lf 12416606357) (lf 1135009369000722460) (lf 12416606357) (lf 12416606357)) (node (lf 15101190289) (lf 8264979114614571089974) (lf 15101190289) (lf 15101190289)) (node (lf 16040714415) (lf 124803965763596) (lf 16040714415) (lf 16040714415))) (node (node (lf 34636831121423) (lf 86870345056286) (lf 891797398681600022) (lf 34636831121423)) (node (lf 103916399648923) (lf 8043564129339985739806) (lf 103916399648923) (lf 103916399648923)) (node (lf 123159866572952) (lf 9371873833230728282170) (lf 123159866572952) (lf 123159866572952)) (node (lf 8121032793) (lf 15234973790) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1237127) (lf 3178785) (lf 1022438076188426328) (lf 1237127)) (node (lf 3825541159) (lf 119855693643860) (lf 6789194540624220913696) (lf 3825541159)) (node (lf 11806195463340117327904) (lf 8412535047308448284716) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 123709890961569) (lf 8486466157483194499150) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 7600770206283894702214) (lf 3424597) (lf 7969840193544191967244) (lf 7600770206283894702214)) (node (lf 34637770711055) (lf 86869471903772) (lf 855785090578890808) (lf 34637770711055)) (node (lf 14698537163) (lf 7600896323561772761134) (lf 14698537163) (lf 14698537163)) (node (lf 614443) (lf 1008926171352268890) (lf 614443) (lf 614443))) (node (node (lf 5972893719) (lf 3383707) (lf 693636815919431700) (lf 5972893719)) (node (lf 1098981675520786580) (lf 1144027563506122780) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 14430134419) (lf 927841586850152502) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 124804099981326) (lf 679987) (lf 679987))) (node (node (lf 87421577519247) (lf 918829990421299246) (lf 8117360108436166410262) (lf 87421577519247)) (node (lf 4094009373) (lf 7896044219945569435678) (lf 4094009373) (lf 4094009373)) (node (lf 53332555817037) (lf 8486484160886587736122) (lf 53332555817037) (lf 53332555817037)) (node (lf 139104664395965) (lf 1022408385884373028) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1646725) (lf 3440941) (lf 6936642381429482881036) (lf 1646725)) (node (lf 15637815465) (lf 1026938371710943318) (lf 8560136014899087638560) (lf 15637815465)) (node (lf 125907840311491) (lf 8265060173910305767468) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076771388835266596) (lf 1144027563506466894) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11879456909) (lf 3490139) (lf 6493920524759159963662) (lf 11879456909)) (node (lf 131404458745999) (lf 837765192095219740) (lf 7969876249829001691198) (lf 131404458745999)) (node (lf 112713566560397) (lf 7896134300734210031662) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501029) (lf 9371981940512506298464) (lf 8389501029) (lf 8389501029))) (node (node (lf 14564139161) (lf 117653515763717) (lf 6493974571253223391252) (lf 14564139161)) (node (lf 101717107859607) (lf 1026940568519524380) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151174) (lf 981884782378696758) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1728691) (lf 124804502634516) (lf 1728691) (lf 1728691))) (node (node (lf 6509830173) (lf 1135007170581987382) (lf 891795195900248086) (lf 6509830173)) (node (lf 8523341879) (lf 927828390294700062) (lf 8523341879) (lf 8523341879)) (node (lf 51132995575837) (lf 1144016568390189114) (lf 51132995575837) (lf 51132995575837)) (node (lf 1148555360443678910) (lf 1022435873809694758) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1204357) (lf 3260681) (lf 1022435875017654328) (lf 1204357)) (node (lf 55528357437477) (lf 1144016568994218042) (lf 846773497304154160) (lf 55528357437477)) (node (lf 140200551833775) (lf 8265123216608507674654) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825498701903) (lf 963882478497087564) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 24740957921293) (lf 3391803) (lf 891797398010511372) (lf 24740957921293)) (node (lf 33538124849165) (lf 1144037459715145824) (lf 8117360117232259432486) (lf 33538124849165)) (node (lf 8486466154191170060422) (lf 8486484153190006341676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608413863) (lf 1135032458745249876) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 83418980732527781374738436) (lf 3391851) (lf 6789122473134578204686) (lf 83418980732527781374738436)) (node (lf 3959873587) (lf 100063611633692) (lf 3959873587) (lf 3959873587)) (node (lf 16040714439) (lf 9298167915131978907694) (lf 16040714439) (lf 16040714439)) (node (lf 8523735119) (lf 1022407284762116108) (lf 8523735119) (lf 8523735119))) (node (node (lf 51131384602653) (lf 927828393717252126) (lf 8560136008302017871892) (lf 51131384602653)) (node (lf 12416639129) (lf 6862963501421172195358) (lf 12416639129) (lf 12416639129)) (node (lf 66526426865689) (lf 8043699252721969889338) (lf 66526426865689) (lf 66526426865689)) (node (lf 7986798679) (lf 124805576867876) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 172037) (lf 3211543) (lf 138001460740158) (lf 172037)) (node (lf 127005875314855) (lf 981897977524863054) (lf 990900780008177734) (lf 127005875314855)) (node (lf 516145) (lf 6715398563727063498796) (lf 516145) (lf 516145)) (node (lf 53332690051161) (lf 1135019264605880396) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 43433863667727) (lf 3375437) (lf 6789194529629104635916) (lf 43433863667727)) (node (lf 130303739076749) (lf 1144052852743716988) (lf 7305757426680649449520) (lf 130303739076749)) (node (lf 1777865) (lf 1144008871808794668) (lf 1777865) (lf 1777865)) (node (lf 15638257833) (lf 8486529212276024311894) (lf 15638257833) (lf 15638257833))) (node (node (lf 118208171532435) (lf 3449251) (lf 7969822180245194080270) (lf 118208171532435)) (node (lf 12685090965) (lf 963882476215304220) (lf 12685090965) (lf 12685090965)) (node (lf 1843405) (lf 7600977392753112088630) (lf 1843405) (lf 1843405)) (node (lf 1941681) (lf 124804905680910) (lf 1941681) (lf 1941681))) (node (node (lf 52228882882575) (lf 1144001175697211422) (lf 6493974572352735019030) (lf 52228882882575)) (node (lf 9224227824150620029098) (lf 6863008537417445982238) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12765696389844770185290) (lf 1035930175722389562) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 113643491687329514818043960) (lf 1022408385615937568) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 335889) (lf 3178789) (lf 124809334472796) (lf 335889)) (node (lf 7046766629) (lf 126452897726548) (lf 8117360113933724549152) (lf 7046766629)) (node (lf 13624713411) (lf 7600896322462261133356) (lf 13624713411) (lf 13624713411)) (node (lf 827491) (lf 8265123242996786741326) (lf 827491) (lf 827491))) (node (node (lf 1187857) (lf 3473751) (lf 7969849200743446724620) (lf 1187857)) (node (lf 97318524510375) (lf 819749693805658140) (lf 972878680890736696) (lf 97318524510375)) (node (lf 8043708269824413548682) (lf 8264979110216524578862) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056429) (lf 1026940569861783642) (lf 2056429) (lf 2056429))) (node (node (lf 3825475609) (lf 3506559) (lf 720660612706992148) (lf 3825475609)) (node (lf 34638441930775) (lf 125351037141020) (lf 34638441930775) (lf 34638441930775)) (node (lf 51133264076869) (lf 981884780365381686) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007267) (lf 1022405086275698708) (lf 2007267) (lf 2007267))) (node (node (lf 7010483411371519295630) (lf 1035923580733145134) (lf 7305739397988488773654) (lf 7010483411371519295630)) (node (lf 12685107373) (lf 8486340030305348829214) (lf 12685107373) (lf 12685107373)) (node (lf 68725718605909) (lf 8486511182484352008250) (lf 68725718605909) (lf 68725718605909)) (node (lf 1139548161054572732) (lf 1022424878559035428) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1384601) (lf 3359023) (lf 8559955859918876213260) (lf 1384601)) (node (lf 3959791659) (lf 117656670634070) (lf 7969876233336327274528) (lf 3959791659)) (node (lf 1026930679425286276) (lf 9371873825534146887724) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108474179749) (lf 1035945568885194836) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1450129) (lf 3342687) (lf 5903633721598635327502) (lf 1450129)) (node (lf 8781505959783715651726) (lf 963865983540641820) (lf 8117540274411494113342) (lf 8781505959783715651726)) (node (lf 13758931085) (lf 9371873826633658515502) (lf 13758931085) (lf 13758931085)) (node (lf 8389500973) (lf 1035953266674679908) (lf 8389500973) (lf 8389500973))) (node (node (lf 102815008776331) (lf 125353386082332) (lf 7231844334202947633172) (lf 102815008776331)) (node (lf 135802505322663) (lf 1144034160575987740) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415303) (lf 1008906380142968886) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121131109) (lf 1022405086409916438) (lf 8121131109) (lf 8121131109))) (node (node (lf 123705863954577) (lf 918836587625283642) (lf 990874387702579222) (lf 123705863954577)) (node (lf 34638576148527) (lf 927828392710619166) (lf 34638576148527) (lf 34638576148527)) (node (lf 139103322218715) (lf 8043708269816829296716) (lf 139103322218715) (lf 139103322218715)) (node (lf 8523817057) (lf 1022418282294476848) (lf 8523817057) (lf 8523817057))))) (node (node (node (node (lf 1204359) (lf 3244301) (lf 1044959920468590648) (lf 1204359)) (node (lf 15369281699) (lf 981896877879017548) (lf 846777895350665272) (lf 15369281699)) (node (lf 1144019321196298414) (lf 9371927861033094037534) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 69825364451415) (lf 8486484170782192386124) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 81000833945388945089052676) (lf 3522875) (lf 1044919785341386764) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 1135032459483644004) (lf 7969840207837843128358) (lf 97318390292645)) (node (lf 4899528773) (lf 8486511174787770613804) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394278) (lf 138546787582036) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 83572884127876) (lf 3539307) (lf 8117288046444081840142) (lf 83572884127876)) (node (lf 1466515) (lf 927843783054671900) (lf 1466515) (lf 1466515)) (node (lf 131405532684431) (lf 9298194936729743179822) (lf 131405532684431) (lf 131405532684431)) (node (lf 2089199) (lf 1022418279878557708) (lf 2089199) (lf 2089199))) (node (node (lf 51131384569869) (lf 963857190736281630) (lf 8117450179329202356244) (lf 51131384569869)) (node (lf 94905178124558541550665770) (lf 8264916051025648255006) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103972048137830297449857048) (lf 9298077849736501100602) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 17114783959) (lf 124807187480636) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1220741) (lf 3326231) (lf 1022438074846249028) (lf 1220741)) (node (lf 6715398561535624495238) (lf 113258624122958) (lf 120956614590556) (lf 6715398561535624495238)) (node (lf 499769) (lf 8264925065921484406828) (lf 499769) (lf 499769)) (node (lf 53332690018337) (lf 981897974504915022) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 81605370723245044590043142) (lf 3490125) (lf 8117360102938608271372) (lf 81605370723245044590043142)) (node (lf 8707655931444491223180) (lf 783713199668314140) (lf 8560136023695180660784) (lf 8707655931444491223180)) (node (lf 5302231115) (lf 819750795330633774) (lf 5302231115) (lf 5302231115)) (node (lf 893027) (lf 1035945570093285462) (lf 893027) (lf 893027))) (node (node (lf 7895918115861830975622) (lf 3375485) (lf 846754801579950094) (lf 7895918115861830975622)) (node (lf 16443187349) (lf 112158239719452) (lf 16443187349) (lf 16443187349)) (node (lf 1843345) (lf 8265060179407863906358) (lf 1843345) (lf 1843345)) (node (lf 958547) (lf 1022408384407977998) (lf 958547) (lf 958547))) (node (node (lf 10551960982613844549646) (lf 1008900883457245228) (lf 7231844335302459260950) (lf 10551960982613844549646)) (node (lf 9224227823600260169882) (lf 8264961087021922041886) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733373595) (lf 8043744288718243676218) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007675) (lf 1022421579755667488) (lf 1007675) (lf 1007675)))) (node (node (node (lf 79791760605869320014184452) (lf 3309861) (lf 5903597691702104670220) (lf 79791760605869320014184452)) (node (lf 11342766245) (lf 138547525812308) (lf 7010591498306157215776) (lf 11342766245)) (node (lf 14161633475) (lf 8264979109117012951084) (lf 14161633475) (lf 14161633475)) (node (lf 1859779) (lf 1008919574282502222) (lf 1859779) (lf 1859779))) (node (node (lf 2214731789) (lf 3227993) (lf 8117450174931155845132) (lf 2214731789)) (node (lf 97318524477583) (lf 963864884028997660) (lf 8117423179721670639676) (lf 97318524477583)) (node (lf 12249052438445024641036) (lf 9371783754641110941742) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 2056431) (lf 1135026961187274842) (lf 2056431) (lf 2056431))) (node (node (lf 10805780631) (lf 94567060045852) (lf 846761402273595412) (lf 10805780631)) (node (lf 93696104730989123407855638) (lf 139646433132572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 8043744286519220420662) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023651) (lf 1022418280415428628) (lf 2023651) (lf 2023651))) (node (node (lf 855771900802154638) (lf 1144009971924451374) (lf 7305757412386998288406) (lf 855771900802154638)) (node (lf 138551150198956) (lf 7600977379558972555294) (lf 138551150198956) (lf 138551150198956)) (node (lf 68725718605853) (lf 8486529196882861523002) (lf 68725718605853) (lf 68725718605853)) (node (lf 8523735103) (lf 124805576376356) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 1006739467) (lf 3522863) (lf 6789077436038792790028) (lf 1006739467)) (node (lf 12550774955) (lf 1144031962157006934) (lf 972865486751203360) (lf 12550774955)) (node (lf 56630687948871) (lf 1026915279752036396) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003056068993060733092) (lf 1008926169741606996) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10403094675) (lf 3391845) (lf 6936651389728249266190) (lf 10403094675)) (node (lf 3288719405) (lf 1035923578652311580) (lf 8117459212916736180292) (lf 3288719405)) (node (lf 121509793800333) (lf 95665565368366) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941709) (lf 1144039658134372452) (lf 1941709) (lf 1941709))) (node (node (lf 120409073868939) (lf 138547525812252) (lf 8560009907512451268628) (lf 120409073868939)) (node (lf 9076653869361651925158) (lf 1135030259721961500) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 972895731106496662) (lf 1026920778652483638) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7852564565) (lf 1022418280549646358) (lf 7852564565) (lf 7852564565))) (node (node (lf 123156108132496) (lf 963872583764852794) (lf 792721505682587680) (lf 123156108132496)) (node (lf 69823216705583) (lf 981871586225848350) (lf 69823216705583) (lf 69823216705583)) (node (lf 123160135155916) (lf 9371873843126332932172) (lf 123160135155916) (lf 123160135155916)) (node (lf 1024121) (lf 1022424879364341808) (lf 1024121) (lf 1024121)))))) (node (node (node (node (node (lf 155659) (lf 3449251) (lf 124806381682736) (lf 155659)) (node (lf 2885984291) (lf 1035930175722176517) (lf 891800697484918816) (lf 2885984291)) (node (lf 105015911309487) (lf 8043744273325080887326) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690034775) (lf 1035940071327039564) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 10403045515) (lf 3424567) (lf 720660612170121228) (lf 10403045515)) (node (lf 12550758563) (lf 1135026961925505114) (lf 6936768495413189017636) (lf 12550758563)) (node (lf 127008023060679) (lf 8412679162496524402732) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563847118798886) (lf 1144034160575987796) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14161207443) (lf 3408231) (lf 8559964868217642598414) (lf 14161207443)) (node (lf 11879702701) (lf 927841584031383580) (lf 990910671586295896) (lf 11879702701)) (node (lf 52232104501263) (lf 963865985822670894) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980484301) (lf 1144052852273938552) (lf 16980484301) (lf 16980484301))) (node (node (lf 981886983751221386) (lf 819742002525945886) (lf 8117360107336654782484) (lf 981886983751221386)) (node (lf 1515577) (lf 1135033558256893980) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 9371981917422762115126) (lf 1777753) (lf 1777753)) (node (lf 8523817079) (lf 1022435872735952918) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1597579) (lf 3260687) (lf 1044959920737026108) (lf 1597579)) (node (lf 56628540203047) (lf 112159246712908) (lf 990895282450038844) (lf 56628540203047)) (node (lf 4228358193) (lf 9298185920734395400222) (lf 4228358193) (lf 4228358193)) (node (lf 69825364418639) (lf 1008918474770874444) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 7527046280383705464964) (lf 3260741) (lf 7010483400919983849484) (lf 7527046280383705464964)) (node (lf 103915728511141) (lf 1144040758115811430) (lf 6936804530807277813808) (lf 103915728511141)) (node (lf 7047159881) (lf 1026915281094344748) (lf 7047159881) (lf 7047159881)) (node (lf 57731273498697) (lf 981902374564741206) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 84023517546404981246148614) (lf 3424627) (lf 747675609777618958) (lf 84023517546404981246148614)) (node (lf 12550824083) (lf 1026922976333217820) (lf 12550824083) (lf 12550824083)) (node (lf 15101190345) (lf 837769591886659638) (lf 15101190345) (lf 15101190345)) (node (lf 16040911023) (lf 972854491970469900) (lf 16040911023) (lf 16040911023))) (node (node (lf 18144022421519) (lf 1026907585385365534) (lf 846761402407813142) (lf 18144022421519)) (node (lf 105016045559979) (lf 6862972508620426952734) (lf 105016045559979) (lf 105016045559979)) (node (lf 123159866687640) (lf 8486430117691059191866) (lf 123159866687640) (lf 123159866687640)) (node (lf 1144050110474928310) (lf 124807858569286) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 319495) (lf 3408159) (lf 124807858077766) (lf 319495)) (node (lf 1384489) (lf 1144027564110495822) (lf 6494001599448057430048) (lf 1384489)) (node (lf 466993) (lf 819749695819005996) (lf 466993) (lf 466993)) (node (lf 6510288929) (lf 8043744299713359953998) (lf 6510288929) (lf 6510288929))) (node (node (lf 113811198697611) (lf 3457359) (lf 8117396131735627300876) (lf 113811198697611)) (node (lf 34637904994343) (lf 86867055984668) (lf 7969840217733447778360) (lf 34637904994343)) (node (lf 14698520779) (lf 9297978763947629002798) (lf 14698520779) (lf 14698520779)) (node (lf 909355) (lf 9372081014206750490710) (lf 909355) (lf 909355))) (node (node (lf 1677910037) (lf 3506557) (lf 972855591146553358) (lf 1677910037)) (node (lf 1098981675520901268) (lf 981897974504865820) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 6107619411) (lf 7896134305132256542774) (lf 6107619411) (lf 6107619411)) (node (lf 1007699) (lf 1022425976594284558) (lf 1007699) (lf 1007699))) (node (node (lf 88521357582479) (lf 1135001673158066220) (lf 8560009908611962896406) (lf 88521357582479)) (node (lf 33539064438813) (lf 7527109338470707314718) (lf 33539064438813) (lf 33539064438813)) (node (lf 1126020317460381850) (lf 9298122885732774887482) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2072701) (lf 1130524463487221792) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1187973) (lf 3309863) (lf 5903624713299868942348) (lf 1187973)) (node (lf 12416524453) (lf 1008923970718318597) (lf 7969840204539308245024) (lf 12416524453)) (node (lf 97926090784102505085681668) (lf 9371783753541599313964) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 64328208785445) (lf 1035941172046774350) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 11879456911) (lf 3391835) (lf 693635716005134350) (lf 11879456911)) (node (lf 105015105904783) (lf 1135001672419213340) (lf 8117540273311982485564) (lf 105015105904783)) (node (lf 13758980293) (lf 9298077843139431333934) (lf 13758980293) (lf 13758980293)) (node (lf 2056363) (lf 9371972933313251541088) (lf 2056363) (lf 2056363))) (node (node (lf 14563877013) (lf 112159246352412) (lf 990876590349713428) (lf 14563877013)) (node (lf 105015777091751) (lf 1135024762163740700) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232775720983) (lf 9371909859828724056118) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056371) (lf 1022435872601735188) (lf 2056371) (lf 2056371))) (node (node (lf 2214846481) (lf 981884783251111990) (lf 7969876227838769135638) (lf 2214846481)) (node (lf 8523341883) (lf 918821193455861790) (lf 8523341883) (lf 8523341883)) (node (lf 53332555702301) (lf 9298194943326812946490) (lf 53332555702301) (lf 53332555702301)) (node (lf 1148555360443678910) (lf 1022421580158320678) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 548899) (lf 3178761) (lf 1022424879901212728) (lf 548899)) (node (lf 12013887651) (lf 1135009369605242938) (lf 1044923084815794208) (lf 12013887651)) (node (lf 140200551866543) (lf 963857189729648670) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690001999) (lf 8043744298613848326220) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 13624369291) (lf 3277113) (lf 846761401736724492) (lf 13624369291)) (node (lf 26941055131685) (lf 123154362990688) (lf 8117423166527531106340) (lf 26941055131685)) (node (lf 127008023109831) (lf 9371909854331165917228) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407277777063) (lf 1135030259721961556) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1220629) (lf 3539303) (lf 990876589947060238) (lf 1220629)) (node (lf 11879686289) (lf 1008906378532012060) (lf 11879686289) (lf 11879686289)) (node (lf 100949364644899552838074382) (lf 9298140893534214635566) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735143) (lf 124804905664524) (lf 8523735143) (lf 8523735143))) (node (node (lf 51129505521685) (lf 918821194328277022) (lf 7969840197942238478356) (lf 51129505521685)) (node (lf 66524279136297) (lf 1144052852273938460) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769431) (lf 7600977394952135344186) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800679) (lf 87971265798176) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 7158066364012550996100) (lf 3277077) (lf 1022438074443595838) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 113258623828046) (lf 104463940173886) (lf 88859811120685952419553286)) (node (lf 4228325409) (lf 1134993975838441502) (lf 4228325409) (lf 4228325409)) (node (lf 105784551419033653416149022) (lf 1035940072535146572) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 25840603766799) (lf 3260743) (lf 8560009903114404757516) (lf 25840603766799)) (node (lf 130304812916909) (lf 139646903238776) (lf 828759094768107568) (lf 130304812916909)) (node (lf 15638012103) (lf 9298194935630231552044) (lf 15638012103) (lf 15638012103)) (node (lf 13282196222757233557544) (lf 1008923972329013334) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 118208171548823) (lf 3252619) (lf 792711606051405838) (lf 118208171548823)) (node (lf 12685041829) (lf 1144016568389681180) (lf 12685041829) (lf 12685041829)) (node (lf 1695889) (lf 837769594302578742) (lf 1695889) (lf 1695889)) (node (lf 1958121) (lf 1044959917515800588) (lf 1958121) (lf 1958121))) (node (node (lf 52229017165839) (lf 86870479274014) (lf 972862191974416406) (lf 52229017165839)) (node (lf 103916399583387) (lf 783713204634501150) (lf 103916399583387) (lf 103916399583387)) (node (lf 1794139) (lf 963872580610719802) (lf 1794139) (lf 1794139)) (node (lf 8121032761) (lf 16845586526) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1368199) (lf 3211553) (lf 118753900347480) (lf 1368199)) (node (lf 7046766631) (lf 123154228576340) (lf 6936768493214165762080) (lf 7046766631)) (node (lf 1597507) (lf 819749698234925100) (lf 1597507) (lf 1597507)) (node (lf 15101304993) (lf 963883578008715342) (lf 15101304993) (lf 15101304993))) (node (node (lf 7600842263877932630150) (lf 3473749) (lf 8117414146134136815628) (lf 7600842263877932630150)) (node (lf 91277957943850287122169894) (lf 1134993975837704220) (lf 7969885253729721565240) (lf 91277957943850287122169894)) (node (lf 13893197963) (lf 837765193840148526) (lf 13893197963) (lf 13893197963)) (node (lf 109412288176133264657432618) (lf 9298167939321234718810) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214797333) (lf 3408255) (lf 5903633724897170210836) (lf 2214797333)) (node (lf 1499191) (lf 117653516222492) (lf 1499191) (lf 1499191)) (node (lf 14698569923) (lf 9298086854736732602422) (lf 14698569923) (lf 14698569923)) (node (lf 111830139851395718072385586) (lf 1044959917650018318) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 105014032031895) (lf 95666437783598) (lf 792716004097916950) (lf 105014032031895)) (node (lf 8389107757) (lf 8043618172535514284062) (lf 8389107757) (lf 8389107757)) (node (lf 68725987057755) (lf 981886981401952314) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104127525053) (lf 1022418281489170468) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1253521) (lf 3457325) (lf 7010429357724455305228) (lf 1253521)) (node (lf 15637881001) (lf 1026938371845161046) (lf 7969849211738563002400) (lf 15637881001)) (node (lf 125907840344261) (lf 918828890037256236) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307766132933) (lf 9372081009808703979598) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1187981) (lf 3539291) (lf 7010429358823966933006) (lf 1187981)) (node (lf 7010555477762724118670) (lf 918829986595848220) (lf 8117450202418946539582) (lf 7010555477762724118670)) (node (lf 121509793849485) (lf 8043708253324154880046) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315693645) (lf 1135030259722158176) (lf 7315693645) (lf 7315693645))) (node (node (lf 7969822190145161576596) (lf 119855693643804) (lf 6789122476433113088020) (lf 7969822190145161576596)) (node (lf 135802102669479) (lf 1035947767908483100) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 9298140897932261146678) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9224480056518695862450) (lf 1044959918052671508) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6509830161) (lf 1135007170716205110) (lf 8117540252421261557782) (lf 6509830161)) (node (lf 4228243487) (lf 7896134291938117009438) (lf 4228243487) (lf 4228243487)) (node (lf 68725718556701) (lf 9372080998813587701818) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523849849) (lf 1022438072832983078) (lf 8523849849) (lf 8523849849))))) (node (node (node (node (lf 1335429) (lf 3293449) (lf 1022438074040942648) (lf 1335429)) (node (lf 10773096719422698307588) (lf 927853682350473292) (lf 882802294323183664) (lf 10773096719422698307588)) (node (lf 140200551833759) (lf 8412697169198452523038) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332689936415) (lf 9298122895628379537484) (lf 53332689936415) (lf 53332689936415))) (node (node (lf 42333143965709) (lf 3440955) (lf 972862191303327756) (lf 42333143965709)) (node (lf 90673421238059478307651620) (lf 1035953267547095140) (lf 7969822193439333613606) (lf 90673421238059478307651620)) (node (lf 8486466157489772093574) (lf 981879284820557868) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407143297191) (lf 1144039658134208596) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10182981044251920580612) (lf 3441003) (lf 6936696425724523053070) (lf 10182981044251920580612)) (node (lf 1499315) (lf 1135007169977434140) (lf 1499315) (lf 1499315)) (node (lf 13893165199) (lf 9371954891426951331886) (lf 13893165199) (lf 13893165199)) (node (lf 8523735087) (lf 1022408384273760268) (lf 8523735087) (lf 8523735087))) (node (node (lf 33537050976269) (lf 86870344761374) (lf 8117423157731438084116) (lf 33537050976269)) (node (lf 101717040758936) (lf 7527046288075924013086) (lf 101717040758936) (lf 101717040758936)) (node (lf 103971162662587912732344344) (lf 8265060181606887161914) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7986798647) (lf 124805711085606) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 303109) (lf 3227927) (lf 1044959920871243838) (lf 303109)) (node (lf 100617059360931) (lf 1008919575154917454) (lf 108861986684998) (lf 100617059360931)) (node (lf 516129) (lf 6862972516317008347180) (lf 516129) (lf 516129)) (node (lf 6510338141) (lf 1144026463994839116) (lf 6510338141) (lf 6510338141))) (node (node (lf 81604190059559036492267526) (lf 3391821) (lf 6936768482219049484300) (lf 81604190059559036492267526)) (node (lf 130304812884109) (lf 1144052852273938439) (lf 7969840213335401267248) (lf 130304812884109)) (node (lf 1908937) (lf 9372080991117006307372) (lf 1908937) (lf 1908937)) (node (lf 15638241481) (lf 1026938370838528086) (lf 15638241481) (lf 15638241481))) (node (node (lf 118209782145171) (lf 3473785) (lf 8117396132835138928654) (lf 118209782145171)) (node (lf 16443220153) (lf 981896874993221660) (lf 16443220153) (lf 16443220153)) (node (lf 15101173905) (lf 918834385179476022) (lf 15101173905) (lf 15101173905)) (node (lf 1908913) (lf 137999045214222) (lf 1908913) (lf 1908913))) (node (node (lf 52231030431767) (lf 1144001175831429150) (lf 6789122477532624715798) (lf 52231030431767)) (node (lf 9224227824150620029082) (lf 819741999237611550) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12765696388745191374922) (lf 102262635135034) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1024123) (lf 1022413883174158368) (lf 1024123) (lf 1024123)))) (node (node (node (lf 598033) (lf 3195173) (lf 1044959922884509788) (lf 598033)) (node (lf 3825606697) (lf 8926462036) (lf 792721501656055840) (lf 3825606697)) (node (lf 14161584323) (lf 837764094328520748) (lf 14161584323) (lf 14161584323)) (node (lf 843875) (lf 981897976518230094) (lf 843875) (lf 843875))) (node (node (lf 1140973581) (lf 3539287) (lf 8117423153333391573004) (lf 1140973581)) (node (lf 105015240155307) (lf 837764092583575580) (lf 8560262128882793775160) (lf 105015240155307)) (node (lf 1679437) (lf 8486340039101441851438) (lf 1679437) (lf 1679437)) (node (lf 1941707) (lf 1035947769116541018) (lf 1941707) (lf 1941707))) (node (node (lf 5972959257) (lf 3539327) (lf 747682210471264276) (lf 5972959257)) (node (lf 31339772698647) (lf 126450682986524) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133264076821) (lf 1008906378532257846) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007251) (lf 1022407285298987028) (lf 2007251) (lf 2007251))) (node (node (lf 720663361889681550) (lf 95666438078510) (lf 7969822184643240591382) (lf 720663361889681550)) (node (lf 16980091067) (lf 837756400163045406) (lf 16980091067) (lf 16980091067)) (node (lf 51133398294557) (lf 1008908579166224442) (lf 51133398294557) (lf 51133398294557)) (node (lf 1139548160517701820) (lf 1022425978070679588) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1646745) (lf 3408175) (lf 693636815382560780) (lf 1646745)) (node (lf 3959808043) (lf 117656804851798) (lf 8117450185926272122912) (lf 3959808043)) (node (lf 1026932878448541828) (lf 963864884029325356) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074085041039229124) (lf 117655797940308) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1204243) (lf 3408225) (lf 6124994650483552600078) (lf 1204243)) (node (lf 8781505959783715618958) (lf 981880382318559260) (lf 972881979425620030) (lf 8781505959783715618958)) (node (lf 15906611405) (lf 963865983540953134) (lf 15906611405) (lf 15906611405)) (node (lf 7315497005) (lf 9298194966416557129828) (lf 7315497005) (lf 7315497005))) (node (node (lf 120407194820747) (lf 126452897726492) (lf 7969714097152671875092) (lf 120407194820747)) (node (lf 135802505322647) (lf 1026943867054456860) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441649815) (lf 9298167919530025418806) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131093) (lf 1022407285433204758) (lf 8121131093) (lf 8121131093))) (node (node (lf 88521290481808) (lf 927843786880041018) (lf 8560280124589605617686) (lf 88521290481808)) (node (lf 34638576148511) (lf 9298086841542593069086) (lf 34638576148511) (lf 34638576148511)) (node (lf 139103053766861) (lf 8265069198701746569292) (lf 139103053766861) (lf 139103053766861)) (node (lf 1040505) (lf 1022420481317765168) (lf 1040505) (lf 1040505))))) (node (node (node (node (lf 1335431) (lf 3260685) (lf 1022421581634715708) (lf 1335431)) (node (lf 11611218085) (lf 1008918475643289676) (lf 990893083426783288) (lf 11611218085)) (node (lf 1144019321196298398) (lf 1008893186003435550) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 52232909938719) (lf 981896877006602316) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 95117487743115) (lf 3350935) (lf 6051252709085342334988) (lf 95117487743115)) (node (lf 103915728511147) (lf 1144039658604183652) (lf 8117423167627042734118) (lf 103915728511147)) (node (lf 5973286983) (lf 1008900882584829996) (lf 5973286983) (lf 5973286983)) (node (lf 8781695141208057757862) (lf 139646433427540) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1237015) (lf 3285391) (lf 720654012013346830) (lf 1237015)) (node (lf 12550856883) (lf 102260219002908) (lf 12550856883) (lf 12550856883)) (node (lf 1071970524325265550) (lf 1135002771931463726) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1958095) (lf 1022420478901846028) (lf 1958095) (lf 1958095))) (node (node (lf 10478164998020239958036) (lf 981871589111578654) (lf 990873288190951444) (lf 10478164998020239958036)) (node (lf 11585104751533025091634) (lf 8412490003615593103390) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 123709622509769) (lf 9371864826031473524794) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114783927) (lf 138001327013948) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1351813) (lf 3375389) (lf 124807723860036) (lf 1351813)) (node (lf 8486285992611741450374) (lf 113258758340686) (lf 1044956070164627548) (lf 8486285992611741450374)) (node (lf 4094042145) (lf 8412499018511429255212) (lf 4094042145) (lf 4094042145)) (node (lf 6510338081) (lf 1008919572671791182) (lf 6510338081) (lf 6510338081))) (node (node (lf 87420906365067) (lf 3539277) (lf 6936804511016068513804) (lf 87420906365067)) (node (lf 8707709976289488486540) (lf 819741997224149020) (lf 7969849220534656024624) (lf 8707709976289488486540)) (node (lf 6107537483) (lf 7896026214343152943150) (lf 6107537483) (lf 6107537483)) (node (lf 1007725) (lf 9298194958719975735382) (lf 1007725) (lf 1007725))) (node (node (lf 7896026202252887867526) (lf 3391869) (lf 7969849201842958352398) (lf 7896026202252887867526)) (node (lf 12684927125) (lf 1135019264605519900) (lf 12684927125) (lf 12684927125)) (node (lf 1008919579920498832) (lf 918834387595395126) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 958515) (lf 1022413881966198798) (lf 958515) (lf 958515))) (node (node (lf 10551960982613777367054) (lf 1008900883591462956) (lf 7305631311597431685142) (lf 10551960982613777367054)) (node (lf 1548349) (lf 8412535039611866890270) (lf 1548349) (lf 1548349)) (node (lf 1126020867820241098) (lf 8265105217603160948794) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2072827) (lf 1022424878290599968) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1187975) (lf 3162407) (lf 6493893502061884063756) (lf 1187975)) (node (lf 11879653543) (lf 139646903238740) (lf 7969822190140798730272) (lf 11879653543)) (node (lf 8338874188302428700867) (lf 8412553061706957799468) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859747) (lf 9298167932724164952142) (lf 1859747) (lf 1859747))) (node (node (lf 3288473613) (lf 3277145) (lf 8117540246923703418892) (lf 3288473613)) (node (lf 105015240155279) (lf 981879282806915100) (lf 855787289602146364) (lf 105015240155279)) (node (lf 12249124496039062568972) (lf 918829987132964910) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958091) (lf 1144034160576233562) (lf 1958091) (lf 1958091))) (node (node (lf 12416393367) (lf 95666437472284) (lf 855768601528352788) (lf 12416393367)) (node (lf 93696104703966975552176150) (lf 981902372551442460) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974726248130400632852) (lf 8265105215404137693238) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023635) (lf 1022420479438716948) (lf 2023635) (lf 2023635))) (node (node (lf 855771350710796430) (lf 837769595174993974) (lf 7969840199041750106134) (lf 855771350710796430)) (node (lf 1564735) (lf 918821191039942686) (lf 1564735) (lf 1564735)) (node (lf 53332555767885) (lf 1026922977675739194) (lf 53332555767885) (lf 53332555767885)) (node (lf 8523604031) (lf 1044959919126413348) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 9597722763) (lf 3178801) (lf 6936651388628737638412) (lf 9597722763)) (node (lf 11611234443) (lf 1008926172224684122) (lf 990879885260718112) (lf 11611234443)) (node (lf 98530627489893313900199942) (lf 94566053740588) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074083391570215076) (lf 1026940568519524436) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 12013707411) (lf 3424613) (lf 7010438366023221690382) (lf 12013707411)) (node (lf 3288702993) (lf 95665565057052) (lf 8560262135479863541828) (lf 3288702993)) (node (lf 130306960629901) (lf 1135002771931168814) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941677) (lf 9372081021903331885156) (lf 1941677) (lf 1941677))) (node (node (lf 837756402512576650) (lf 139646903238684) (lf 6494001592850987663380) (lf 837756402512576650)) (node (lf 9076653869361651925142) (lf 1144037459110920220) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108004270019068054) (lf 9298185933928534933558) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16980549861) (lf 1022420479572934678) (lf 16980549861) (lf 16980549861))) (node (node (lf 1008894837821472912) (lf 981886982274367546) (lf 828750302701617184) (lf 1008894837821472912)) (node (lf 69823216705567) (lf 1008893184392724510) (lf 69823216705567) (lf 69823216705567)) (node (lf 138553499295962) (lf 963882476215369804) (lf 138553499295962) (lf 138553499295962)) (node (lf 1024097) (lf 1022425978875985968) (lf 1024097) (lf 1024097)))))) (node (node (node (node (node (lf 286731) (lf 3514795) (lf 1044959919931719728) (lf 286731)) (node (lf 11208532131) (lf 1035930175722176519) (lf 972865490777735200) (lf 11208532131)) (node (lf 105015911309471) (lf 8265105202209998159902) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690034767) (lf 112158239785036) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 11476787339) (lf 3473719) (lf 747682209934393356) (lf 11476787339)) (node (lf 12550758539) (lf 1144034161046044762) (lf 8117360116132747804708) (lf 12550758539)) (node (lf 118211393151171) (lf 8486466138791496826924) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214755541699262988326) (lf 1026943867054456916) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 12013756563) (lf 3424615) (lf 720660612304338958) (lf 12013756563)) (node (lf 11879702697) (lf 100061195714588) (lf 1044953867785846872) (lf 11879702697)) (node (lf 12322920488879339946054) (lf 9298122879135705120814) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16980484269) (lf 1022395190134030348) (lf 16980484269) (lf 16980484269))) (node (node (lf 8043618172539877081226) (lf 819742002660163614) (lf 792714904586289172) (lf 8043618172539877081226)) (node (lf 3825655849) (lf 1144040757645852700) (lf 3825655849) (lf 3825655849)) (node (lf 53332287348821) (lf 1135007169977974838) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147495) (lf 1022438071759241238) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1335443) (lf 3293455) (lf 1022424880303865918) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 1135019265344110668) (lf 103364428546108) (lf 88858040197222780681601030)) (node (lf 4228358177) (lf 1035914783767707678) (lf 4228358177) (lf 4228358177)) (node (lf 52232641437727) (lf 9298167931624653324364) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 918828891447050372) (lf 3342661) (lf 7969714092754625363980) (lf 918828891447050372)) (node (lf 97318390243469) (lf 1144040758250029158) (lf 7010591507102250238000) (lf 97318390243469)) (node (lf 13490512069) (lf 9298185928430976794668) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738633) (lf 9298140915524447191126) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 84023517546408279781031942) (lf 3473779) (lf 6936768483318561112078) (lf 84023517546408279781031942)) (node (lf 12685090995) (lf 1035930175722176540) (lf 12685090995) (lf 12685090995)) (node (lf 1695945) (lf 7896044233139708969014) (lf 1695945) (lf 1695945)) (node (lf 17114718415) (lf 1022435872064864268) (lf 17114718415) (lf 17114718415))) (node (node (lf 34636831121431) (lf 1035914784640122910) (lf 855768601662570518) (lf 34636831121431)) (node (lf 105016045559963) (lf 783713202218582046) (lf 105016045559963) (lf 105016045559963)) (node (lf 119311374549144) (lf 927843785873408058) (lf 119311374549144) (lf 119311374549144)) (node (lf 8121147497) (lf 124809334964316) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 581639) (lf 3490079) (lf 1044959921408114758) (lf 581639)) (node (lf 2751782949) (lf 117656670355540) (lf 6789149504627947126816) (lf 2751782949)) (node (lf 466977) (lf 8043600165833586163756) (lf 466977) (lf 466977)) (node (lf 12986944728738600517664) (lf 8265105228598277226574) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 113811198828687) (lf 3490127) (lf 8560117989505461846028) (lf 113811198828687)) (node (lf 26941189316623) (lf 963857187447488540) (lf 7969849224932702535736) (lf 26941189316623)) (node (lf 13758980235) (lf 9371765740242601426990) (lf 13758980235) (lf 13758980235)) (node (lf 811083) (lf 8412724223781565628506) (lf 811083) (lf 811083))) (node (node (lf 2214797335) (lf 3539325) (lf 990869989656068110) (lf 2214797335)) (node (lf 1098979476094877844) (lf 113257751363612) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 14698602707) (lf 8043708257722201391158) (lf 14698602707) (lf 14698602707)) (node (lf 811091) (lf 1022435872199081998) (lf 811091) (lf 811091))) (node (node (lf 105014166282391) (lf 1144008872278605868) (lf 8117315072439892623382) (lf 105014166282391)) (node (lf 68723570860077) (lf 7600896314765679738910) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810525) (lf 9371909862027747311674) (lf 1810525) (lf 1810525)) (node (lf 8389369917) (lf 124805307940896) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1253509) (lf 3375405) (lf 6493920523659648335884) (lf 1253509)) (node (lf 15637749925) (lf 1008923973201428566) (lf 8117414157129253093408) (lf 15637749925)) (node (lf 97926681115941660810297348) (lf 918828887621337132) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076773038304280644) (lf 9298194954321929224270) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1187983) (lf 3440987) (lf 5903624714399380570126) (lf 1187983)) (node (lf 105015105872015) (lf 1144008871808172060) (lf 972880879913992252) (lf 105015105872015)) (node (lf 14832738507) (lf 9371864819434403758126) (lf 14832738507) (lf 14832738507)) (node (lf 1663147) (lf 1035951067651424352) (lf 1663147) (lf 1663147))) (node (node (lf 12416458905) (lf 113258623778844) (lf 84672328220692) (lf 12416458905)) (node (lf 105015777091735) (lf 1144031961552699420) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106488855) (lf 8265123229802647207990) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859795) (lf 1022438071625023508) (lf 1859795) (lf 1859795))) (node (node (lf 6509830175) (lf 1026920779524898870) (lf 8117450180428713984022) (lf 6509830175)) (node (lf 4228309039) (lf 9298077834343338311710) (lf 4228309039) (lf 4228309039)) (node (lf 68725987057693) (lf 9371981919621785370682) (lf 68725987057693) (lf 68725987057693)) (node (lf 140204511772862) (lf 1022424878693253158) (lf 140204511772862) (lf 140204511772862))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211529) (lf 1022425979412856888) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 1135009369739460666) (lf 990882088310505508) (lf 8338730055520019054755)) (node (lf 140200551866527) (lf 9298122870339612098590) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825498701911) (lf 8265105227498765598796) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 7453250302387237781643) (lf 3309881) (lf 855768600991481868) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 1135030260460388448) (lf 855774095462613028) (lf 26941055082509)) (node (lf 7896134315035445444742) (lf 8265123224305089069100) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805324288199) (lf 1144037459110920276) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 46731190542357) (lf 3309929) (lf 84671925567502) (lf 46731190542357)) (node (lf 797232803100295312) (lf 1026920777309929500) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 13893198023) (lf 9371927869829187059758) (lf 13893198023) (lf 13893198023)) (node (lf 7449927759) (lf 1022405085738827788) (lf 7449927759) (lf 7449927759))) (node (node (lf 33537319477261) (lf 918821194462494750) (lf 8117414150532183326740) (lf 33537319477261)) (node (lf 11511308765289750265880) (lf 6420241643651337650206) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 66526963769429) (lf 918836584202731578) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523800663) (lf 124805308432416) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1089541) (lf 3326229) (lf 1130524465500487742) (lf 1089541)) (node (lf 100617059377319) (lf 963883578881130574) (lf 972885281987035204) (lf 100617059377319)) (node (lf 516153) (lf 1144001175227400222) (lf 516153) (lf 516153)) (node (lf 105785658228184424395685918) (lf 9298194953222417596492) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 43432789811215) (lf 3293511) (lf 7969741114352389636108) (lf 43432789811215)) (node (lf 103915460010125) (lf 139647037456504) (lf 7010609521500759752752) (lf 103915460010125)) (node (lf 1646789) (lf 9371981911925203976236) (lf 1646789) (lf 1646789)) (node (lf 15638257893) (lf 9298167937122211463254) (lf 15638257893) (lf 15638257893))) (node (node (lf 118209782161559) (lf 3375481) (lf 6936804512115580141582) (lf 118209782161559)) (node (lf 12685041813) (lf 927853678659469340) (lf 12685041813) (lf 12685041813)) (node (lf 15101173961) (lf 9297996782744185028662) (lf 15101173961) (lf 15101173961)) (node (lf 1958065) (lf 1022398488803180558) (lf 1958065) (lf 1958065))) (node (node (lf 52231030448159) (lf 1134993976442454046) (lf 990876590483931158) (lf 52231030448159)) (node (lf 105015911276715) (lf 9297942726354516951070) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608357357961290) (lf 981886979388637242) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8120901689) (lf 127558583795816) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 1630343) (lf 3244321) (lf 124809066037336) (lf 1630343)) (node (lf 3288670245) (lf 125353251864660) (lf 7010555469509138186272) (lf 3288670245)) (node (lf 4765294659) (lf 9297978762848117375020) (lf 4765294659) (lf 4765294659)) (node (lf 15101272225) (lf 9298122896727891165262) (lf 15101272225) (lf 15101272225))) (node (node (lf 7600842271574581174406) (lf 3490133) (lf 846753702068322316) (lf 7600842271574581174406)) (node (lf 91277957943850287122169870) (lf 1144001175226662940) (lf 891813887597920312) (lf 91277957943850287122169870)) (node (lf 14698504387) (lf 7896044228741662457902) (lf 14698504387) (lf 14698504387)) (node (lf 1958125) (lf 9371954915616207143002) (lf 1958125) (lf 1958125))) (node (node (lf 3825410069) (lf 3441023) (lf 7969669061156398088212) (lf 3825410069)) (node (lf 31339772796967) (lf 119852807913500) (lf 31339772796967) (lf 31339772796967)) (node (lf 14698569875) (lf 9371873831031705026614) (lf 14698569875) (lf 14698569875)) (node (lf 2023669) (lf 1022399588717477908) (lf 2023669) (lf 2023669))) (node (node (lf 105014032031887) (lf 963865986695086126) (lf 6936804516513626652694) (lf 105014032031887)) (node (lf 8389107741) (lf 8264979101420431556638) (lf 8389107741) (lf 8389107741)) (node (lf 53332555816989) (lf 9298140900131284402234) (lf 53332555816989) (lf 53332555816989)) (node (lf 1139548161054703836) (lf 1022420480512458788) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1384593) (lf 3506477) (lf 8117234002149041668108) (lf 1384593)) (node (lf 1400875) (lf 1035945570965700694) (lf 8117423164328507850784) (lf 1400875)) (node (lf 918844288368394372) (lf 9371864818334892130348) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 134705812644037) (lf 981902372551442516) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 11879587985) (lf 3277151) (lf 8117234003248553295886) (lf 11879587985)) (node (lf 8781505959783715651750) (lf 927837185984806940) (lf 882809986878046270) (lf 8781505959783715651750)) (node (lf 14832738501) (lf 927837188803641390) (lf 14832738501) (lf 14832738501)) (node (lf 7315693613) (lf 1144037459111116896) (lf 7315693613) (lf 7315693613))) (node (node (lf 102815008776339) (lf 119855827861532) (lf 6936696429023057936404) (lf 102815008776339)) (node (lf 105015642841239) (lf 119854821228572) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038389123694614) (lf 9371927874227233570870) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007157) (lf 124804905746454) (lf 2007157) (lf 2007157))) (node (node (lf 87046200935750735069642768) (lf 1144014369836744758) (lf 972859989193064470) (lf 87046200935750735069642768)) (node (lf 8523341871) (lf 8043708244528061857822) (lf 8523341871) (lf 8523341871)) (node (lf 68725718491165) (lf 927853679062138956) (lf 68725718491165) (lf 68725718491165)) (node (lf 8523849825) (lf 124805710594086) (lf 8523849825) (lf 8523849825))))) (node (node (node (node (lf 1597573) (lf 3326217) (lf 101161714303032) (lf 1597573)) (node (lf 10773348921001831055364) (lf 963882479369502796) (lf 990888685380272176) (lf 10773348921001831055364)) (node (lf 140200551768223) (lf 981871588239163422) (lf 140200551768223) (lf 140200551768223)) (node (lf 69825498701855) (lf 9371909871923351961676) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 42334217805837) (lf 3473723) (lf 990876589812842508) (lf 42334217805837)) (node (lf 90673421238059478307651596) (lf 1035953267681312868) (lf 8117396146029278461990) (lf 90673421238059478307651596)) (node (lf 8486466157489704943750) (lf 9371927868729675431980) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805189808295) (lf 1135033558256894036) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10182981046451145187332) (lf 3457387) (lf 7010483402019495477262) (lf 10182981046451145187332)) (node (lf 1532083) (lf 1144014369366392860) (lf 1532083) (lf 1532083)) (node (lf 16040714383) (lf 9298185929530488422446) (lf 16040714383) (lf 16040714383)) (node (lf 7449731119) (lf 1022413881831981068) (lf 7449731119) (lf 7449731119))) (node (node (lf 51129237020685) (lf 86870478979102) (lf 855765299369590804) (lf 51129237020685)) (node (lf 1531963) (lf 774706002963824670) (lf 1531963) (lf 1531963)) (node (lf 103972048106303450790821912) (lf 8486421110491804434490) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 7986667575) (lf 124806382174256) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 565253) (lf 3277079) (lf 1022425980218163268) (lf 565253)) (node (lf 127005875298467) (lf 1026933973664432206) (lf 990910675612827736) (lf 127005875298467)) (node (lf 4094107697) (lf 7895990184446622285868) (lf 4094107697) (lf 4094107697)) (node (lf 53332690051105) (lf 9372081008709192351820) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 81605370651179753903570950) (lf 3440973) (lf 7010555458514021908492) (lf 81605370651179753903570950)) (node (lf 6936768500368374268044) (lf 1144052852877934716) (lf 8117414165925346115632) (lf 6936768500368374268044)) (node (lf 15638143177) (lf 6863008546213539004462) (lf 15638143177) (lf 15638143177)) (node (lf 15638241449) (lf 9298185951520720978006) (lf 15638241449) (lf 15638241449))) (node (node (lf 118209782210711) (lf 3187075) (lf 828740403070435342) (lf 118209782210711)) (node (lf 12416491669) (lf 1008918473160097820) (lf 12416491669) (lf 12416491669)) (node (lf 1679505) (lf 7896125297933001785398) (lf 1679505) (lf 1679505)) (node (lf 130857723297968) (lf 1022405085873045518) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 52231030431759) (lf 837764097751072812) (lf 6936696430122569564182) (lf 52231030431759)) (node (lf 9224227824150619963546) (lf 7896026205547059920926) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12765696389844703002698) (lf 1135009369000935482) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1040507) (lf 1022418281220735008) (lf 1040507) (lf 1040507)))) (node (node (node (lf 335897) (lf 3227941) (lf 127558583386206) (lf 335897)) (node (lf 7046832169) (lf 9060679764) (lf 8560081971703559094304) (lf 7046832169)) (node (lf 13624729795) (lf 7896044227642150830124) (lf 13624729795) (lf 13624729795)) (node (lf 1876195) (lf 9298140911126400680014) (lf 1876195) (lf 1876195))) (node (node (lf 2214731791) (lf 3178841) (lf 855760901323079692) (lf 2214731791)) (node (lf 97318524510351) (lf 927836086473162780) (lf 990893079400251448) (lf 97318524510351)) (node (lf 51132458639373) (lf 837765196256067630) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941675) (lf 9298194960918998990938) (lf 1941675) (lf 1941675))) (node (node (lf 5973155865) (lf 125353251864583) (lf 792718206745051156) (lf 5973155865)) (node (lf 34638307581975) (lf 8053751836) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972254741) (lf 1135007169977679926) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007219) (lf 1022408384810631188) (lf 2007219) (lf 2007219))) (node (node (lf 855771900802187414) (lf 1135002772669693998) (lf 8117396137233185439766) (lf 855771900802187414)) (node (lf 139100906021037) (lf 9297996769550045495326) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725718605901) (lf 9298167921729048674362) (lf 68725718605901) (lf 68725718605901)) (node (lf 9335178535360133824700) (lf 1022435873675477028) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1646761) (lf 3440943) (lf 5903633720499123699724) (lf 1646761)) (node (lf 11745468587) (lf 1135024762902249558) (lf 891800693458386976) (lf 11745468587)) (node (lf 1026932878649892996) (lf 981879282807242796) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003074085041039229092) (lf 1135024762163740756) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1543675923) (lf 3514795) (lf 6493929531958414721038) (lf 1543675923)) (node (lf 8781505959233624260750) (lf 1008901980485435420) (lf 990896377935134782) (lf 8781505959233624260750)) (node (lf 14832738445) (lf 981880382318870574) (lf 14832738445) (lf 14832738445)) (node (lf 1941733) (lf 9371981942711529554020) (lf 1941733) (lf 1941733))) (node (node (lf 120409073901723) (lf 8926461980) (lf 8117288049742616723476) (lf 120409073901723)) (node (lf 135801968320663) (lf 1035951066443415580) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415255) (lf 9371954895824997842998) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566565) (lf 1022408384944848918) (lf 8389566565) (lf 8389566565))) (node (node (lf 1008894837821472912) (lf 102263507550266) (lf 1044917583902130198) (lf 1008894837821472912)) (node (lf 69823216705591) (lf 9371873817837565493278) (lf 69823216705591) (lf 69823216705591)) (node (lf 139103322218701) (lf 927853681478058060) (lf 139103322218701) (lf 139103322218701)) (node (lf 1040481) (lf 1130506872374657072) (lf 1040481) (lf 1040481))))) (node (node (node (node (lf 1597575) (lf 3162383) (lf 1022424880169648188) (lf 1597575)) (node (lf 15369347237) (lf 1026932874152804428) (lf 101165405290552) (lf 15369347237)) (node (lf 1144019321196232862) (lf 9298167906335885885470) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 69825364451407) (lf 9298140910026889052236) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 112711552868493) (lf 3522881) (lf 6493974566855176880140) (lf 112711552868493)) (node (lf 103915460059301) (lf 1144039658134208519) (lf 855775194974240806) (lf 103915460059301)) (node (lf 7047028807) (lf 9298167914032467279916) (lf 7047028807) (lf 7047028807)) (node (lf 9076870067985174806694) (lf 1144052852273938516) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 47832447049751) (lf 3482023) (lf 8560009904213916385294) (lf 47832447049751)) (node (lf 12282388643) (lf 963872580610506780) (lf 12282388643) (lf 12282388643)) (node (lf 13893214409) (lf 1144009971320422446) (lf 13893214409) (lf 13893214409)) (node (lf 1958063) (lf 1022421578413490188) (lf 1958063) (lf 1958063))) (node (node (lf 10478164998020239958028) (lf 981871589245796382) (lf 720660612841209878) (lf 10478164998020239958028)) (node (lf 11585104751533025091626) (lf 774706005379743774) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 123709622509721) (lf 927843783457488954) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577781975) (lf 124807321698366) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1613957) (lf 3473693) (lf 1044959921273897028) (lf 1613957)) (node (lf 8486322021408760414342) (lf 1135020364721520718) (lf 6125057710773940551712) (lf 8486322021408760414342)) (node (lf 499761) (lf 783720901215895596) (lf 499761) (lf 499761)) (node (lf 6510321753) (lf 113257751412814) (lf 6510321753) (lf 6510321753))) (node (node (lf 96216999387275) (lf 3359055) (lf 7010591487311040937996) (lf 96216999387275)) (node (lf 8707709974640019669132) (lf 837756396002066460) (lf 8117423173124600873008) (lf 8707709974640019669132)) (node (lf 6107553867) (lf 8043600166933097791534) (lf 6107553867) (lf 6107553867)) (node (lf 893003) (lf 9371981935014948159574) (lf 893003) (lf 893003))) (node (node (lf 7896026205551489900678) (lf 3416479) (lf 8117423154432903200782) (lf 7896026205551489900678)) (node (lf 16443220133) (lf 1144026463994478620) (lf 16443220133) (lf 16443220133)) (node (lf 1728595) (lf 9298077847537477845046) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 1022418280012775438) (lf 974947) (lf 974947))) (node (node (lf 88521357615255) (lf 1026915281966759980) (lf 7969714098252183502870) (lf 88521357615255)) (node (lf 4094124077) (lf 819742001653530654) (lf 4094124077) (lf 4094124077)) (node (lf 1126020867820241050) (lf 8412679170193105797178) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2089211) (lf 1022425977802244128) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1253511) (lf 3211559) (lf 7969633027961332547596) (lf 1253511)) (node (lf 12416524455) (lf 139647037456468) (lf 8117396142730743578656) (lf 12416524455)) (node (lf 1613893) (lf 8486340038001930223660) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 9371954909019137376334) (lf 1876069) (lf 1876069))) (node (node (lf 3288604689) (lf 3293529) (lf 8560262104693537964044) (lf 3288604689)) (node (lf 131403519221903) (lf 1008900880973791260) (lf 8117450201319434911804) (lf 131403519221903)) (node (lf 12249124504285601153036) (lf 7896125293534955274286) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1958059) (lf 9372081016405773746266) (lf 1958059) (lf 1958059))) (node (node (lf 14563877015) (lf 95666571690012) (lf 882790199292624916) (lf 14563877015)) (node (lf 93696104730989123407757334) (lf 1008923970718318620) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726246480931749908) (lf 8486466144289054965814) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023603) (lf 1022421578950361108) (lf 2023603) (lf 2023603))) (node (node (lf 1318945) (lf 918834388467810358) (lf 846759199626461206) (lf 1318945)) (node (lf 4228341815) (lf 7896125284738862252062) (lf 4228341815) (lf 4228341815)) (node (lf 68725987057749) (lf 9298185936127558189114) (lf 68725987057749) (lf 68725987057749)) (node (lf 115457101795695841518534718) (lf 1022413883576811558) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10403029131) (lf 3244337) (lf 7969669056758351577100) (lf 10403029131)) (node (lf 11745452195) (lf 1008926172358901850) (lf 1044923081460269088) (lf 11745452195)) (node (lf 98531217785703672605851654) (lf 1144008871808499756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 1035947767908483156) (lf 1892455) (lf 1892455))) (node (node (lf 14161191059) (lf 3457381) (lf 7969669057857863204878) (lf 14161191059)) (node (lf 11215841098488869093392) (lf 1135002771930857500) (lf 990899676470018116) (lf 11215841098488869093392)) (node (lf 8707854107422429315212) (lf 1144009971320127534) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484325) (lf 1135033558257041510) (lf 16980484325) (lf 16980484325))) (node (node (lf 981871590588432522) (lf 139647037456412) (lf 7010510426915794632724) (lf 981871590588432522)) (node (lf 9076626847213796245654) (lf 1135032458745249820) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 9371972910223507357750) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072821) (lf 1022421579084578838) (lf 2072821) (lf 2072821))) (node (node (lf 123156108083344) (lf 981886982408585274) (lf 846764701211131936) (lf 123156108083344)) (node (lf 34638307647519) (lf 86869472346142) (lf 34638307647519) (lf 34638307647519)) (node (lf 1135030266232520908) (lf 981896874993287244) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 991329) (lf 1022435874480783408) (lf 991329) (lf 991329)))))) (node (node (node (node (node (lf 548875) (lf 3547567) (lf 1022420481854636088) (lf 548875)) (node (lf 11476967587) (lf 102263507845178) (lf 990879889287249952) (lf 11476967587)) (node (lf 140200551866551) (lf 8412679154799943008286) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825498701915) (lf 1135019264605585484) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 13624270987) (lf 3522871) (lf 792718206208180236) (lf 13624270987)) (node (lf 6862972516324592599178) (lf 1144034161180262490) (lf 7969822192339821985828) (lf 6862972516324592599178)) (node (lf 127007486173379) (lf 963864886311043116) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563297027211302) (lf 1035951066443415636) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 14161240211) (lf 3457383) (lf 855768601125699598) (lf 14161240211)) (node (lf 11879702673) (lf 963870381587218460) (lf 11879702673) (lf 11879702673)) (node (lf 12322920480632667160590) (lf 8486484154289517969454) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 15906480301) (lf 1022398488668962828) (lf 15906480301) (lf 15906480301))) (node (node (lf 18143888187405) (lf 837756401035460638) (lf 7969822183543728963604) (lf 18143888187405)) (node (lf 3825655833) (lf 138546787581980) (lf 3825655833) (lf 3825655833)) (node (lf 48934106603593) (lf 1144014369366933558) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121147479) (lf 124804636852246) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1597587) (lf 3178773) (lf 1022425979815510078) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 1144026464464650316) (lf 882809990904578110) (lf 88859811084653856798556166)) (node (lf 516157) (lf 9298194927933650157598) (lf 516157) (lf 516157)) (node (lf 69825364418591) (lf 9371954907919625748556) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 918828891648401540) (lf 3162439) (lf 8117288045344570212364) (lf 918828891648401540)) (node (lf 130304007577765) (lf 138547391594616) (lf 7969822198936891752496) (lf 130304007577765)) (node (lf 1646791) (lf 9371972904725949218860) (lf 1646791) (lf 1646791)) (node (lf 66527500738601) (lf 9371927891819419615318) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 118207768879251) (lf 3506547) (lf 7969786151448175050766) (lf 118207768879251)) (node (lf 12416606373) (lf 102262634922012) (lf 12416606373) (lf 12416606373)) (node (lf 1843407) (lf 8043618185729653817398) (lf 1843407) (lf 1843407)) (node (lf 17114718383) (lf 1022438071088152588) (lf 17114718383) (lf 17114718383))) (node (node (lf 52229017165847) (lf 1035914784774340638) (lf 882790199426842646) (lf 52229017165847)) (node (lf 103916399648939) (lf 7895990176750040891422) (lf 103916399648939) (lf 103916399648939)) (node (lf 1008925627905540248) (lf 9298086856935755857978) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121147481) (lf 138003474497628) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 1171591) (lf 3522847) (lf 990910671921840216) (lf 1171591)) (node (lf 3288670247) (lf 117656804573268) (lf 7969741125347505913888) (lf 3288670247)) (node (lf 401441) (lf 8264961094718503436332) (lf 401441) (lf 401441)) (node (lf 15101305049) (lf 8412679181188222074958) (lf 15101305049) (lf 15101305049))) (node (node (lf 6420178585566483398790) (lf 3375445) (lf 7305757406889440149516) (lf 6420178585566483398790)) (node (lf 34637904994319) (lf 981871586225405980) (lf 8117423177522647384120) (lf 34637904994319)) (node (lf 13893198019) (lf 7527109347266800336942) (lf 13893198019) (lf 13893198019)) (node (lf 811051) (lf 8486511200076538052698) (lf 811051) (lf 811051))) (node (node (lf 3825410071) (lf 3359103) (lf 1044913185855619086) (lf 3825410071)) (node (lf 1098981675118133396) (lf 1135020364117164060) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 14430134467) (lf 8265069186607118663734) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 1022438071222370318) (lf 811059) (lf 811059))) (node (node (lf 105014166282383) (lf 1144008872412823596) (lf 6936768487716607623190) (lf 105014166282383)) (node (lf 68723570860061) (lf 837756397747126302) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555817045) (lf 8265123232001670463546) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852565098911132447113276) (lf 1044959918857977888) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1384581) (lf 3391789) (lf 6789068428839538032652) (lf 1384581)) (node (lf 12416589993) (lf 1008923973335646294) (lf 846764697184600096) (lf 12416589993)) (node (lf 97926681115943860034904068) (lf 7896125292435443646508) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 107598678076773038304280612) (lf 1135020364117508174) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10805715085) (lf 3473755) (lf 6124985643284297842702) (lf 10805715085)) (node (lf 131403384938639) (lf 819750793317302300) (lf 7305793463174249873470) (lf 131403384938639)) (node (lf 13758980237) (lf 927837186387722286) (lf 13758980237) (lf 13758980237)) (node (lf 9224444023323630321834) (lf 9298194964217533874272) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14563942553) (lf 9060384796) (lf 1044919785878257684) (lf 14563942553)) (node (lf 135802505339063) (lf 1008926169741606940) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232641372183) (lf 8486484158687564480566) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859763) (lf 1130524462681915412) (lf 1859763) (lf 1859763))) (node (node (lf 2214830097) (lf 100064484589622) (lf 8117459187627968741398) (lf 2214830097)) (node (lf 4228309023) (lf 9371864810638310735902) (lf 4228309023) (lf 4228309023)) (node (lf 68725718556749) (lf 1135009369001230394) (lf 68725718556749) (lf 68725718556749)) (node (lf 140204511707326) (lf 1022425978204897318) (lf 140204511707326) (lf 140204511707326))))) (node (node (node (node (lf 1138821) (lf 3227913) (lf 972878681226281016) (lf 1138821)) (node (lf 1351717) (lf 1144016568860000314) (lf 990883187822133286) (lf 1351717)) (node (lf 105015642808479) (lf 9371909846634584522782) (lf 105015642808479) (lf 105015642808479)) (node (lf 53332690001951) (lf 8486466156383682871372) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1155085) (lf 3359035) (lf 882790198755753996) (lf 1155085)) (node (lf 33538393350157) (lf 1144037459580928096) (lf 6936768496512700645414) (lf 33538393350157)) (node (lf 8486430125394151096454) (lf 8412697176895033917484) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805324288167) (lf 125352379449428) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10182728842672787832836) (lf 3359083) (lf 6493974567954688507918) (lf 10182728842672787832836)) (node (lf 1466419) (lf 1035927976698888220) (lf 1466419) (lf 1466419)) (node (lf 13893197967) (lf 1008901982096457774) (lf 13893197967) (lf 13893197967)) (node (lf 7449927727) (lf 720652914447876108) (lf 7449927727) (lf 7449927727))) (node (node (lf 51129505521677) (lf 927828393583034398) (lf 846758100114833428) (lf 51129505521677)) (node (lf 12416639145) (lf 6715389548831227346974) (lf 12416639145) (lf 12416639145)) (node (lf 66526426865737) (lf 7896125300132025040954) (lf 66526426865737) (lf 66526426865737)) (node (lf 8523800631) (lf 137999447965728) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 106501) (lf 3162391) (lf 124807321206846) (lf 106501)) (node (lf 127005338443943) (lf 981897977390645326) (lf 990899680496549956) (lf 127005338443943)) (node (lf 4228259873) (lf 9372080983420424912926) (lf 4228259873) (lf 4228259873)) (node (lf 1843297) (lf 9371981929517390020684) (lf 1843297) (lf 1843297))) (node (node (lf 43433863553039) (lf 3342663) (lf 8117315066942334484492) (lf 43433863553039)) (node (lf 130304812884133) (lf 1144052852273938437) (lf 7231970450385677025328) (lf 130304812884133)) (node (lf 15638012101) (lf 1135001672419835948) (lf 15638012101) (lf 15638012101)) (node (lf 15638257865) (lf 9371954913417183887446) (lf 15638257865) (lf 15638257865))) (node (node (lf 100615985488019) (lf 3424633) (lf 7010591488410552565774) (lf 100615985488019)) (node (lf 12685090981) (lf 112155823800348) (lf 12685090981) (lf 12685090981)) (node (lf 1679561) (lf 9371783759039157452854) (lf 1679561) (lf 1679561)) (node (lf 1941737) (lf 1022399588314824718) (lf 1941737) (lf 1941737))) (node (node (lf 34636696838159) (lf 1134993976576671774) (lf 84672462438422) (lf 34636696838159)) (node (lf 105015911211163) (lf 9371729702649489375262) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696389844770185298) (lf 1008908577555513402) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 66527500640313) (lf 1022407286104293408) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 204817) (lf 3277089) (lf 1044959922616074328) (lf 204817)) (node (lf 3825541157) (lf 125353386082388) (lf 7969786161343779700768) (lf 3825541157)) (node (lf 13356277955) (lf 9371765739143089799212) (lf 13356277955) (lf 13356277955)) (node (lf 123709823844512) (lf 9371909873022863589454) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 7600842271574514024582) (lf 3424599) (lf 8560136003903971360780) (lf 7600842271574514024582)) (node (lf 91277957943849737030778894) (lf 783720896249823260) (lf 8117540271112959230008) (lf 91277957943849737030778894)) (node (lf 14698504331) (lf 8043618181331607306286) (lf 14698504331) (lf 14698504331)) (node (lf 1941731) (lf 8486529214475047567450) (lf 1941731) (lf 1941731))) (node (node (lf 5972893717) (lf 3473791) (lf 8117243013746342936596) (lf 5972893717)) (node (lf 34638441930791) (lf 123151745450012) (lf 34638441930791) (lf 34638441930791)) (node (lf 981902380672499858) (lf 963870381587464246) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056437) (lf 124804905730068) (lf 2056437) (lf 2056437))) (node (node (lf 105014031999119) (lf 981880385204600878) (lf 7010591492808599076886) (lf 105014031999119)) (node (lf 68723570745373) (lf 8412553054010376405022) (lf 68723570745373) (lf 68723570745373)) (node (lf 51133398294605) (lf 9371927876426256826426) (lf 51133398294605) (lf 51133398294605)) (node (lf 1139548161054703804) (lf 1022421580024102948) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1646737) (lf 3522861) (lf 666609716973174796) (lf 1646737)) (node (lf 3154485291) (lf 1035945571099918422) (lf 855771896439357472) (lf 3154485291)) (node (lf 8412634141899923931268) (lf 8412643133699505373228) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134705812644005) (lf 1008923970718318676) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1319057) (lf 3318163) (lf 693636815516778510) (lf 1319057)) (node (lf 8781442908838841073806) (lf 95663149137948) (lf 891817186132803646) (lf 8781442908838841073806)) (node (lf 15906480325) (lf 9298086850338686091310) (lf 15906480325) (lf 15906480325)) (node (lf 8389501005) (lf 9372081019704308629600) (lf 8389501005) (lf 8389501005))) (node (node (lf 120407194820755) (lf 125353251864604) (lf 7010483405318030360596) (lf 120407194820755)) (node (lf 105015642742935) (lf 1135026961187029020) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748119) (lf 8412724203990356328502) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389599349) (lf 137999045279766) (lf 8389599349) (lf 8389599349))) (node (node (lf 123705863954585) (lf 1144014369970962486) (lf 8560262110191096102934) (lf 123705863954585)) (node (lf 8523341855) (lf 8265069173412979130398) (lf 8523341855) (lf 8523341855)) (node (lf 123709890977997) (lf 7896134317226884448332) (lf 123709890977997) (lf 123709890977997)) (node (lf 1040509) (lf 1044959919260631078) (lf 1040509) (lf 1040509))))) (node (node (node (node (lf 1138823) (lf 3195149) (lf 124806918553656) (lf 1138823)) (node (lf 11611185315) (lf 963882479503720524) (lf 96767358779440) (lf 11611185315)) (node (lf 860289795624386718) (lf 9298140884738121613342) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 52232909938767) (lf 8265123241897275113548) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 80999653353768227677749252) (lf 3506491) (lf 84671791349772) (lf 80999653353768227677749252)) (node (lf 90673421238057828838834188) (lf 125353252028516) (lf 7305757421183091310630) (lf 90673421238057828838834188)) (node (lf 1646665) (lf 8412724198492798189612) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394310) (lf 1144040757645852756) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10268876947) (lf 3506539) (lf 7969714093854136991758) (lf 10268876947)) (node (lf 1466531) (lf 918836583665713180) (lf 1466531) (lf 1466531)) (node (lf 113813078204559) (lf 1035923579860729902) (lf 113813078204559) (lf 113813078204559)) (node (lf 1958119) (lf 828739303894351884) (lf 1958119) (lf 1958119))) (node (node (lf 51131384569877) (lf 963857190602063902) (lf 7969876226739257507860) (lf 51131384569877)) (node (lf 34638576115755) (lf 8043555122140730982430) (lf 34638576115755) (lf 34638576115755)) (node (lf 103972048137830297584074776) (lf 918836586618650682) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114783975) (lf 124806919045176) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1155205) (lf 3293463) (lf 1022435875822960708) (lf 1155205)) (node (lf 127005875364007) (lf 1035941172919189582) (lf 118757591335000) (lf 127005875364007)) (node (lf 4094107681) (lf 8043564137036567134252) (lf 4094107681) (lf 4094107681)) (node (lf 6510338137) (lf 963883575726997582) (lf 6510338137) (lf 6510338137))) (node (node (lf 81605370723237347941498886) (lf 3457357) (lf 7969786150348663422988) (lf 81605370723237347941498886)) (node (lf 8707709976289488486564) (lf 774706000279355420) (lf 846773493277622320) (lf 8707709976289488486564)) (node (lf 1663051) (lf 7600878309163263246382) (lf 1663051) (lf 1663051)) (node (lf 1049465172316979368) (lf 9371972927815693402198) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 6715326495144419672198) (lf 3219847) (lf 7969840194643703595022) (lf 6715326495144419672198)) (node (lf 16443187365) (lf 1035940071326973980) (lf 16443187365) (lf 16443187365)) (node (lf 1843401) (lf 8043699250522946633782) (lf 1843401) (lf 1843401)) (node (lf 958563) (lf 1022407284896333838) (lf 958563) (lf 958563))) (node (node (lf 10551960982613844549654) (lf 963864887183458348) (lf 7010483406417541988374) (lf 10551960982613844549654)) (node (lf 9224218816401005428890) (lf 8043600158137004769310) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 121510733439131) (lf 1144016568389894202) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007707) (lf 1022420480244023328) (lf 1007707) (lf 1007707)))) (node (node (node (lf 598057) (lf 3260709) (lf 5460875833932270125068) (lf 598057)) (node (lf 7046897705) (lf 138547391594580) (lf 6936804522011184791584) (lf 7046897705)) (node (lf 14161600707) (lf 8043618180232095678508) (lf 14161600707) (lf 14161600707)) (node (lf 1892579) (lf 9371927887421373104206) (lf 1892579) (lf 1892579))) (node (node (lf 3288473615) (lf 3211609) (lf 7305793435686459179020) (lf 3288473615)) (node (lf 105015240155303) (lf 94563637493788) (lf 1044936275599802424) (lf 105015240155303)) (node (lf 12249124504285601153092) (lf 9297996778346138517550) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1958115) (lf 9371981937213971415130) (lf 1958115) (lf 1958115))) (node (node (lf 10268893333) (lf 86870478536732) (lf 828747003764080660) (lf 10268893333)) (node (lf 93696104730989123407855654) (lf 138546787287068) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51132995510293) (lf 1144014369366638646) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056439) (lf 1022413882368851988) (lf 2056439) (lf 2056439))) (node (node (lf 855771900802187406) (lf 1144009971790233646) (lf 828744801116946454) (lf 855771900802187406)) (node (lf 16980091053) (lf 9371783745845017919518) (lf 16980091053) (lf 16980091053)) (node (lf 51133398229021) (lf 9371954898024021098554) (lf 51133398229021) (lf 51133398229021)) (node (lf 2089087) (lf 1022438072698765348) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7379454317793767374980) (lf 3457327) (lf 6493929530858903093260) (lf 7379454317793767374980)) (node (lf 11611234467) (lf 1144031962022789206) (lf 8117540257918819696672) (lf 11611234467)) (node (lf 1630279) (lf 1008900880974118956) (lf 1630279) (lf 1630279)) (node (lf 8707908163813707907236) (lf 1144031961552699476) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 10134659219) (lf 3375461) (lf 6789077437138304417806) (lf 10134659219)) (node (lf 1450033) (lf 1026916379263352860) (lf 1044939574134685758) (lf 1450033)) (node (lf 15906480269) (lf 1008901980485746734) (lf 15906480269) (lf 15906480269)) (node (lf 2072813) (lf 1135032458745413732) (lf 2072813) (lf 2072813))) (node (node (lf 120409073868947) (lf 9060679708) (lf 720657310548230164) (lf 120409073868947)) (node (lf 7010591510958326464662) (lf 123153356161052) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108004270019068102) (lf 8486529194683838267446) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8389566549) (lf 1022413882503069718) (lf 8389566549) (lf 8389566549))) (node (node (lf 123156108132504) (lf 102263641767994) (lf 747685509408800800) (lf 123156108132504)) (node (lf 34638576082975) (lf 963857187447930910) (lf 34638576082975) (lf 34638576082975)) (node (lf 1135030266232520908) (lf 9298086866831360507980) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8389599329) (lf 1022421580829409328) (lf 8389599329) (lf 8389599329))))) (node (node (node (node (lf 1204363) (lf 3211535) (lf 972880880249536572) (lf 1204363)) (node (lf 8412490009117514285188) (lf 1035940073541779532) (lf 855787293628678204) (lf 8412490009117514285188)) (node (lf 1144019320927797406) (lf 9371954882630858309662) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 52232909873183) (lf 9371927886321861476428) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 774698310208405636) (lf 3547567) (lf 6789122472035066576908) (lf 774698310208405636)) (node (lf 95119232770189) (lf 1144039658738401380) (lf 891803991993270310) (lf 95119232770189)) (node (lf 5973286981) (lf 9371954890327439704108) (lf 5973286981) (lf 5973286981)) (node (lf 1908841) (lf 8265123247394833252438) (lf 1908841) (lf 1908841))) (node (node (lf 84022336846697872777953286) (lf 3359091) (lf 8117306060842591354894) (lf 84022336846697872777953286)) (node (lf 12282388627) (lf 981886979388424220) (lf 12282388627) (lf 12282388627)) (node (lf 15101190349) (lf 9372080992216517935150) (lf 15101190349) (lf 15101190349)) (node (lf 17114718439) (lf 1022424876948422668) (lf 17114718439) (lf 17114718439))) (node (node (lf 10478164998020038557708) (lf 1008893186875850782) (lf 792718206879268886) (lf 10478164998020038557708)) (node (lf 11585104750433446281258) (lf 9297933719155262193694) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 123159866687688) (lf 8043708259921224646714) (lf 123159866687688) (lf 123159866687688)) (node (lf 16577781943) (lf 138001461231678) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 122887) (lf 3490077) (lf 1022435875957178438) (lf 122887)) (node (lf 8486322024707362447494) (lf 1135020364855738446) (lf 6493992592248802672672) (lf 8486322024707362447494)) (node (lf 499745) (lf 9297942734051098345516) (lf 499745) (lf 499745)) (node (lf 53332555800609) (lf 1135020364117213262) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 96217938911371) (lf 3408207) (lf 7231952416195958210572) (lf 96217938911371)) (node (lf 8707709976289488437388) (lf 918821190502694940) (lf 855780692532379696) (lf 8707709976289488437388)) (node (lf 13893214411) (lf 8264961095818015064110) (lf 13893214411) (lf 13893214411)) (node (lf 892971) (lf 1135024762164019286) (lf 892971) (lf 892971))) (node (node (lf 7896026205551422750854) (lf 3441021) (lf 855762000834707470) (lf 7896026205551422750854)) (node (lf 846777896962130068) (lf 113255335444508) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 5839167571) (lf 9371864823832450269238) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 1022421578547707918) (lf 974931) (lf 974931))) (node (node (lf 88521357615247) (lf 94566926450732) (lf 8117288050842128351254) (lf 88521357615247)) (node (lf 4094124061) (lf 9297978755151535980574) (lf 4094124061) (lf 4094124061)) (node (lf 1126020867820175514) (lf 8486466146488078221370) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2056411) (lf 1022435873407041568) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1384583) (lf 3227943) (lf 8117206980551277395980) (lf 1384583)) (node (lf 15637749927) (lf 981902375437156438) (lf 828750298675085344) (lf 15637749927)) (node (lf 46734412161093) (lf 837764096744439852) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139018789) (lf 8486529207877977800782) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9731956877) (lf 3342681) (lf 990868890144440332) (lf 9731956877)) (node (lf 105015105904807) (lf 1035922479140667420) (lf 7969885255928744820796) (lf 105015105904807)) (node (lf 100344827939107644646129676) (lf 8043699246124900122670) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859787) (lf 1026943868396666976) (lf 1859787) (lf 1859787))) (node (node (lf 10805780629) (lf 100064618266652) (lf 891797398547382292) (lf 10805780629)) (node (lf 93696104730988573316399126) (lf 1035945568885194780) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1761367) (lf 963870383869182006) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 1022424877485293588) (lf 2056419) (lf 2056419))) (node (node (lf 2214846493) (lf 100064484294710) (lf 8117423158830949711894) (lf 2214846493)) (node (lf 4228341807) (lf 8043699237328807100446) (lf 4228341807) (lf 4228341807)) (node (lf 53332555767837) (lf 9371972912422530613306) (lf 53332555767837) (lf 53332555767837)) (node (lf 140204310388927) (lf 1022418281623388198) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 11476770955) (lf 3309873) (lf 8117243009348296425484) (lf 11476770955)) (node (lf 12550791339) (lf 1026940570734198874) (lf 8117315080136474017828) (lf 12550791339)) (node (lf 98531217821732469624815622) (lf 8043744281021662281772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273252903) (lf 119854821228628) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403111059) (lf 3506533) (lf 8117243010447808053262) (lf 10403111059)) (node (lf 97318524526761) (lf 1144009971319816220) (lf 8117540278809540624454) (lf 97318524526761)) (node (lf 1695823) (lf 8043744282121173909550) (lf 1695823) (lf 1695823)) (node (lf 15906676941) (lf 1144040757646000230) (lf 15906676941) (lf 15906676941))) (node (node (lf 981886983952621714) (lf 774706006386376734) (lf 6936768486617095995412) (lf 981886983952621714)) (node (lf 9076653869361651826838) (lf 1144039658134208540) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108004270018969750) (lf 1035927977907241014) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2007269) (lf 1022424877619511318) (lf 2007269) (lf 2007269))) (node (node (lf 1335331) (lf 1008908580172857402) (lf 855771900465889312) (lf 1335331)) (node (lf 69823216672799) (lf 1134993975838146590) (lf 69823216672799) (lf 69823216672799)) (node (lf 138553297944780) (lf 1008918473160163404) (lf 138553297944780) (lf 138553297944780)) (node (lf 3293443) (lf 1022438073504071728) (lf 3293443) (lf 3293443)))))))
set_option maxRecDepth 524288 in
private def p35986 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x511e0f694471065518e2cc811111af235c414c937105151863f787fb1521166624f8598a8bf172ca2f4e179cf2179c70b545f8baa17446ff545d81ea0482a2dd45b0c0618143038e4ea8b7516c72e86171d5d516e30c861d1c89516672886231d3d515e753860b1cad515630686111c85514ea2994551c4a173c74554558b8e172470354539d9638742ed8e80a8a3057409b544f8922146aa26c53900ed512e4988882924724c4491874a91b324ac46c481d926a2072a24c8d9288f24ac4265431a88e50c475254478c32188c72a544587c60fa46964817926e205aa21c13506f951060b380ed00ed50fe0778076a87b11742ac543b8c321874723543990a62032a1bd32311010d2602c834911b550d602382f490ab24ac42a4a9f95362a7c03b543381ca01da474c16900ed06063c686190a8616bc47488f5112e25441ce86c30fb905fe0c0801f02fd50c630e8e4ca85f09c41e2839ca85b0c0ca15c71d05e150a61ce94230b69509e1268212a84b1edc18883a10b5e508e44c889f11d550863de87970e3e1f8aa03c795280d507e07681fa919f24c4467541d91ea2312a0dc0f100ed4d4e3dc85d726a5506644f8898a82f2214483c91d120d4e8e36593a311294e7e3dc83f5273d505617c82cca8274cfc49c531b8f724c6a9a8c7b907c2503c1cd86c926a150462a186030b59503e1f09318a81b4f0437348bd929222f29d4c6532751502e07180c8a8131b7c3b285c0a80f04741af540588f21a02a01c6f70f9d50062f186f327794ffe0c5915aa7fb025423084dea62b12bc03b530f8f824c3c1db931506420c8c9e553fb86920162987c7c10dca0a0c142930e911b23bc44653f98a8615aa9fbc7c108161f9a9fac6910d6d245648a86ca8fa317c43e887530b754f1e38c87e092771f043b4832106464f1c2e14801900224ea9f9c31b27614fc613f86e6a7df4f1437353ed8f8209fc205872727d70ec43ae87e891c3252447053e980de01cc0fa53e7891607e29f2c0b122354f8e38d937ca7c303fc09f53df8e321f9a9d0c7c106364e829edc7c1063610141d945a38f824f6a2cfc59f00e6168a9eec7c1081a1fa29edc40d0fcd4ebe3e093ae8aff1e8409a83808af315fc3ad8578a7b3132c263802a8d0f194c34353d78cae1c84245879d0d394f5625f93b8a7a71e643f053d188221f8a487c6570cb608ea404c809121e1b2a488c6cb0596244449e8872a79f1f1c36589391292243a402c80511d14f3649e88e2a797133c9e353c9811605dc9e3c4cd00554f1626284c100554cf699e88e2a787009c0be445981161164083802aa783196432d802aa77f250445bc91d116d4ef625c809509b94eee0b6817100554ee6383937ca76f15042e785aca76b09fc17853b38caa1c049be53b18f4204d41bd53af82ea4c7a43cc7690b01201e4038878a74f1ed49d353ad886a0d5a482c93112094eae13982caa63b4c7436553a988f21a1a9d3c26f07da0be43ee939105954e9636588e72747247448a53a1880a0ec2992d3250fb94e7e1888398a73b09cc18883a0a73715143d081350b014e662d684dd11c2252445853978c9207629cac5450b014e4e4708949127121de48e8876a72321dc48e894ea71f08e4391823c9023012c11c872326b90d2648d8810867f0cfc3aa8348a71b03b40fe409f806e0aa404f538b905224dc42553898a8a16f207dc0fd01f61daa9c3c3150761498638e80a7013e1be404082810dcd4956189837a83f31e7c0fc425584aa492412b925484ab094c12a9260a70b00e40b08076a7071a44255936c8d27195c34986e6a703081410f537f86860cfc3bf82650d6d0b7e16f83af04120a1a9bec7c104f21b9a9bdc169096a4dd29bcc4bf0dcd48f6123824d24794dde01b82b109ee028a9b6c04b26d94dd6025825d00ed4dce20b872708354dc613a870726df130c373536d847a00a4248536b82ca07ca9b4c04d095601da9b3c6570f7a1e5c3b55365a6c2028438382b6a6c70e940bd5361806e027a429c93710a54d7612c935ca6bf05940fd535d8096081411e535b85ae4d66025825b047d229e49a88a68a5b14b403b4891912224f442153578f66223c2d8839b11c21cec40489390f8d223e3d9888f112e2024402893911d216bc2d887390d7a1f1a9aac3f7016206e29a9c39f26a31d242d9534f8f761bf43bd87cea69b1ed43c783ff0fb94d2e2598076a6931ae43e389391012223c48f83990d8e1d2a35cc6b90d7e1d2c1cc9329924624c444948698f7e4ca2401c5e908c21de404a86510cd223ec4018869116a0a5c36484dea68f01ac2d0534591721b2c4028916a6871ca428d534182de05cc01553218a8a1efc99085c3099a123a99fc949111d4cf6400894aa67704d40ed530da61a170a14bc6f3052d4c96992839ca67304d42bd5337862a0d1a99ac1d505b6074a339c6550ce54cce419892b10414cc63d0876aa65f1ed41fd83c304e20e7244ec80711394cb608e81b6a6571efc2a29329899216ea993c7bf26414c964a59323927a224214bc095052d4c86264931f8a8a170a98ec93d12214c6e188839ea6331edc1ce49479292251a98bc80512a14c562e08769076d4c4e1e49311812a0672987c5c1261b152c2a6802a83f3195c39182370d3907de0fb806b03f14c2e3cd87e8a613182c25c84790a094c1e13982711879) (ReplayFast.packedGroup 6 0x15a2a0ac0e301995046137890ca80b1c943f053eb81525052489c4bb12254f463dc9428a7331edc9cc53498f664d229dbc04729a14e9e00b944ea6a712ec9a9536587e650920c0c7b90301498601b9260a61b1efc98646bb806e4d9235cc6bb0d714e763c894048fa31efc3e853398f7a4faa990c713274d4c26026932090071bcc40149498e1a4c2249ec7b5295524de3d093388fc71ef43f149358f7a4f42498c18b294924be3e0947692570624a42492980825172493c04b28d124963da9488923f1ee4a17491d8f6e504248dc033284d24561f8939c92271edc9db490180fa4d8a342c6530d090e763dc839c8ccb1944332410f8062043a340c6530d0108560198214842700cc1094463806a118a232c03508c9025e0178096813300bc04c41238082048a090c041024104960208124823f010408f41138062044a059c03f016502de01f80b6816b00fc05a40b9807e02e2113c043044d08a60218228844b010c112411580620452233c03508cd08ae021822a822300c4088447d808a11f223fc04508fd11ee022847a8903011424046838ca61a0a433c93d10cd22ce49e88b291f324f447c48f59292244a455c9491201228e48d88a290c3246c43048579236215a40dc91b1035208e48d8822913f246c455485f9256217a419c92b1065221e44f888690df227c4374847913e211a420c89f1081233647a88cc917323d445c484591ea211241fc8f5107d243648e891491f724c449748c992622322478c93111f5226e44d88f0914b226c45248df9136237a457c89b115d23be477890c90ff23bc43f486391de218a42cc8ef10b1228649b88a090b724d442d474b92521d2a48cc9270e95245e492874a9227247c3a546cb92321b2a40ac9170d95204e48986ca80b3205402c480d90260162405c80d00b11ffe4058058801b1ffc00654d388c21bac3bc84df011e0af41078668a64b0fe438987b504e64c9244cc899113e254c3ee48e38c420fec1cd87490f6a0e7436487410d861f744a5893d11c616d21ccc7b907310e863dc83a087371ee41cd439f8f720e7a3e3c7b30f8d1f763da87dc8b631edc2d845b58f6e16d22d6c7b70b5916be3db85ae8b671edc2d946678ca2199a334c6510cd152f602694bca97f0134a5f54bb808e52eaa28c04928a1502e023940aa8e3195ca38542d84ea50b29efc7bd27bd500e3dd9402a78f1ef49e353f78e4e4fda9e9c7bd27a5204612c8810a71f012c9c7409f81d2027a9f0c04927c14c7e3df931ea7131efc9c453878f824e1a9c0c25927010b7e04482dea707097c9c1537781d64dda11cc04b047108ee025823a847b012c11e424180960902248c04d092112560268494891f0134247448d809a1232249c04d09251f963de87e48fcf1ef43f347e98f7a1fa2985c7bd261508fe025823e843f00ec10f45bf8f7e16fa2dec7bf0b790ee63e083b88b871efc2e145bb8f7e16ea2e0c7bf0b81029601b80a4814300dc050420d8cb6083222dc65908b5046601c81188197011c06540cf808e033a34ec6570d3904e602481388277012409d413f809204fa09ec0490279033602380cc818f011c06340c9808e0322051c0370145029e01b80a6826f012409b46758caa19d233cc6550cf11a6e32b869a8d33195c34c46978cae1a5a237c03d08dd11b601e846c88e700f42394471807a11c223ac03d08e90ec63e083b087671f041d943b58f820ed21dbc7c1076d19de32a86768cf7195433d47d58f761f523e9c7bb0fa51f3e3dd87ce8f9b1eec3e654c1808e5302a57c7b3295d51f637d947ca8131efca04490f8096243a3f0c7bd0fc153460638085299f021c37354cd8922196422b876aa9971dac08494c4a9931b8414282830ed6531e2a385490055531637094c4a8c7053c01a9462a98b1b7c04693c0a9874a3c9518353238d4c5e98b92570886492a98bc445088e4a8a462c7b50e2214243ee931711895306072850f297552fe28694bd88aa123aa5dc087019152e613f840305e152de023804b05dd52d6a5a86230c523032a5acbf32967189c72654b1863610142bf54af8f6e1ed476e54ad809a15e2a55c70f0f161f72779c6510ca63bcaa54c443088e497aa53d4a70c22183472654a79cb6188c756544f8046132ca275193a1a6464c0c3926ca93b059c0fe4e1da93a2cec70385d31c3952960c39094a337466c0c5818f20dd466e8cd818721bd45be851916f032a49b2a51c04900960e02a50c5e908c248baa4fc017003205f2a4ed49d0bd2175c740549d96ae173c5b7549ba936077c0f28b78a93730740f48acaa93317ac52d54978fda267aa4ac6530e1e1e4c111868291070474449893111060d62a49c69f05ee1cd2435c91d10d5524638d8734a91f09cc98d548d85361b9aa45c7170e691f8e20387e2a913150c30c85ae918724744615487a3fa52160c3908aa8c71554a3154839eba3c740c38fb8a903192c0fe547f84e20ef498d547d806e00ec1818275057151be17c946ea8f721dc44a5329a6521d2a438c94910e151e61228feea8ef0b5416d83b8a8eb018c033830c8fc71c643f15473806e00ec39a86dd057151c638b8698a8df09bc16548fd923a23f2407c92b101e0162a1cc0592872084aa36c8fb126224faa35c15b00ed51a616b823a905f24d44175467920e239aa32c7ef1c11248649e89210e95)) (q (ReplayFast.packedGroup 6 0xd02b4bc315266e0d040b08118ad2b059c07781faaaf31c04abc55a18f825682b49c0ef03eb19340fa4127804a007c0939602ad2303ecb40568f82765a3608181010ed55a2e03d80df26c20284b1180c7097e1ca4b2d56898e460bb2b43c0e1037e07cab42c55509f703d408944eb89f613ac373568386420a0c1db48a58932113408888a508c55a060af8118a6f319fc113466b88e211b437f937889df12bc28786e70cd613bc237567f8d1a15c4248567d81b200bc02080f5101620a4b3c567b8e5e1cac3735679830e0442b3bc4b50d6e19ec37a86b6aceb1dfc33d5673915e20e2b38c555089a118ab37c3ed07be0f94697566d80e2169ab35c0752cd301cc1c95667823e0024112566582ca07f2b31c4ab092559860e087e4acbf1c9c20a87e6acbb59742c6858b18e5597663d8585190d596e38395a8914b2294416565982ce169ab2bc0e72939595624e880eaca71e6c3f248798f4204d443c857eaca31e7c39182370d31593e36986e5056d593638287d286ff139c27b86e686ef0dfc3ae8376ac97053c07a85650245592602780510f5e0e32b23ca2b0c3a2922b22c5130195590e4838916ac8304143b5563f821e000c04b563d81f20462b1dc5390b5158e632385a8ac6f19c4238563589da11b2476c82311d958ce03e80a0ac631ab4247562f821e5794090562d821e20ac40d88570132001410a40b780f202dab15c4f5014158a692c84432499589e18b802aac4b19b4238562380f6037c06456218ece1d641be561f80fe587607580a0ac3713242e1561984c6087a98ac03d2629585e20c80c50835585662c83cb1ba924b63c487871ac123d647a892cac270c449a4561182c20d1ab07d03f1fd219fc827560d86ca04f2b05c80d0d5723bc35556099dda1a84771560786ca056c1c95605ac0a32bc1e08c5eac0b0f2c1de8de6ac07531c2bd56018eba57fe3b4857aabfb042401542cd84e60b32afdc201042557e6152821eabef0b6c071830c85af0d8c16b9558abeb11dc2b655f38f820c6c99855f184f20ed2af7c0b120b1573e18d95ceabdb039c05355eb82b204f2af4c0e10199579e08795e5905220c2af1c0df014d578620095df8e261f72aeec77d07a60c543e786d5076d576e12893faabb31ddcac255d7879e53d63bb94f4abab0c6c20395bb2b79574e37595a4aba30efc47155cf8806573613f83b8ab9712ec26f55c991c220ea1eac70507aa1f3aae3c43706b1571611b8380ab8703fc09c55c187d609bcab655bf84e6503aadec79b080e1fa2addc6dd077156e613993d0ab6f1c843ce848b0d2d56d636483a0ab671d043ee55558efa1f3a99cd55526721f3a49ac79b0e4e24d2ad8c6bf0f8d56be13a82baab5b09d417855ab8efe1daaad4c2750dcd569e2a085aeab4b118433455a3843a0d1aad0c31529924e1aacfc3a90ed5567699e85b0ab374f643735599910e1d2aacbc0b109720b3cacac8070d9553ee3bf94faab2753241db55538fca1f9c3ae9552ab231e743b5558f8efe19caac6c69f2929562e1ed87e4ab1301ec01555878e224d32ac2c6ef0f8d560e2c48558ab031bbca7b557f823a11e42b6557d82ae04daabdc315076d55e610e8674aaef088c16555758f3a1a62ab9c7932ae3088ca4a9417a82e0d5aab7c3150765504638a9410aadb02c438a82ccaad701d403885a8aad3088434e5567a84616c2ab2c11d27f154663639518aac712f405887150a115586188839aaabf223c1cd555d82ba04f2aadc6ff043d556612e823eaaaf1a7c33a53398d9a1b5499c55558e9a1d543f495538dba0ec2a06c17902ee0ebca06555182ca0e4a980c565260147b618a8342a28747b40d19142aa9f0abc373554d82b204daa8fc53f2a3d552e10e87010cf555261e987d4aa8f0ef4aa2c2710739550e29f8558aa830e9420d553f862a1daaa9ec3b704fe107aa9dc085019d54e613c9386aa6f01fc9b05535842e0adaa52c4c3294954ce41f819caa63114c236552f8f2e1c7c3f0552d91fa1992988c1df262154ae227848caa531bac2c287790a7e176c230855909ae22dc46555278ee2150c2c49516a9df17d4a7740bd850202f4178552584be08e2a91c3bb0f9d54869e685ac80b3118c4528058aa3f16242b4551d8dfa1dec3e6551b915624b2235c6ff08d619caa8cc805123153c637e94f0aa2f1184a3455158106031a9e7c4b9279d544e07f951182b604daa87c80d10c60892a86c2f105e609f411e550b8ad2542646788e4aa0f09fc1d8550587f622644715503a406159490255018106033aa7fc5f1265553f635094298dd650a296bc7ad0f524b5a982d30525a151a62e79469122553ee10e8340a9f3252c9e68912a9ef4e4c3e354f58de21f1aa79c123105e1ffaa78c77b0ce553be38187cca9db020ca0554eb81060322a74c6d30f99247607f817a8b93172425d891ca9cf1c9c9e954e58e4e1f9aa71c6650ab2233447f54e18bf21f32a6fc7030be61f32a6dc27329b5537626485f10b75536e1e387c728260e72a6cc0e50199535e46188e6a9ab1c0c3e754d18e4a4f4a982c7ab260952ae2a185d5097616b2a52c5ef0b75522636d87e0a79f1ecc13983c7279d52162a09477897a16b2a34c55911922392a2ec0ff026d513e2bc85770a9204daa17c5450b7550a62308664a84f1ba43e3542584e60e82460c8c1119e) (q (ReplayFast.packedGroup 6 0x4ae4be792b32fae4ac42b28123106220a419a917f2d0a5f66b1b92aeafaf12ac24857d59fe63fd419397d3820e4842be8c4f901415f3e0b484b50b495f3609197cb8ac64adabe4c019002212b4a1f57c780320044a1f57abaf564492be2c0e726c15f0e25986b6af83032489257bf847a4a3abdec1a32f77471cbdcc0ff24215ede2aa97b588da4ababd9c3132b555ec622784a508d95d8e0a581a72ec55d9e1358076ae8b050cbb39744ab8706f4ae157af80f25eb606980b4af570b9495657a98dea1cd2bd3d68d02715e961b683730ed55e8e7f98ff50342068cb459124aec703d4bb157a181ea01b40898827105e5d141a58393262d5e7e03d80df01415e7627880a0af3711342b3847aaf3303dc0e7813886c30d9c1b0876a936726cc4d88076af2f1c943f35795800e0262bc9c249048a4a8c19a9282af2303e4bb85655808a5952bc7c011003201dabc6c00f002e01dabc5c0fb02310c9e19b83270ed558fe40b963eaf1301ac03785a8af0f13e42364059808a113402c578584d61ada040c1a72e2501fe03f80810dcd58de2579636ae8700c4ba1447d889a19fc23e5783839a5452bc0c15d2b852b065608ac70c3a2b32bbfc0df26c15df601b80e700ed5dee28796f58a2a1b9a450c499089a11ec23188a11151593639287e8a8bf0f5cb26545388a611ca70bd45f28a6385c2ee85e11bf9517ea2f94529c3b1c94b7a87e68a33387428c977b0bd6179c599577b8a322d342f68dfc8a3317642e885d5165d145e28b85190dcd5de616a82dd0dcd5dde2b28120a89318fc0c5855303da51242c9577590c608a2aedc0330292010425195daaee703fca28577182c604629a3c06f268d5dbe11d976d8042031abb5c24504020852bb4c26b04c619d2bb3d5e502215d9604282d501955d8e0c5938b83da4e2c088534b81e24d2abb0c035093e4fea495c92b20c15d7e38287512ebb0f5c3e7575baea210ac80d5759856e0af407480a0aeaf15947c448f991f2240abaac42f084a3fcaba9d7531fe611048035753886e10ec7f85751886e1094804574fa09e18e482a574d81064f02ba5c04900965882ba4cf51029e3efaba3c1432e8b03d408f57398eb21d9c0e381c3070151e6b9c94791fb53d8e0a9814b1ec55d0e9fd882b02215d0606f807b018d5cfe803818d1e315cf60b185a8ae77055c07b8118ac2358441c9573984a2092c7e45737806a00cc7e85439840250e2b9acf9903123d3ab1fc8292c7d5cb601880351ebd3c6eb968f1b030e3d6ab96c1892e595cce1b195acae63005c02d80a0ae5f01ec065572d831a3c1ab95c83502415ca64868895073d5c9e45b84dc86930d242cc57258aaa3da2b91c64b0f995c860ac971f838a07ca7aecf5d0aaa4092b8ec39b03365c6e41f88969c03381470186a11c015c66256895cae2f007c05057158cbe3eeab89c14502415c464518834ae1f01140208f80ae1b1d643b2857aae175c2c3d487ab20215c2e80c87ad209d5c2636485b2a9c71bac23094e292bb195432c847091df23bc406495b92b6257403b5707861209ac39a570586a63dc2b76c0392dd95c0e3ac87670cae196c1bd837d081e08eab80c06300ca07f2802d01908824012b7fcfcb0cbe402ab7ec1871ed55bee3118beeadf305cc0b793c0adef18a472254598fae516ca2c5043a0863ed42218fb2a08711142238ff09f0f410c82685651f0d5bd60e6851aade70c0c39a56f188c211e481a56ef9f5a414c0c5818f1ed63cacb76c0f900fa4f02b75c7510f995ba6475941907355b9e25e85b0adcb12d40ae85a8adc70f746b883db07be0f8c6878eed0e4e4c2ab70c725261555e63bf9578a7eb12ac9fa56df8d9a1b5417856dd82ba15cc09d56db82ba15cc25485a4a7eb097c9fa56d99146236ab6bc69504795b5612e823cada703a49b055258d3a549434b56d18cf6099433956cf8e0e0af2b66c0e12a295b2e398872d0dcd5b26024804703b55b0e0ba893b2d854c3e0ba930ead8f5b041db56c5898617bc2df56c382ea5b041dc493b8ed224eab60c6e505060a149864aed95f61fe43fe8aecad7f1bdcb5ec3d32aa95606a5585d52b014e76329939cad67056409c56b1acb201bca4e56af8f321f92b51c15b02792be645589389277170c267893a95ef15142bb4af589161e742bb4af1a75e05d437283b895df09841864aed95ea23d457e4acf863203ec1a348f591ea2bec3a68ace95d303c41864acf8fe64f1c57f4ab986360ec247ac6f711ea1a7c2938aed29de2bac3e685f115e62bbc3e785c515f60f5c5678ae915ee1a8455c4ae989761504b51867308ba2ba446588e70ab216b42c4861d15e25ae457f4ae98de62b9e45b84d695732be43f996b091eb2bec47a8af12d721fcc57f48f5a9de2bac37b87cd0be22bcc25d85c515de150457d96bd15ee23d42d688e5119e5accb51858928d215a422e86730d5a2be423c96ae91eb15043db96b32d461fcc57f93df278e54bcb5c879b15f22bc457386530c36162455c840d15d20e2418888f50f615af625d96a32d771bacb55c4612d555ae638c93d2ad671e14b598af8ad6f1ea42ac56b590122192b59c7832d6354bc57f56af8a4e2bb2b56c8fd11cd5aae33296a989ae5a9e45c88fead4b1bdc3e656a395de1dcc57d56a18f7a1e6cb4fc3130ed55a761eb934ead37081411c56998eba) (ReplayFast.packedGroup 6 0x212c92585a50abe020495b42bf814645fc15f85110d7642cc0ca92b5096620b4959884b8c92059c2d4482d8966009c2aa97b709da4aba35dc01f0032039c050868b256613e62aa8553255e13e495a468b896a1a2a288c01f2496061c0c590b3256a03ac27a961f0d750afe8bf84b32f72471c15f924b030e062c859851125691a2627a96328a23492cbd1801f09ea028403581432f425e3a15fc4b32f8e028c0b2833e815b126c05642b5856a1b5415f40a381465eea286c5752f9d13ae0128027008a010c27592b1251e04cc2558691092113ae0228043256220b4947445f8aaa155c9599639256908ae24685290b41028e8bf805501e6007c00880270236050c27592b109564dec95780a3093e4acc95b938f2496212c9b4816926fe20dc431845f224a144c24780cb0cfa1a44160928f298608aa22fc143093e4acc00880f3004e4adc255938f2496212c9b4937f106259fc00f80251fe63fd422f90b326ee1a2428685110dce484414f8107020a56ac10f468980224da42558025004e1234247859d0d1258c429d821f053e0dfa22fc07908bd212e0d380530286039407591252166061c03c845f1096207c41881ed016a182c040445f830e014c40b88290132117cb3c538f82ce5f1a051c4eb256212ac8bf8143008200c402a8027014659fc9c780d10ffe20bcb39866f01de492ab39c01f003200440128ff31fea5f3ca638326a71f050c020803100aa03cc008936902ce492c9bf8831106a20a49fd81e7021d4dfe0b3924b02d219be07992b70236069c040811f0abe0d2c9c194c281474acc9bf866f0cba45fc27592b126f64abc2aa8143008200c402a801f00220c6410e9685068620ac45193fb08ce034426993690146059485980d924954dfe27592b126f64abc255917f0286010408d803100aa03cc18c9685104e20ac41793fb271e4dfc34894c32f994e3e00880d126d212ac0138ff31fea059492586b701aa1a3489283270a26152424644eba2fe009cb3984eb25665f6434ac14300621134b4280ad8aca010402a80f3003e209c41588a7105e4fec23d977701a213fc05681a12f8113aeb39869522fe050c020803100aa3fcc7fa84b526f64abc22697110ffe5b5c4538319271e4dfc33e847f0abe13aab88c34b02360064008802501a201dc0b481672546530c925835104720354bd556d7889a0d2c0a18041023600c402a80250ffe229cb6b9711047a0e4ca615711896a19f423f855f0b495b5e1a5811b02d2530c356823cace712649bd92ae8d2b45fc0a180310d2a4accb398567256d59ceb3984b50082015407980190022048c41a93fb01a201dc0b39316ace712d4020805501e605a4bc797cf01a2157ca79563b82465126b39847ea71f0c6425a801f0032004401297cf066e1adca639590a6f7009cb1b4695804e5f64b2588311052015e0a1968480ab015c9518257257212cc02a868f81f24842232c555089a592cb8884648d17059cbbe4055804e015c951824f2506095c95c9637255e45fc124928f2f72471c028831906864dfc3a687530d224ac402a92b30b0213ae2d2859f02ce18bc323924b256a155cbb192b686d71a2c38e823a81fb19c435b405786d65ee48e38243004e1a54958831909d603f48bf868f068e58dc9578055159e4aca02ac44d00ae01549c796850aaa197441588a308c91a3e07e917f09d61a5495897b9238e004401383370efe4a0cbed8245255e4a3c9c792b302d24dec25a963a81fb13ac18c836b048600947f98ff501fa0ce4bc9876b251e1a3c11e538f8aca0154b428827114e5f72275c243004a4ae412892832dae087c37d97b9238e0dac34a92b1004a4ae412892830486092c9478239271e0cd48bf96d7043e5f5495982750576554492597a32f72471c2b2805700aa014407980271fe63fd4bbb944910624ad441484eb2d0a11cc95756d7804a0dac34a96d70e9a5e54be9c6f50ce55e561b5824325720944941821d072600941b5869504864ae4125928f047a19f4bdc825125060cd48bf92b1238e015c02a805101e6009c039806b02d2059423692b32496134c2b297d32166061c08788271056229c40d979508fd5f4e00f9360adb35b642c956d784864ae4125928f047a4e3c34b482d8d2208f234ac36b048600947f98ff52fae4accbef96d722fe55449258319068e20b495c824b251e08f434a97d30ed520b6bdc91c700ae015407980272c6e4abc2aa9685104e20b441788df2fc25c4c0f28592afc35ee4be591c6adaf0dac12180251fe63fd407d97932dae4a3abefc7530e9a3fcc7fa83270efe4a0c1228251251e4fd495c57d786d65f561218acf82d20e4a1b5c011004e5f54941824504a24a3c95c8acf0d2212ac247836b0a564dea1b5d7d525060914947836b003e00940088019004e094495c8acf0d225f5ca6397b90af52b3e95897d525060914947836b04a24ae418f834b2f72471c02b8055048603cc00f8019002200940138ff31fea2b3c25a97cf0abe531c091876b106a589444f92af089a11fc33e97b30d6d2b3e9588acf25655f7602b8243089a11fc33e97c2959f03ccbdc91c7069601542b28123106220a4bea9283048a4a3c1b5825125725ee48e38055004e3fcc7fa8acf0efe0ce48bf9685255e5f6e2578470afab0d2cbdc91c700aa03cc01397d50f3e0dac3d0928f0496)))) (q (q (ReplayFast.packedGroup 6 0x8a48bf80f3238e049c02a92af0aaa5f2c25187a9057d015609391c701024acc114917f01e65f2c02a924b01320444413882f06d624a204cc4ad0aa64ad4013822a80ab049c05192b901024acc251822922fe03cc00f8019042a4ac425280552166039cbe8977d256a05942a992a30f5e0afa02ac2152562129409391c70082028c95c80812566128c114917f00620154079802709f24a8c0b2978f01a203844059743224a205c04c44f9a562129425180f3004e1ebc15f97b70aa60b8627692b4857f044446b8594842b049c8e38081256608a48bf80f3004e0854b258831105204442a992b5095a08ae27697b6842b45fc05192b90452020495991c70082049c11582152166007cbce4215804a028c95c834b05c2049c8e38081256608a48bf821504720afc06991252f920b940b292ad06a24a8a15fc0410456128c0188055003e1ffc453882f090224a427f81a1057e5f0210ac2152f910b8633e867f2f7d0afe0d892b68457128c018805501e6009c03780d101ce0384b2a97432166449440c8099af6e01e42698098824f471c04092b322fe049c95885650456492c17092af01de0afa170c0812566028c95c84a30d2a45fa15fc0a32572020495984a3045245fc02a801f004e5f24256816525461ebcbce90b3032a4ad427697b708de165432e86ab11b9049e25391c70082028c95c80812566128c114917f0062015400f801900220094093855f0456492c95b96030f3a1e8411e82bf106e20d444693fb01a201dc0b282152c924a8a15fc22922fe0afc494422b803e13ba093d1c70456049c95b82bf83420204959822901e600640088563034e06c40d981232496484489292ad01c25454172821500ed08ae013848d0082028c95c80812566128c114917f0062015400f8019002220d441c93fb11be034403b92b70ac613bc289924b224a059406992a321661ebc05084f90b29049e8e38081256608a407997cb024102b69fd884f03d9020617092b1095202b492580a3003e00640088027010203942898077091a123c06581690ae21c8c951869905ca10ac9564081a2fe02b492582e1256212a4114801900224494040812700ed020606a97bd003e13bc25480f3004e020431786470a664e2c95a846d0aae4aba040c22b238e03ac859807900d60354bde8027256e007c27784a901e619b427f848d0abe0afc040466d816a208441993470abe24a2115c06b0952009c2b9822a85c35eec00f917f015a492c27784b1045203cc1b582e12e221446af3811e8a1b588ca6096f485c302b4925801f22fe0b84277c187031642cc95a84eb81d658aa1b5c1a7256d0b86022805501464ae424e822922fe00c49fd882b01e6043a114d17f0296053c92592b3015b12c49c740a3a2fe006405180ad0296053c925868b256502b60518019002202b495984b5045203ac03b42bf905e21240f6862f0b5108a600c868b024f05a498b40ad814613ac15f917f00aa03cc0088027015a0444413882b10b6228c075812709a613c4957849f2ec259c423384632562197400584ab26d24fd435b928f0cfa089c11482c1042a492c06a91250a265cba10ac15902ca530a093c0a301d65c5a056c5550aa64abc95a84af2f0d028e8bf82bf09d642cc28880a305c24acc0a784b301e60444415874d00aa009c1b58127015a5d0cbb0849b255e4ac4336848d0a4211ba056d78f2566053c06c80d3249644940ac8165042a02b49584127a166144415f917f01460b84959874d003200441b581272f1d0dae079814f022220ac2758055004e0344bb092af0cda14d423742e181e6009c25a9625255e0b848e381430222209c417836b0b4a157c9c792b70102492a1b5c14300aa059c9bf924b25621264b3e42e1896a13ac02a80f3003200440ae807701a20b84ba184992db64ac2170c4b502964e3c92540a3a2fe3fcc7fa80a30286053c0a691c725664a8c286968c814742cc28882bf22fe03cc00c8011004e044405180d101b2034c925912509664e3c03b92b302b2059405692b10a261a3410a40ada38e209c417803101e6007c01280271fe63fd4bbb964b015a0684a61844d0192031c1b582e109de4aba10ac0190022009c28981270919028e8598511057e03cc8bf84eb01464a0c02a80272e86125c10a84d30cde127cbda466fa2fe028c94182bf2166144410a84d309d603cc02a9743092e0444413882f004e4accbda849701e6009c7f98ff509324ac4b3f938f2d1a492c95b91c70cde02042af97ce842b13ac07980552e86125c088882b10ae206c00f80190022009c7f98ff50132001400380792422449407f8107020a471c3b586bb256659fc95888a5255e4e3c072924b00ee05a4951842b042a4ab432e81cd08de148406446bb81e60154ba18497022200c401380ad2562144c346c68d091d14468bf80270a224acc2aa8553255e4ad4257963489d7010427591c68a230afc8bf8027096a144495a8557255e5894238846d0cba134c25a82bf01464a0c8bf805501e63fcc7fa86bb238e050c416816724960364b16482d9fea3fcc25a801f0032004401285a5298e20b43b58105242120b6051875d068d1aee0ae968d0aea1692288c4b50a22471c0ae96388a23050c25a803101e6212c92580d9021e010425a805501e6009c413882b105e4fec288937f25621264b1a92ae8a23) (ReplayFast.packedGroup 6 0x5fe68549059036241d2bfbc1612c795fd613c831507a20edaa9cc3d12a715fce2a0861f2fe312f42da50f5835643d2bf7c06d00d60e4abf6d36b00da5542bf5c3c9173d0ed6205827f07695fa6b60893b076d5f9e1dc86dd0dca1fa4bf2c75b0b85573620595ccafc722041ac57e184464dda334c77908c219a4befc5412fb55f7647388fd116e534a838c189031a41c2bedc4bb0b655f6603f80a0afaf5d6403e82bc8cd35ab4334445188a21b9abeac0e9014d5f462288472af9b099c1c9467d8cfa0edabe5c219005519be201866ea787008c9e1553daa7a0eca8c9c4092ec145be037807303e541ae8c9916f0316063c83557c9809a122401557c78db6170abe0c0eb0b295efe0ae8138ad1303b40f955c5846e5a22968c79f2b894b2e96891d30ace4b2abdec5e90ba6387abddc5410b6556b615d979f2b595ee6024804703b15ede76d8e690c2e3b02335c2ed28160bd2263c4c70cd55ed61c98344af6701c412e811906895eaeb60893b07715e8e4838686af430c6c20283b8af3b0c54bcc817102da4f0420494b127621e841198333298e212abccc27f08120ee2bcac4bb0d962434a0c88e726a55486a90894aaf2759dc99b5787912a225c435883f052a111c0ce577f80fa029299bc3152efe03e499b961906855dfe18a9697043e01c4131811906855df6139831104460d5c165977790ee2212b4cc74d2d3154d613b9534aecb1fe43f78e9aaec7056c09c576184fe4e1ab63c1752d8d5406a8080cf010a0edabadc0f702715d16b06813d02ae0d0ab6dc71505f209bcb6d574389861be4a06572f84fa08cc106572996aa381404a8c7aae23130c2df53cb8ed20c649e585c2ae0f16f42df854d2deb133c01556e18a9613342dd5611ac220d02528c217041914ce32b8a51278114b6299852cadb712f4acad5952ad95b66b3b9682adaf1ee4b944ab9ab7a1b7455c569b8446505cb49c6a129295a162a28936acff09d437d86e6895707e4b2884ab09194f8e37d84c927c519763898629016219743ee567d8a8a5292b3bc021004a05f23e8c7d30da61f42acbc86f1289513629b944cab271c54acb54cd8f82564aa06c7c12819118e24f8462a717052c9c5405989320162a64c7c1299150fe02694cca73312ec9cc46ff8dfe50fa957c4a3255d206e3bb881a88cb126c232551784d659daa82c6212a0951a62a09468a60b1de4a8b52d7a5ae4c12b13c3112c4d213e024884e8d1717cc34544f789ea13da23ec4a108f959e632a97b2ace70524bbb45c7899a171ab38c6fb2e0d59561c1975aac83057cb49537984964de29bdc15d26f503f613280fcac73055cbcc55fb848a57ea9cec70d273902de06980b6abaf17acaeb55f984c257e2b06c15b2c19561e31495869253050c494492784b6249a48ac7b912291f8e3cd87e2a697037c9a5563580f65dfab18c2592d3558b60af963cac57037cb97554b88265b82a95c77f2a951296252952aa97f129ca5f4811840a20429c0c03b2701589e13883f5073144d60d181a722692ae62038ab8ac4b0c64b1355e7912e20142d944e9acb613a415c55af860656baab1c61f2ac511ae359846aab574dfc745558f8e9a4f1aaa1c79b278d495e0ef9256aa7f1df41ea54cfaf621a5aa1fc6ad09da19caa1bd423073d4fd699e87dca71f12d42d4537f8ff23a22474c26711d14dee2ba813aa6ef248444083568673058419c978aa6d303ac05340fd895e03f29a5c07b2c461ca40635347839253aa95cd58f043d4ade07180cb2eca533a958c28105ce533a957c25702aa203a956c0e90b294a8e0719514a51f1b74372851aa50703bc0fe468981d61a227fac64d1fe94846228846ca2ff0afc5b38b4d0bba2dba7fac0ef29393fce07280ca9cf309a49a54089811602243734dff8052087a46fc71b097e1be437348dda61a05dc01548d78dde12ec2ea84d6909f0564a1f435f86220d7ca1b839888c75b64231484b8f8254fa422c727082a1fa2416c0e3276d206e2f39542903312e426b46bb8cb2195c3b287590aee1aae253848e8d2b1a546078bf50c2e306234ac6951c9e187c75346958c4a186c72b468f8f7a1c9c3f087590dcd0bce0af81f285d70bcc36e82ea8d1b361c68e81f91dfd1a2e26187030b761d4c3ea467d8daa1f5227bc7bf09ee01f4a04807e8cdf0c6ca83465d8cba06e2336c0e129d5197642289508b8f008c013854b02f617022cac07d26c10afe15f85c70b9a172c5ab44f996ce39e42f58eca89df13bc5a785e7166913be2f685eb1bfd0dae07a974485c307042df42bf857e2de42e88b4e857f17642e98e8a8453056c1b2813682274fec46d859680ab5eec089855f00aa01c403a82290b4a4aca083c1072c8108a6be5811389de4acc0a4822924960154038806d01e6044c15f8120822713bc959814906d620c441480f30226015403a80270aaa154cbdb82e1255d13be114924b0c9a015422fc07100da07f21b5c68f22fd0a7e14f86e6857f06840f9422b80e201b40f94229a42203e48bf814501e6007c1b584ef2e2620c441788291092044411592af04524ada115c05500e201d422f422980aa01d4013846d09e213b485992b501b218d40f6421584020892093c37f014101563478054814700640088163096201da04cc4a900ed0156bdc80548103129c289848c80ab028c95c80812566)) (q (ReplayFast.packedGroup 6 0x59fe38e967eb1ef15ec2bc8547091d63d6b1581d2b1e30f8c1ef8d12b1df096c18658ed87820ef464e58d78f7a1c9c9f84ec78ea616ea762c7f91ba9371e3fc8eac9acb1c0cb5e4c8d8ba660ca37fcd650e321bfc9e9859f0ff2351c6ea8ead0fc616246b9838916f232346d0c1a1023a077c0fb91bd2d46496a6b2c6ff1aca563ca6f4d658f721c6437f93d30b3e1fe43de877316f23ab429f85890f0e359460e98f30fce54bcb2f8d7307b63b9c688838906225f826b2c3bf072a1be40d081f72936498c7df83d926de09b414d98e70e6a493c449869f088623ec3d84d478efa537a37fd8d70ff21be438c87730dfe63c46a3877d2d7a1f3c3e68dc7179a34a41eb85c50a825ae43c4838918b236ec2c4965f19a20f9413782f91aca185c38a988b11ce239443b88cf11f60b2c2b487b10442088c23b869f0d3637426b2c5211b41351e6ea8c8d8b46307237fd8d70ff21be438c877331da1df43e787cd07760f5c2e296b90dfe150464698f32cbe60cc5858cbf30ce225c40298110a42351a646c5410ee660ccaa18bb88dff3a7c6088c8d0a7e63cc6b2986f0ca2194c76286ff1d8d63b6c778c1cb1af1fe437c81a12d72635cc7696bd034207dc2cf8dbb164205fcc7a58ed83ee167ca4d8ead0b1263b2c6bd6b903421fe437c839531ae05fcc7b85410ee61df43e787cd07761714c199543034207dc2cf8b0b31ea356ac7bc395034205fc0fb859f16ce3a7cc7ac1df0b124812c6bc1a12936635ac78c7192b7a1e6cc788bccb1e71e6cc78c4130fc963be5bc83bf0ee63b2c15f85413066638c6b958ed8bf63b2c15f9276b1af0e542fd8ecb057e635abf3c40d02ea5f9ac75cd5b291e3402c74c3ab0dcd2486c508920ac2715042e89612b1cf0f841ce58718a961534c3886e6b1cb12f41f0861f27a1638e209930a8a2303d40a18510b1c30f4c9f658338f721e241ee83113066617ac1dc0893075637e0c99082b1bb1174a9558dbafde5992c6cd7c92a49635e0d081f702fe481ac6ad7df31a7239c475886b10825064c30486f90de23aac68c16703f5633e2059506ab531c14baf95a8a68b4d1440c58cd8f32211233dc77b0dfa19eac65c271077a0f84af3582f8a8260bac64c03d007619eabe5d7cb095d4c162a09304b18f133c052455b8a7e156ac62c3df175d630e3358233279105de13f871d060652dca3e87bf0806573c176817902ee08cc9e093c92cfd63062f385eb167962fe1109470b17b1ab4b2854438f42510ac5dc6a11c5d584e1e083dd2c2562e638e841eb16f1d6418d84052f4205c4a51816d278162d63d094c8b1671d4432a9336b16309bc17c98168b2301fc052458f8b1e164405658afaf6219cac56c1df033962ae36f876ab10f0c443bb9886b1531014b6158a78946044ac52c1752d894f2e18b93cab14758943b558a18d8e1d1c1cc58878a7e621ac4fc31507716276c3492a8b1371744ad357bb8ba25eeac4cc1df2659625e2e885eb16e162563a985c0b127118440c589182ea5e827aecf5d2051623e24f8112b11b0c54bcc588b8c2e5212c44c4b912194f3e3778715279d621e3ca9348b0874cfc47085413085621699f88e1078217449a858838096013434e4861844a218441a56138f12584ac40c075047549f62a0927cb0ff0facab65869b0d24af2c3ec1df033561ee102823ab0f31e6457b5877880e54e2936c429088249b2c16c653305961d60359716801b218c006572f863a5cbac39c4c90b7d61c6140827d005561be3dc831128fe1e54994586d881e4b42c35c40f276161a62159250b0cf0f7c139839c88d71dfc2355865a73a3c02c31c6ed0cc961861df8271302e0efc04a9547085e0672c2fc3dd2ac15a9eb53984eb0bb0efc1ef985b84e6579ac2cc559119a2462c2bc6530e1a2432c2ad4230739614e2a2876ab0a31c34404584f8b9e572ac26c59d02d5612e47b984991c25f7ac23c13503a90c7e18f802aa56b025495a5845a79a4c8cc21c5b30d920e72ac1c53f2b05610639484c90dcd60fe11b8378b07b07040f9583b820e060ac1cc3670671067ebef95c9033d4ad695a97d5219560dea1b97deb06b0a540ce883f10d960cec149831912616cc3628922b03f0874c0f80232eb160bec1497deb05b1e44491481391e2204a528c31714a1156e2c4855ab05709b448658298f722394475892328321b1c1d057df8b9e5f7ac08c5410ba649f625e85b2a387173c25d9810a23b49f488e81b12385294613b8a5089d309d4228870704ea1954a95821d09d1114632a87012a561144c0f5827897a4f42af3c5410b9e12ecaf39318895f59d42578674b04b0efc1de8ae2b047008c013817ab04354acabc967908a7114c257581faa5655e4257c4af08d96076c0e8bd507be2eb2c0ec3e107d6335aad1c77f2b45606e3c487851b125944780536f8df24dbac0cc79d28e15f8632997e0b02f02543798294b02b01c4035830c8373077c058861f0371604e2938e6ab0234e94bef580fa31a432c0c39264b01b1624761580baada5fcc9e68872b0131bb4b6d58078de62432c02c2670619600e8de81b1222d46d688991b50362499ac00c0ff04515ffe0c9819524c95ff688c91bf036249ea89cc43721f344e48ee81ab21f144e60d381a32271497e89a925f236606c48885135a26a475c0d590f6aff7452c8bb81b121c9) (q (ReplayFast.packedGroup 6 0x171e228987707aa1efc05e879b30421804c7985c708e61fe40fb860116f23894770949b0bd211849394add87822de24dcc6db263d114622883bb0ee61fcc771859f21b60f4c68989b918b2311c56e8c9f19021e241c483dd062214fc2c48da10b822e6444083572cbe54bc61c8223193126e6689845121b60f4c771859f0fe602f43b989b91bae389c5bd8d751d5e14fc2c48095071261bc791975b201d26e63b980bd1dc6436c3be845107a6344cb5287cb1616167c38c93691372597c3f3952f07b62dd46c98d291b7633446e880950712162411190c12ab242b25bac7731dc61144689859f077602f45ba853f0b122ee404a8f2330de5f2c65f4bb9adf6194c7104b759c1a63ac6808895166b21acc5849b99a26114486d83d31dc6167c59a8d291b7626e45e64b359a263b8c59a809503ee167c22883bb017a1dcc5ba853f0b123c8c852986f03be2ee25bacd5b261e5c6ca3f4b0b96422c2c328865316e62dd43cb94ce9a271fcc6899543193d344e22890db017a1fcc3be83d32d4a1714771859f07764b3caa18dd71c4e3abc37980950b123944aca8d1331e25f2ec588865267e551aacac40f26d2434421684310866430485b90a507224e32728cdd704e23944bc39546a59f550c5bd50db9dc6167c3fc8451017a0f64c7c86011c4a32745bc8ead0fc602542f485891ae6436c1c492ce9dc71fcc22883bb07aa02f4b7b877d07a61bdc3e685c51dc65654be598632d72327ac31d6b91bae389cc2dc27128fe1bccc0ec0952f0d5f2eb5c8d74ab2b5ae45bd4ee38a8a1efc3d095952cf2196436b847327a6327c7138b7b1dc6025423093691e3d5bdeb5c98f8aaef05d49c452cfaeb64b3a585cb0b2dee2d729b9d6af26e64f4a987cb5d1c1a30142f49310923f504c48f4e51b1f639446eb501f8b12474a469c88711a534e6c6497ca97c309bc17c957688a31144b5f901e966b167c05e8d391c1a2cd45f089b9871216246d0445188a226e295ac87730fd26e64dc98f8a4cb13bc71289bb8bd22de24dcc0bd07aa407c4dc8601062a633c3fc8e251a222de417c85e9256926e630089b913764c3c93257dda85e1b6c9e9526583ee18046348c9d15ba2e642f381df24c95e4e4a38864aeb75fbc05356fb9a723834b7bc53f30dd56563df85450f424ce2a04c03b00720d1a99cc77d2d3d407e80f87a531f1407e3d287f9017a1dcca048e251baa327438c87b90de609c49e9859f1d5a14fc2c4901f30de35ccc7989350f36607460e8d11280a0be472d84b90e2a56522fbc1572eb50f563f983d488a35bec1e583c916f10f562fb83d52d7e63e21eac5f708a20f4c99c95dd0efa4d3c20683d52f2511463fc96f70bee1f0405e8e171d961c6425d985b07a209e437d84511dc25f74bef585b8ff21f8c6b98c9d30b64fdc688585b8de612ec3db83e505f209bc488952f1dcd60ce3ae87e8ab830be4ae0582b9162137aa67c717299d2446329870f04462442b7dcc9d079a2b72b7bc5f7017a5bdc3fc83d31c495bde05e8e270ff23894b3bc7190dee1f3cb0ac74d0fc117de3f985f6a9a722dc47e86510dd660aca69533b881e4ceab09c6192a4d533e35694cf0ce5359606282ea91f7189c74f45f7817a17dc47d8e271d9a375c3d285cf07ae2decc6a8c9e8f4b1bdcaaa46658ca2225444988fd12461e9433248fb8bee1bdc47d958f0f9923ee05e85f88bef17dcc7c8d650ff235cc7658dd5124223ea6b2c3bb1ac917de2fb98f89acb02f43fc893531e638947658dd51a226074c2d45f7aa863594a0480bd0bee385c38c87f9087e10e4b5c859f1d5a162496792772ce25542ad6c3cd077e3752a04d8ed2c29359605e8e170ee635943fc8d731d9637542a0983291f72c2c5bc8b2111f62d9a6b2c79b2b16359296cc2750df60c0cad64d65817a17dc70b92d908221fe47128ecb1baa616c6884c8d82ea5e6237fc61d290902f6c7f87032d7a1fcc05e86ff1bae35d45bd89211d9a351cc7c4921877e1dcc2a08c8c91f71dccb0945c18f724c8c49040bd8fe602f2235d40930e2170205ec6ff017a3594c7c40bd8dfe02f475787870b1214fc3b98dd731fe1c0c3be8d470f9a1f3c76685c507ae327c23588e511d6232447d94190ab2551c22e842d31e21ec434f96510ce65826b048ee8aa031e7ca3854cd8ba60602a64c2590475503ea0786272df5503eb7b8c04817b02f426186ff31f24dc62f9942ea67b103c92a4e5d8f7e1c749b84e51b1f60fbc5e640bd8fe602f4c7f86ff1d9a2a3c548831b0f761e843be83d3299253345bd866f2b424e84b3b8d1307b6307c0fb81df1ca25d7c46f8bef1cba54049f24e51993e62cc17c826f11be602c72e4741a67a51da05ed8ff0e061eec37f877306261df43f987cf0f9a375c5478ecd16f60eec1eb85c5193e09c423588e711ca23ac47e88fb10825064a0798672a8e0e7c60f8d1307b610cc2168741026a15fc9d8819b1ca202f4771960930c615543d8446ba4fa148472e40bd8e3a08cc1c887a10626528c235967926ea531c18380bcb203077c8ff58ff8dfe63e2728c3db07c663c49688ee897df2fbcc7f86290c423942c7fcecd0c3e3972c7ec1d903aa020c06553ef80961f0437c871d2b9e09fc119816d316e4fbac7dc3e307c2307a5f7cc1f182218745f753f18e3a4fc2bced79d232563e63f987f91ddd) (ReplayFast.packedGroup 6 0x2b1c382831132461abc1ee87d3077e1dcc3c485c11102240c5758af3291e50f444a8b3519212bce6838c370ca661ba575ccdf287a3862563cea1287a33fa490c705172d1f4e3578dc712421ee418887893246371c3578b6f0fa60eec3b9838907ba170444089032d720d645ad811d158e54bcb2f8af316d51f4e37b8b33269e1f4c5b485c50e962486b5c853f16b51abe4908dc70d5e0c443c4877327be0f6cc1746af8d5e15046e399230ee61e24188838907ba170444089032d720d64598811d157e54bcb2f8b37287a2baa357c9211b8e0eec2a099230f120c443dc8b3b0b9e1d2cb3b8b7d0dea5ae41dd992307120f743fe9825017a1dfcc0f957904ea1ab429386ae967759dc59d4dc78fe6371c76e87f33246387c5b896fb192a025437982712a3217a4bc3947eadf71fccaccc289321554661e1990a9b8f1dcc3c483112df65664a8c8dc6ab335becc9187730fe61e2418895192b315bee2a099230fe61e2418887b907765f84be785cf0e965bec1e187a519655f861dd854132461fcc3c483110f7256642e7874b12425beaa8cc5410f725f7ca8c98369b8f1504c9187730fe61e2418887b918da2cf413897bd1b8d5f3e63683c316795bee5c5934f16fd56663828e34aae3179cc43552d8ee61e24752853f07120f74ab8952d182d55c618887b92cbe54bc68597e11da954b61f987730f12412c329952f1da9524e18894932ef919963f999231c6a1bac23083dd07121dcc3c483110f722254449866511fa512c29f9429208e0d5c761869f2df63c02825c3110f7214fc08e9598a02b563cb52474b8ee654b2357c5410d5e173c3b995711d7664a43a59469202a412c22e97cf0ce555c62a087730f120c443dc865326ee1d2cab859299d76185c73246af8ee61e2418887b90f52162468286af1d7554b6328985908c21baca9659278a8217441d04af3a87a2bcac92d58f29dd1b1e47288eb12465064363839eb24714c4c45c7fd0179371e98d88931b8e225a48bc5c12fc51d2e29f87730f120c443dc874b1246245c44388e5120e622c7328cef07e250f2accd59906b1648675285d316c5647e5c585d31db964761048240b2371df4a7746fd8dfa6322c8cc067007600e40328393067d645e035853ab22b1514995864715e9644e0629342a68b12e49a259118bb638d21cdc31107e60e6a1d0c3f3074155c61118d04a927524cab8562f81ea58bac87c273073164361df83c11715642e3828c94b2130c0c20c58bf8f3a62fa333c20f0ccd641e1818c58b20b0efcab055b5a6464f34ada59038b1639d2b79c6fb0e3a5bcac7fc71d0e69566e38d959aab6b56d42da58898dde6222c7dc6510dd61ee438982731219601e3dd9806a9f353e43ee4741b16618743a058f1809204aca2656bd8e2e5af2333c69f0ee21bac333559db1661874ace47d18be21f42c76c6271d4963ae13a871d06060bb2c6ac71d05dd5f6e2eb97daaa5b245c3d4952cb17f122c2c058b38e2218743ee58af8b7a16fc3a994e8b0ff1c4431187dcac871c4cb21587784ea0bbaa99c6d30db61cd2153d533112d0a6614c82a70dcd590e3888cee8d371c5c34d46af8ca6590ca4a44838d5e1e7438b84830d2d6166328846130b161c63ce857a891315143df879d2b2212242bb586382ae04eaa6dc5eb29b526e64dc93d2b0a309e418658318112531a69cc6f50efe34e2c14c75b0fc160863cb9404b00f1ca4ad455918cae5642bf2cec70f99559618887890ee614fc4918893122923e6b4988f9208d34063b98d009d8b1e242c4861b2ac90e8618887b71d8a60c41d057d189925f94a0257cb8df61cd2a09c39928261f1a62cc71718b15e8e54887eb15193b8e30d8ee2aebb5f2434e455b8ee6156abadc26727095a5e18a834701f25a5ab8dc6f323855c262599784ad7b1bd435696bcadf71e74c5f4489862e4f2c2449340ab231514ac856f78e9a1f92b7ac2231126512c1ab56bdb15e1a6ab5bc02502f5565637b877b299d5426b46813ea9fb5e8c46853918a8a170c9c89388a8a75e7c15c543d8f12088ca4a87ab06ad4fe699188012b620e629c8c4c30c014dc62f583c7310d4c3e175825f2a19316637a8c58a5c712cc29d52cf84e6311a1d0d709074149ce08e861b27f254242d750db8f7209c486d526589864dc286dc4b9300d411e3b994fca01f097c11f4ee387e60c443dc85411d8a16d436486c526520e82770c17512762bc2762c3f3062260a2728c3d3270e1b54b5e4e218efa0f4cad04dc79246201436285b29b4302240c14d938b12186c91b4d5b812a118437688b709c134a62a295f29a2702240bd4d0188c25adca144cd18dee1f4a65fc0a905e9327eab693912bc132669d2927c98b31ab439a4c478e2a12e44044c39a87a54aa602c5d12632225ca0c8805128a2f363e386bd2f752ee606281d897334cac290860095bb1bec15c492dac56075a234c46908b519aeb7096f50b75171e119866a88a3194cc2843d58c32301218fd8c900ed0c7618e831e817b1144382845107aa02f42e383d12fea05d40fb860124ca5bdc2cf8dc70b124b8c21f92768b8f3b1405e926515ba18042e387730f725bdc2cf87f91ae624b475683110a7e162482389231126617a5bad7d128a6170a585c0d503d9171e22887050b8e63e256ed5ad15ba2c822e3c4510b8e1c163be87052eb9))))) (q (q (q (ReplayFast.packedGroup 6 0x143612d820905a208e2263c94f08eb230c2854349848a50e216ac83310be599a14dc079016502b63b581070b6e060a016c447086610fc22292bf25924b6c16a847501e20774bdc81a10a2e099c398873325ee02b497987a9005a05840ad829b232900b60ee97b9034200b429284ad25da4a740a994630aaa03d42cc922b23c223649a3884d161644fa016d2f70946054c03b9385007a00ec0168037232a4bb433b928d21aa155432f895504a203641a440ad8e664bdc3988267096223a49c2803d007600b401b919525da19dc94690d50296197c250895504a20364056447583ba0b54bdc8433088e4afc22292c9087e4b6c28b82670fea190c9798169096203c403b93df12f50b562198447257e1114964826705aa1fd40f2864327e24bcc25880f127be26ca16ac433088e4afc21f92db088a4b24133850d0a2e0cc48ca867500e601ac0ad816927e2478497987f301ea518c9768b73302a11d438e80f502960b540f685871092148441797b12ce64bba16ad031205e068c89f922b29d60b54263977888eb1be437a847496e710cc22292c9088e4afc21f92db0cea056c8f0922b0556145c9f887f30fde05a4818902f16e60c0c565882d034644fa5b9c1dd28522dda286c0d90a1a0aa486a482d81c620b438d80cc8ceb10cc22292c9087e4b6c22392bf04ce145c818902f065e0ccc5b982ab01e20c0c399872d25ee20b433a9447227d2dce219843f25b611149648447257e03c4197833304ce145c186943d227e511c39992f70e6219d6946869f0cea2dcaa23c04912ae068c8f04b73a8a6513403b8b73095a511aa29c03d12de511e32f92eca87b40c4817873129825de2286d031205e034406c80d5061a435489f82d50e6214329c5cd151dd61fbc77645178a2e4a7619891948a2f061c91590d505bb0aa4956429ba3c205040ee81a103b20a6c06282dd05b20b5494e85172716161c0c3963521a94e2e818902f01b243541bf95e28b0f03d40f6938b1092155441792ed024259cc2af84a525dd145e07a804100620aa415190d5251a03640c3824503da4e2c424884d105e203c2c38120853707740ec81a123c203d40a0806b206240bcc7e830d0df60aa414d851721aa4bbc06c8187288e59ca9f8c433088a4b240ad91e102c246540358447257e099c21f92db27e20c349ef82a921aa061c91592a3227e068c56653f188661114964816925e6190c0ad91e100d60774a7293f103be068c89f922b29d6149c5bd54298c9e17c4728817ea7e310cc0b492f30c8605848ca8073087e4b6c60f864f26ee17d4600855525da48ac23683d330454dde617936f8ff230b28b5d09f032a45aa99cc91908c25a9a8cdc55509ad412e2a1861728ed3c8e03981fc9e2f173430296e69de7175cae54eb58ffa2dea750c71d04ea0c0c7504e2d877e0ef45724e198fe6220c70c87fd1d1938663f988831c5a386474e4ea1a8a60bba716c8832ec938663f9888316b20efc3be870529de1bdc63e8e090f9a09c4a3f80950de61714bc34dc78c2e560246bc8b711ad34563fe98f89a0f1f049f84ce38f764ce261cc7792b49304e1e498b096d3061cbff4b3b8782609259bc7bf30812cd63df936e96671e34c3f4af38f7e5642575c7792ba52b1e3dd95a892431b84c5b49198ef250a234bc69f0d421a5c78049178df21cd2441c7f906ad1d2e37598928d5f466c93d9177032a42a21abd88b06ae1abc9ef83db2d721f4ca9799230ee61e241c48917077e248448c965f1106194c2f483890d5e1efc3b9878906221ee4563853f209661bc3a58b9f09d2308a563c5e9077e1abc3df8c0d0736225444b88fd107e411cc568eb5012a13a464448838622309c75d8883073524663c4877306ae1abc3e996b927be0f6c1c4891732460efc490952f0bd20efc1c487730f120c443dc8ac70ca62204682853f0b1261bc48c874b187e233461c8d14958f17a41df87730f72346475d948f0a7e1624ab2889511263bcc43588c931621564c6e8caa924354bc7168e130ca622048258ce32cbe2f9248bd52f06221ee45c18b630ca614fc82593771596088cb2f8afc91030c44b7a948e8fa717c43e987cd2fca1d34a4447d38d9a1b4c332c7e10eb616ea1abd88b0fe6648c35787d30d72199477d83dd07120efc3c483110efe220468f948f112a224c483944b06ae50f411096bd1e0122063f986af0fa6220435c86651df617a41df87bf09d2616c65944e98e3a0c0c27446658fe61abc3e988810d7217a41df877308c21bac332948f28fe4c6c68f8cb30d921c7437d83030e6a1a7cb54942891031abcc9187f31c6a1ae637b86b88fa71abc3f98b8b0dee1ff405e86b98be21df43e646af8ff21ae46e386af2d7254b235cc6af0fa60efc37b8dc732461e24b5c86b90a7e382c1c483dd0bd22204601839b112e1c1441f931118fd2206b5c87192a5e597c7508cff0e1e524a35ccdc72d721abc3e983bf32461dcc3c488810d7224843e983bf0ee61e24188891686b30e241ac49218f720c443c4877d2d4a171435787d3077e2b1c3a586f732461c149b485890ee60d2c4908c1307120254c378f171e465da45674ac7b2461dcc3c4831117be245e1c483dd023a245a35cc3111c16300c1ee85e90e0a0e6c35c8c7f04e26072440cdc72d721abc3e983bf0ee61e24188952f2cbe0f742e088811206) (ReplayFast.packedGroup 6 0x137c76c8607100530e63be8c3903721df474c8753294a3b645c3839d112e2014c0889468abb150423085cf0ab92c961df8b8689b71d4c3a6858082ef1df426d81768ab33afcb3e8c38867b16142ac41778efa38c449286eb1d3211840dc87b50ca205dc7338711170e17a49a2417782ee24943be8e310dd63a6423081b90ca21d4c19e8ed90c0e2b9e2938eea867b149c26f41778efa38c419e89250dd63a6423081771bce06e4328875310063b6426f8b87077e251c3da87110972243444a894f2b660e6226fce310f6a3a6477585db09be399c388934489bf1804434433d8efa05dc1f18de682ef06e43da877d1d322a9c49286510eaa1d3413f817707b60fbc1f49539076230ac6c28caf0666323459283790dda3b6477e93ef0e16470c71841778efa06e43da8e99124a19443aa833d1c6211843758ae71db232345c38c2b0bd230e42938e670e2212e4404890d1162253c26f9587012a36140bb8cae98731fd47754ae79d3238c440186070c3a3bac4a3c5271ccd200e25d85cf0dd611844898ae711cd0cf613f871d03721ed43be8e99124a19443a8874f11be2cd47338ed90c3a1c4425e8541170e174c4a394852a72239c65786ed121906e63be81b9195e2e1c19e80951c62136e3fa85311dd50cf63be8e9909b63b640dc8caf04e2379c1378d1b170e174c19e8aa715521d543a68803066630e41ed83ef07d230ac6c2979d06f23afc9f786190bfe437a61cc80306661df40dc8caf04de346c1388de70d861b2426d8ed91d3215045c383c90ba60cf44a390bd0b6623ac42084450339251e20184091b0a30ac3c786212a421f72401c77d037232bc1378d1b04e2379c13684db1db23a642a08b870792174c19e87550ea21d3ca83866f21960f6c6c285ff0f1e237c3a08e6689cf16d43c793f4867b1df40dc8caf04de346c38e82711bce3a6426d8ed90a821b0c13687510e9e2e1cb1a92610ba60c1ca5c82f11b0a0f6c204878f18561d043108e6729f2200a0dcc77d1d32136c76c85410d9209b43aa86fb0372346c18184e707760ccc19e83d10572379c5c3808f0ba60f8c2d98181308623ac75f883b283262b4ab08c2b30d63612273c77d0372346c181874f0ea259fc37d8e9909b63b6435f826d124a0adc15d820f011e251c2738e30928f1184b538aea83731df426d8ed91d3237443be81b91b0a1e3c1398de72a720f6c1e886fb1d32136c76c85410d921b0c13687b5124a1d443a785b30e82251c47341b98efa09cc6f3953907b60f4474c84db1db2150436486c304da1ed42028c2b0c4216d447388eb108e2e1c37d877d1d3224943a8874f0ba606e44a3d4d31cce200e46f8e3089b709b43be8e99154e2aa4492875109b6379c401989118560fbc4a38caf0df64f8ca9c97f507a205dc7338b871a36077c32e878b1dfa1c5c59a8b72928f09bc61c95cf1a35200e3be84db1bce1b2435f826d1d3224943aa87530ea2361440183d1170e32bc1378c391a361c74bcc8b35185638c423085e9012a137c45889472b0e586c73348038efa136c6f3826d0fae3a6449287550ea20edc1d88175100630e46578303083d30e65c3817518561b2435f826d04de346c38e8b351c62077c1e484610bd202540ce84df116e20f2401c77d09b6379c3aa826d076e2e1c74c89250ea230e4657826f1a361c7459a8e312efe0f2404a8803051642ca61cc77d09b6379c3aa826d076e05d41d887d7154e2aa43a8874f0df654d49e4967f083d136e36486bf04da1df474c89250ea21d3c13982711a3632bc37d8e5d2cfe0c0c71884cf08c240bcb2782bb041e023c61c88ff1172136a817c77d04e6346c1388caf06061bec136833d2c3a0ae26f2d4fd0ad9378e3da831126524e7a6ecc5851d7d37462e98b869b9317b49e74dbf8c3652aa6d8c5eb1711368e2f3891928da1f1a62ec7ef278e3be248fc91f2bad24963bf8c5d124a563c6cac7ef1df131763fc8924964b100c337833316492f4626185c296e70ebca0697d7042e4f22592c7550e9a60fa116d8eb0df60c0c11697c30e692c2e37c8d06940b6054a0f4a03ae861802492c77f0efa3bdcac787f31df523be30c93f51249217e6be88831bbd043642f810d0b0f1df4b5242e1897254a2086c10d16163742086c5c50b0e36c45028a030bea17c45928d951b92150448988e711ca23f445b88c905c237643bc84610dd64c145b98d011232613c2ae82510946024c08686a991de1aa2170cdb10b0e244c475884105c22f449a783bb03be067404a83d718b92dce48996ad15d5161e1708bd10b0e37445b98de50c4e18a43108dbf1b4653fc6e44b738b0e37441708bd10fa62dcc6e4458785c22f44309860f0c2a368c2c38dbe923b020c48e4de189521242669c4b32ecd2dce30d861f1b7e53446d146778bae2dca33ac4c932250b865858dd110be0b846e48db10cea3794b2f93c719a61d34a778d95164a19dc3828c5c8cef304cc24886485c32c2c6e8885f0cee36fc6a385f10fa63654b70951d315e2c946f28dd91b6211cc2f4846125fa188c3ed8da325d6132417081cd2fca193c36684b10922146a5b9c6f3012a4e62585c7fd1bc1217e42f8de292ab1764825485f8ff23782426c0c52686148c2484677ad72379433ac7f31bc1166613e8b368b0f53446f24517804200940c14485818a13249a084852685)) (q (ReplayFast.packedGroup 6 0x29405785ef1a2902be3be84df040639ac40d8edd0ea621a2052c4df0efa206c76e82031cd61d4c434877d09be029468f8e35015e249448c88ff119a23dc4558461040639ac40d8edd02ee1db43a9874d0b8a1e9cac18ec3128e3c0434084770aee191c68a40a589be1df471a80af124a246447f883f040639ac40d8edd09920294617875310d217145c584df0efa1d443a7967f03be0cca340c70f0d01206e3be84df040639ac05789250a4238d4c25891884071df426f892502ee080c76e80a5185e187c2738e350a623452101c77d02ee34543a994a5040515a637d95ae87331ee49674203815e249426f877d1c6a246447f88b90dd6080a199d313196507fe1038286814b05dc3be8d15015e137c0bb89250efa1db43aa8753014a2b9c55a8ab11b120ccc76e94a5315238d45c58deb123207fc2f488f711fa3b0c99f89330ad20efca71873f0e921ec41c1842d27620e6420782731a3d0cce052877d09be2b9c6c480af124a1db43a985410a6238d40ff85cf29c615a476140a589be05dc3be8883014a1fe46f540a582ee1fe426f8177124a1dfc3be87550ea62ad4558881b294a05d4b6385c31c6a2e2c5ba97f50666133c2308cb3014a0e244a6481b815e137c492877d1dba15042988e35123212ec2e788f711c216ca0ffc0af124a246447f88cd08c2137c0bb877d0eda162429f881b03fe538a406c3f729b51d0e5b995388d4f1cd4078853a8d2f12f464c40af95ce02ba283c7872a3d0d6e3058b4886af37ac1ab8d88815f05dc26f877d1d3a02bc05e87fd02ed084e07182d931dd02be49284df0efa05dc2988e350dd6149c735869f0d423c0474e8651015e07fcc4988b5116223c4464821306b6347c1378c4686b7249426f877d1d3a14c471a86eb0a4e39acc4988b528962324478874d28e208845588ab502ee606c1179651289a36241c48d0109be1df474e87530e9a1d2429f835b1d86046c48942138e863402057c4df0efa05dc49285311c6a149c7358e9d0dd61d3434f86a11e0251c438b8ab1156a32cc37d96f30e6a0bdc12d944d015e080ec4981ff8bd22e2a057c1410efa137c68f871509721d340bb89250d3e1a84780947104421a5c23b8e9d155e2acc35386a50eaa22d445888f110e222f45758507015e02c44068c2f10b2084c0ff820304720b2c094839107b60dea34bc6a11e021c5c34b466d837e19b23d3c73f0f4e538a57ac6131cad2b9e3fc8176929b025485f4947ab6e2bd4c8a96e5317d24f604a9338922716742bd490d921a2fe430c8bf6921b18843138e6c9007077c98945698b0624da2acc58d0179139e489930511ce1ea447e891889bf1fcc0bbc4df02ee1fbc2ac958f02ee3bb46f48b89079a243449281770dd2563c74d85eb0eda1f1c4a088fd09a62bac107856904f2139a2acd58f124a05dc374876d07821564401893d1d363b6c2e887c7127223845c498112fbe39a428f8e32927b1fbc0bb4803ab1e1df49c54559ab1e1df42ac938b02ee1fbcac78803121b14c47194803ab1e3a6c0bb83c1124a1ba43b685e708c21f1c4a088b710061b2426b48038eda2494ac78e9b02ee1ba41e085e70f8e24e499f839d2b1e3a6c38e817707822494374877f0eda1d4c1ed83dd1b0e52945c48e333182368c3e3869f1282594411685699ab632c22acc1770782563c49286e90eda1fbcbb28d1d30ce50644a28db10f8d1406230934489cf1becbfa83d12fad137e3fd8176867b182430d8eaa866f17641e3935683771e5477141778e9a1df40bb93c71e0506e6304920882ef1df40bb8d1b07da1df40dc8559195d06e63be84e7185605dc68d85011cce02c44928e9903720cf476c8621100638c437c84df1bce1c4c3aa874d04f20f44bf9980b11ce23ac40282f710ee211c4a882b7059e06ecac383370442046c1be8d848ab31df42808e6709ce30ac19e8ed902ee346c3da89250ca26022280c77d124a3a6419e8ed909ce30ac31088030a4238c2273c77d067a3b644928e99037205dc68d871309be379c27387511cce1c6c28085210efa3a640bb8d1b0e2606e43da89250ca238c423085cf0976202445884d68a031bac3768e3127aa32ba273c5410f6a194430e84bd0a0224343768caf04f20f449d084e71b09140625e861d0a82239c6e885ac867b1df426f8de702ee346c0dc87b51d32249432887530a0238c423086eb067a05d4bfa961b195e399c5c380950972311c2f4982a867b24943be85011c621bac74c846102ee346c38981b90f6a194419e8ebf0ab218bc2ed8569268a399a2b4c77d1731156671886eb1a361ed43288eeb0ab223dc62389468ab330ac71886eb1a361c4c3da8e990ca2246434f8ae71cce12e4ac98629121a08844a79819127a3bf219ec77d185624942808e310dd63a6423081771a361c4c0dc87b50ca21db43c686272bc2253c4a6890d119212e47338ae70bb60cf2280c52109861df426f8de702ee346c38981b90f6a3a6449286510e9a399c2ac8175314a4ebcbfa8eeb1d7e529c65785850f1a14fc59986ed129e25344868877119e15a423b84790a023bf416787172ad115663be81771a3615646158e67170e1e3432ec1df0cb90cf629f833c89bf1df4592877d02ee346c4928c391c62137c81784b9128d40bec7d8e5d912a619a26fc9250efa38c43758e9908c206e432887531dd6) (q (ReplayFast.packedGroup 6 0x17141e3894d1d12621c75596b916e91a3e60d8b7700aa374c1e3839b28322514449944b0622247c64d894d067a3b2413a8b991dda1c9c9e98eab280e088438084c30e0e1a3a380cb7700aa374c1e38e230dde17b43e387751dbe1c0410e8ea08fbb1e3431387dc923f306c02a8dd316ee253448f8e8899331e446804bb7814a1efc36f84cf31452b9e3df98ab0b85254e02a96e31ba5245602a8dd304e6253419e8ec9122a2254a0c887712a62edc7768b731cb202c438a82cf04462b9a5dbc33d1d921c4cac38c9926992dce434875b28092c963c98880867b0cf45bb83b5100a1384744433d867a3bb41da88050c3a396474497df0a42388a270c5d32b4d030626580c10a350cf619e86cd09c24f4c75544e1867a2c9477587031c460ed4402854309c11b16139956d28f64c6219ecb251dd62dcc02a8dd31b622edc36284bd1cb253447448eab0a8261bc6b8954b1836029419e4bb79b622edc3298ae7aa5e3b9219ecb251dd60ed440294d10f9a0cf45734bb7876a20146e88c1b176e16d42a08e889ba301546e996b931e63aac6b8854330dd36c639c8b251dd60ed440280551ba63a243bc8edf16ee0efcc0885d32b4e39642d986c90d8236c4b4e8c9a9b631c9402a8dd30fce5344a9787e1067a3b943cd8c1b1ae2105468782f905952c965928db118362dd402a8dd307822abcb5c98f31d5635c4c438e889b6301546e98b75076a20145db8b250782223c9a846bd8e8a1cdc39e874726911386bed8b7689b3138435e84d8993f195c32a86b69933189c72c932b1d55311ea6f84c30be662525b9c70519350ed65b98eeb0e0a0ed25b9c0551ba6225c1e08b7330ce343a5b9c0551ba60f043e1938b126a35c41cd965f18352a261e286f104e2225c4a185d90f8e1cec1cf48158dd61dd42ea87c68eab194437584b910290ed644b8c9b00aa374ca3f8d71076a343c49a8eed07c6551a1dac89700aa374c1de986685970fc4a47822328f60b2a1d9c265043d05de1908283077101560bb805507a63baa02acb7500aa3744206831507721b742d1805482ef01546e88177081a55ba0bbcc992715015664f8a891ba21d5462383b5062a0ecc1c18d71014a0d04b1891ed02ee326c68782f900aa2ba61308ae880ab0154abe94c28767311c6e88315076e0a141d9817719361d541da8d0f05f207dc5448c1b16e65fbcc0280c7193e0154771924a993f37440bb8c9f19352dce0bb8c9b1ba22dcc64fc3cb2bba3baa5b9cb73188f1d540fb8c1b1ba2311c0bb8c9b0f820c541e995cd16ee3bac68781df0f661bc417c91ff1f1647e47c683a30e32327c46f8b351cb25b6c7644c9f96ee37440bb8c9b1c465f5404a90828eab36c45448dd12a7a4e2c3aa940299333744aee4a8998362ddc0ef81f71ba2311c5448ec923fe101c776862124112a2e25d8c989513374454487650dbe170a544cc1b16ee077c0bb8c9b079207dc6e895cf1a1e0be4137831b188e2a241dc84071dda1c4c64f8b351c46605c432903110e24fac54550318dee4e2a545cb3516ee05dc3e086e7318e2a2a64fc7170e363b9472c878b0c52327a545c17719361f043738b350992388c72c80952bdd2a266e88a8b15125b02817c0a5068e0d0c13195509dc73b8c1148137302a4c5a771c4451dc65fbcc0291c703464492771d12d034647326e8cdd11dda05dc64d87c116ee0f2477183af074a10342058c1b03ee343c0ef8fb705f2492c95692a32142444c04a80b11c46237c72c4ee39ba24f7c776491184de0be44884dd18fae5afc9c54c998bae16c4ae49312988f311c64c8db187a64e2a623cc471a1e1c9c1ed87e69a031c349d44c99988e343c3378d7107d24fb47764c4787da3bb41f28d710f36562a61cc4cd08b525361f7894d1dd92f2e20693de929b0fac1f3894c96e72dcc5bb4bb7ad720cf25b9cc1b03ee495a334c3d12fea0c54ad197f729f5197603e802a82ef197454586fb07a22a245b981771d92388c5bb85d72fea09e4beb821d1dbe083c37586691d1119765bb87191dda1c5c772878b0e36396438e8d0f2a720f6cbfa8bb71d9205d432e8c1a976f1c6477687171dca1e2c38d8e592a720f6cc59894b279a60447444b738df60f44a9c97f5062a09e43e08a8b15125d0c5bb8ec916e63bb4c67840d183607dc0ef8bb72ebe3edc1e68eea976f306c687808911be033c72c861f27c92dce37d8a8915160f44bfa80a50f822dcc3c5878d0f1e3b947558d712d2e195caf9821730612dce5cc8eeb2ebe517c2e28b7297331f5c5bac7c327152dcea9c97f515162a24ba18ec907b609e43e088df2772396425b959c964b17645bb481b87a2206a575c71307da1f72573c5c52b4e3a22559c7bf30a522663a4873f07f22264a124aaf955e0f746b84aaf926a0f7c687494d9a1e24d46b849258ab23bb42c28ec09227075404181d891ff643459583cd1bd523c6052803b00720d1245ed45b28ad22d60528067007600e403297b491572f244418bb4867302941a08339068d206e0528315281205da3d3cbcb11062eda3becd611106370a1a4c04306911d3e6ce904b1b551d0ebe387e88d031a849ce44df8bca45fa199c5430b69080e25e935510864f3499185b50e9250920bbc7432fe90296ac780a509be1df4bb28e9c814b05dc3fc80a4815f1c5ca9240a589be05dc3be881b1dba) (ReplayFast.packedGroup 6 0x40cc1f583df17ae2cacb9c81871f8d4bbe1a587590ece0e047c4841d03425d1a490cd1f0e171fe468e428f8e160a3a426d47d13891c2e4ff892126ee077c994428f8d1e11bc36f86550cae1964147870b25de4dacb328921046a21345588a9b154651f44bd949914ee29043ba89c5122a2be49ce52ef8d1e11bc32a86572e123f1a385c30701ca1c2a147c68f08de195432b92ef051e01bcbc280ef1f8d0a3e14486e1300a0a3c1c7832f121e3ebc9b597a10eb21d9c1d293189f5f3c347d9828d1f5d0a3e37093a126d63c347db828f1f654bbe977932997164bde3fc8b88a5df1a3c37086cf25de0eec1e68cb3057a0aec19a93291ea2064c78652ef8d1e1b8432a86cf0cb64bdc99492ef04c6087c19782baa65305943ac86e10ece099cb44890f080a5e8498cc1bd07014bbe37086cf05724bba97bcfb707a24bbe65992618ff232c2347d2610d1e410a976cf951f2e11047c652cf84be08ea95ac4b5193d4a7680b84451f891a3e896868f2539498632b865b256a44b40768159259e096c11d830324c20f64ae781bd03e549863479260a59f4ad489681590eb21d9c1bc81c52d114b26177841ca56b1d643b380ef25924ad4b90837ca5931d643b38379256b1b5c32a86cf0cae1cd4259825f0d6d3f2e7f88fcb051a3c62347c03b08de1d643b386550cb61d4495a8343259244b4130821f06060c2c48783790d1e04d417992cf1d423f1a967d2cf088a401a967c4371d424062964d24b04ca3a8295ac6d70caa1b3c32d8fd7256a0ecc39a52b59fae1b5c367873504363a82774cee903d22e122b9c6570cb215cc248468f8cae196c493912d2e961d643b386550ea23f5cafc834301ee17dcb1c868f29891aa633f86a8a38f3f2432f8fe48bbb17742f08e0888df19548e3846f24ae44b432b91cd2e961d9c3a88d15256a3f5c130834302ae513295ac46f256a495a95fc15903e54ad6896929d8ece1d44946d73b068949863b387510681495e34f924b8dae1b3c39a51cd95461a8455551c3b17638ca237c69f0dae1b3c2378734a2ff32c43508cac88df099c8bf87590eca195432b8659239a470c72c8d1518363bfc293944d0a6e14c42478e6902d2056c2378e330afa5d94b788ec0a39b19548e3c6571cb23be28e1caa50d422ab28c2ce970d423a6a8bfc6550cae3bec78086a11e0544b63ac87670cae196c1bd89272c414496b8a8faea1bf1b8436782b906060c2448750cb95ce17fa85fcf570aaa3fe2802d0051f8d42f673b8e410c2e3a0a818d7531f6e3ed421a8fb29faf195432d82a31f17098410f4eedadfa3caa775c1f306f207141be4ee59fae197c81c40cd89fe0332771c0ff2e993b268048ff708823ee2763cf4b20660b247f7431b86360152755c7f300a93a862598c9e9d130c1cc7f4e599cb21fe47804e598d421fe477d4e2197122dfc3508b8495e31b5436e873493e75024ad0478ba30a1f6c8c0470b8e3a52e234bc7fd063702f47464235880a5abc3d080130636528c71089210f8252c472c80a52be6531c11a98b50a7a2bc4a5793f32b420cbca9c979d04421c2c3f987f913e6347c76e8e9d1e0209bc387991f0ca61e1434b971b1c691a5e46f86f91cd649f434b88e70dda241c77d95570d051c2ea57870b0fde5d9476d8eff19623474c4b865304de1bc43878697238639a446f8e328e1732bc77e8e99170e3c0c76c8d1b0e161e2c2e983ed28de1d044398e67279a237cbef8e309a2b4e2c3fa8d150ff63c0a72cc28502e25e8234bc6530e1a1a5a711c4b1289a16a26e9c4b12865137e26f82bf22fe177c7404dd1817a0152504c86710e5004e50487c3002663344fe8c1b8ff22aaa504c0130cde63341e989fd1561004e20293f3002652c412e823b28420c6c052940907a627f44ffcaab0ff22ac24fec7f30fde2a9a4f9c7f3080a1fe4b578e51196527c618e9330936b37444ff89b50a4e27ca4daca091ba227fc5068dd3136a306c4fe49b5941237444ff8a0d1ba653bc4f889b49ba71d343a98c9a93e31874b5c8a10936b27c42d58a090032005c4b0973103061c144da8095212d283602e80610b49282650687f9141137463178d709b631e642a28c9a873b13241ce4d7180ba01842d4471f8e3e1e5cc414d0f9102644a680d6e126825c1a284d42d0152142265fc0a5042e5a5a64dc049009a160260dc5f129d250ba3a1c1752fce1d743b487429733028405386fb00fd2dde07b957c8133013404c4b758e2a0c441ee879504463264481890b2646201c443948f275a4eaa153c3c3012a0a9c4a945db8ef2176cc2c42cfa80e5ddc1674aaf83ca49e24a9c3c32a8925361108cbe923f519c64c420387c2187c10184bd04e663942da843b256a239a165c70f0595245637883cf0f8d1a3e1bc81cb06f91366312811d23d10ed625e904b29ae142a1cec7250a350cf62a197f0852f434431b90d480ab254c3478eeb067a3b2402a94df067a3b2402a84c30d1e3bac2f98ec680ab1a3c775870516ee388c3478eeb0dee3a2464d80551ba60f0c13883b508ba118476f9675041e0a5c432933f07390ed65bb83b51d1217a464d809511721362440c4a709211c061dd95548d1f2ddc02a8dd3078e1a3c5ba8aaf31e6597ca978d711a1e3b94139870f0f260b2c22188808d1f1a3c6b8954316e91a3e60d80551ba62ddc3478d0f122a)))) (q (q (ReplayFast.packedGroup 6 0x88c04c90091dd209cc32a8ef506a63df41a687670ea20eecc87889510d60e14780975f195a0be43768293041e4a321c2c657051e196c1608241052a10647f182231faa3ba214acc290ece1b841db829507a6195c1118f01051e0b043fc8e20852b195c32d828f0582090404c8fdf07122e2461497f5268a1d9c3708c29076e3f5c32b865b051e0b041208fc9006602647ef8385070e0e241dd82f70caa257454e8ef5194e1c3c3c983d304de51bc77d887510e61bc44828867292a1a1c14a849d0122582a4aec6570cb60a3c12080991fbe25742228fb092bb0a3c32b865b048203b4186807504d23fbc4ae91c69853195c32d828f0582090404c8c291fbe3f8c20f83a503823f8421b8fb098534d141608099051e195c9a482231546408420f8c29170a40240ef83531f723df40ac9688a68b0b0404c828f0cae4d149a4822315464d5c810841f1d923fdcb6682c51e7d4d5e14782c101321b843b383b9083e4d5c7f883531eee071482153578cae088c17c97f519594d560e39042a68b195c32d828f058209047ee86570cb60a3c16082410132110c7ef4f59a00e3ed40c4973f2dda3d627edcf7b06a63f827eac6570caa3bd413983110dbe1d943ba86e9282617142dd828f0cae3b5c2e893449dd304341118cd886af0d5c74e4e298f261c3c1f8977c9c433bfc6c382231a39026604c895d051e59aa6d1cfbd1f6219fc7e3485f8942128c81b468f9fa25dac7f240998d1e0cc404c40e98cae196cb6a40998d1e03a4714828f0dae195436786570cb61d4439a966b04ce03c47eb823d1b461f34aa8885f02d2191c54f91c7224a3ba433f8fd301322a3c0f4897a90bf0a3c71486cf0dae1cd41338da32aa25afc3478fd70cae196c11e94790eb259ac07487670ebe19543a88fdb2f9a38840a0815b2e1a50fc7ea885f1df13f56b87972d1faa449481b90351efe190c0f384a30f5215940894da38cae0a3c32d8e290d9e1b5c39a8267047a1a3c7eb966b01d2195432c93551b46396468a8ef91dfe149c7ea91c70cfe123c81a4fd3a06a197c7e953559fb603a2347c6cf0ea21a3c9a6c7cf1a293f5632f8fd50aaa3d4a8c2cf1f1e4a1554783468f9b4603a4714828f0dae195436786570ea21cd43e7853104ce1a3cbe6955102c23f6c72c8ef908c23eec21f8f5a9fb7195432b91851d25368e0b48e29051e1b5c36797cd0e691986810979881d338a481e828f0dae1b3c3a8873501e259ac13386612ebe1f3cb5f83312aa23dac7e380e9209e15544e3cdb70cc7355c70c8e9a81d3099c714816901d23cac0c3897d12f623a2330ce290d9e1b5c39a8267051e59ac078903d0caa196c9aa96f3043e3f6c9ab8169269a2a7c55a89c70cc61984a3083cb0a6228a46d18a5ca6af38a436786d70e6a099c147966b207a195c32c904f1a2a0e4c293816102b6123c7b58f892e1a41142aa85651ced4d567148657051e196c36786d70e6a099c11e8fef2cd603c481e9349270a3dac9a6904f0aaa4d1467e534d9c521b3c36b873504ce05a498c534993de2a9411189d8a68f44947e3502182da05c49e04f5ba04240742aa8f5aa5df1de497750bfa17e3ff29a2ce970446355a994c4471f75470e0e3935ea2ff03b4b324baf998a0f9c5d74eb5851e1b843b3865b0cb2275c66289d907ba33649dd83b89c53195c32a826b051e59a435b42bd9a7e382471988831b3503a6074978d26c10a3e15e8e29051e11ce75a8b88884f1ff45c4428f8d9e0a3c3a887cd0b8a5d7c32a94ef0be22d645728b71167a2dfc3bc84bb0de65aaa15ece29051e195436786570cb21d4415e94ef0f9a11cc2f884270e66149c29b8647207a123c35d9055209e41142b090bd1d6e118470a4f8b9f1a3d3e0c38f4e884f1b3c3a8972320450af615e84271f16408e36b86cf0e6a3e6614890429f170af42138e29051e5d7c3998fc7088a10cc0f481df203240cc60f840f300939861348c9e9c530af4147975f0caa195c92b846f1c4239847c584271c5207a4b8c91249f170a3cbaf8f8b0cae195471086590ea253bc8c297d508e61a3c23080951e3d3986367828f0ea2495c3e6975f1f16195c32a8e210eb21d9432c8ef51df23e64a7785270a6e191cbea868f091e39842bb80951e4211e475b4f998ffa38a27c5c6550cae45fc6534e298caa195cb04468f8caa195c8e18e2888df195432d8f8a884f59940fe815903ee01c4b8142bd81e201bc32b865500da1adc925428f857a0a3c55a868f0dae1b3c39a826707224c62147c68f08de0a3c21386550cae408c13586b706620184b7685111f31408e1989023079a25f4288c6e10ece5bb41db88fe884f0af4213828f0d1e492c07482a905ba6014ae783d8884f0a3c36b87670caa1b3c32d8751068e57e439a429184d63a82147c68f071e3a8432d86550d1e0a3c1c78291043e0cbc2b4833508de3cac7b590230326109c1a58f6b20660d9420e8f890342144215ec68f071e3a82148c68f051e0e3c23782bd26520cc47508290a6731fe4719533187820f2c63142919e563f6c811829119660f046315329857a1d9c3a88347051e0f6298cc9ff289a345215ec6e10d9e0ae439982bca5df1ba46d14ec78ff237a215ec6e10d9e0ae4181828f057a1a3c19890df051211bc1a58f2b1fb63fbca3c8f6b2bf60804428882f10b6089497783651d8e) (q (ReplayFast.packedGroup 6 0xd0a17dcf5f029a5cb4124822100863f44100822510ba216c42988890d1e0e3417d84b50ffe1a9481e44b59cc212d43d6903685f709240688eb51fa208042218ff9088a0bec7dd885b1aae08947bf834f02b22146b8f902485f7214417d88891d6a3f440278249088a3eec5028f4101a63c7c76496d3003e0e341a58353069e3dfc8128159038a04da502c8511d6a3f445028ec9851257ea502c4451f76214417d8889009e09245029025069e0e32502c1c705b650542938a0485f70bec75ace891ff2035c06d84351e823c7c80e82ad2c693a267eb843920390bee7e895fb05f63fe472cc7330f5640f2710c0790cae1964bd684ff0a061aac81a4d83a87e40d26abc24906a6089265ad02518531d6436b8bafa0762a763f489ef8fb602624aec3e9196924f632b865b05820b241208fe4920b035406e8f3a8ddb5d44b2a9006869b1fcc3fa8ede852b097c750428f8dae1b8405fc04700960bd204cc295017e0f9404c80bf07b60a3c75a8bae813302fc1ed828f0dae1b8432b809926ba0bb4181846e813302fc1ed828f0dae1b8404c830318520bb204cc28f01320d341c3924a813302643b38751068a0d0437680bf07b61b5c37082ed05ea011c57f83b290eb0f9c1ee8bd68ddb0a5405f887507ba1bb243ac0bf07b63942376c0bf085a0a5405f83db01320a3c36b86e107ce0f94219843117ae33647da8ff1070e0bd47ef81c30cc30d547bc43b3925e0f6214ac28f052a0a4c6c44295817e0f6c36b86e1051e0ecc1c38295198a0bd404c87670ea25d7c627846f0dda10cc7da8345162a58d40af86611e311bb621680be8cc302549c694ef1a7d0ece05f83db051e1b5c37086cf052a3314176834d0e690a5614789ed13de02fc1ed86e10ece59bc1f583b920422f0205fc295051e02fc1d98d750ffa361a14ac28f017e0a546c443b38d9e1d443e683b30d3e0a3c32a80bf1afa5d7c62786ed0be253bc6b68d3f1aae24f458a43b3851e02fc32b8d830caa35f404c8d870d425c2c80c87fd088a35d43248fc6852b0a3c05f82938ff2361a05fc3b3052602fc66c8e191a3902fe1d98875017e0a5418183d8876721d468a8875017e0a3c1c382951fae0a4c04c87670cae19643a886610a4e14dc24789ff120a34745568eff060a0bc498c83b3068a057c6d149058132195432b8e5907124062330c733017d0ece61681df17110e1e32b865b04b608f2178c2f100960e1a1c2c3851f690e1e36b86e1081250d417840bf81320a3c36b86e1120a495c54e80bf083638844ae40bf852a0a3c4829257153a0e9437086d7296e1d9c04c88f105e202fc32a865b0ea20f443309005069a0ecc17783452c6a3a241c48b89185a32c40ef83869d1302647e592608cc30a541e8828f120a495c54e83a50dc21b5ca5b8767013223c417880bf03ba1fe404c828f0ece195432d875119620e1c1a283b31f590bc63b38660817f21d455886e10dae2414a5b829501320a3c32b865b017e3a241d2902105da0bc4764823d01c201c40f94e8987a232cc5c58099051e1d9c32a865b0ea25e6461781df070e0d1410f806d00e207cc7c6438786760e1cb1a8faf1c5b038417943878dae1b8432b865b05de08f4036807103e64bb205fc87515621b8436b8905296e0a5404c828f0ece1b3c3a883d9017e0d1415c96ed070e106c7ce43878dc21b5c482887501321d9c3a8828f052a2ac405f83451c420bbc1c382ec9c430a3c614c34d24950e1e37086d7120a52dc04c81cf070d02fe37086d7296e1d943b386570cb619649ae833b05de0bb420d80bf039e0734afe438795fe3e74172838695ff00e432d8659010603e40154a9d8dae1b84176834d206524861389412920b0a4c490887590ea0a5414983d32ebe026414786d70dc20e2468e8de9196251fc44a886b153a0d34399890505d92a76baf8cb107a637a41388b89155a195477c80990ece23c41dd86d70d9e1d4439a8e8905ee3f5c1829719302e0d1471984450a5e4d1c0af807690eb0a541e980990dae1954367900910ea406439a8fd72e325bfc6ef8e191df121d61e9828f069a106404c86d70dc221d439982ee93b33864734487585b621d24aed35505dd241617788758d9e1d4482181c72e4607da288c1871e210d3632b865b04be08f214ac34d203621d414780990ece1b841db90070a22195c3a888f106820d0c810935d052921d643a8f7b0132401c147841b038a11147db48758132401c14787670cae1d441a98fe126ba0d02288c04900963f6a1d8cf751f1219fc7c043879f263db41a98f96869b0a3c32b875101321d9c1a0935d05261b5c37086550cb60d3402f804713b2087c18182ee869b02643b3875106860a4c370834d076e0e1c3e183c1266214442b48cd8870f1d9c3708293069a0edc14786570ea202641a0935d0dae0ec466c8deb2ebe11bc81882ef05da071c20d434d869a0e1c1d8ce2d2ebe64321c3c0990ece23c414786e1070e33641d89021083d0e1e04c876711e21d441a180f92782020c147865706824d7436b86e105de0bd423783012ebe37ac5c58409185e2ddc17981df1eb20e16b828fb0869b02643b3875106865bb41e683cb15fe15a4572429596ee3f6a149c28f0cae196c1608241052a10647f182231dd20a4c80d83c1077a3c04baf8cac8527195c32d828f0582090414a84191fc6) (ReplayFast.packedGroup 6 0x2460488fa083db3a7c5ad85e51d4903362bd85810962123a048c6df0eca02442dd903b00023d7c3ac86d701f212040668f1f2dda01f4024804d293e326c0c18f7f0a364f74428945b14c103360008f5f09023d040698091207240ec12180ef01e23eec7fc81ab0c6a063c710881f103a205c42480cd03da0544805424380023d7c121816309621b7c3678091011e13f42408f4101a601e481c903b0dae14ec27f851b0ae63dfc0d880b5103a212414781fd1f750a3e31a818f028a07b2121c091207240ec0008f5f0eb21d9481b828f0c6258b4b9d8fbb0af6063c5ae4091812240ec0008f5f048618ac31d8fba8c57058c9414243812240ec31b9036812340ec2c79037051e00047af87590eca1d9c3a880910b562b9c3448f1f09023d0412180712c7912060238afe851f157c2b082112069090e81d86570cb2090c35d8e45092a140c81a4243815240ec0008f5f00721b5c36f84ff0a36129c108970d109e3eec0d58e2111da18aa108c6570cb22202048c58f206e40ec0008f5f0eb21d9432a865b2e7617ec2408f7f140a15ecbaf8f1f008221440a4828f14c62d747548c8111b602449fd82430422087c7e8458f80023d7cbc88fa0890313d42fc436982be039c0fe42d7828a5cec7bf428f8b2615642cb425180023d7c01c81a703563dfc7a080491dc507d60e081f6826f196c32c80370cb9002e12d82d9121d000600081371f750006005900b0cae196c0008ff90016110c805400180023f944938cb4826f002c222900a8157095c12988888017002c7fc80ab265103a627f847a819b03ac0728f1f1e8207d403c809681573e8407781650eb21b5c066400b9f421d6436b80f1001602ac7dd8165019b60f449e40ab9f42061c0c58f1f0d1240e2005cfa102161d9c32a865b0ea2002c78f95f905ba0d1a005c0f104ce3e8400588170eb21b3c3a8836901563d0403c809705120c340668fbb02ca4dac0e0884503fa0a3c04c972313fa5132066c3690016205c0558f4100f2025c14480f104ce11bc7e8830d05821ccc81e825101d220a401886d70dc2052c08780f51efe1a3c40793fb104220d414d82d7019a0bd2055c3690e6640f47d0800b1052011c05580831fa209442408fbb029658fc087828901e603d49e08f7f00ca51d40e4868f026e084c160834b0d4a3f92240c165037e5a221b4c0f11f42002c41487590eca013c06c80d3021e3eec7a080f301ea05940df80831efe507c06481390c9a144c2bb415785b65e0a089c58f022503a6021815701d23f9217dc165307907ee070936a83eb195432d8289051a58647e840cd83420bec7bf98011f4102ae02382670016195432d803b043e57e419782891e3e40740c9963f02863e847718f7e801720c400580e906d20d8c1a58f7f10be4092005c00b1fca07ec7bf8143111600c4021883116ee202c06880f503ea0b040688831115212c425384b3206e40d481e96730aca19fc0d080ab090203347a0400b9fca07ec7bf8143111600c4021883116ee202c068883103f62ddc7bf8fe510ba22a40fa84b1094e12cc81b9035207a15949bc867f001611fa0facfe503f63dfc0a1888b0062010c4188b77101603d43ac87670ebe195c3a881f5206e5c34a1f90352c9659cc1aa81a1204a0bec7fc80dd0d4507d67f281fb1efe050c4458031008620c45bb880b10b605a407a81431252048c0d08355204a0bec7fc80dd03ea3eea5bbcf7f0cae196424b8291207a127481a848f0922144c2af903b1e8206c44944a05892e1d643b3875f0cae1d4481b849b2e1a360a42fd747036640ea0fdc1fb1ff2056c42f97cc83f71b5c37082f716ee0bbc072885f02b6281481286e10dae0bdc5bb82ef039e04f409b801f175e3f9412380430062195432b81fb1f76052c61441fb82b6217c50290250dc21b5c17b8b7705de073c09b801f019204f43ac81fa975f1d6406880dd01923eec0fdc51303f61934a274b77940a40945bb80d101b6037406b8f1f1f763d0403d81c5018d2dde7f2824716ee28148128fe5008600c432a8657175e30a640584970d1e5e1481e4baf82b6052cb8f8fba96ef018c036806f109e4ca2502c3db1851217e3ac86d710be0d9449ecbaf2049222e123824b11133fe4399903c90bf0d2c4188f7f028603d4091885ba07621462af86570cb2158c2b390371bc240d217dc2fb1e82038c16d97831f411a8e9b58fba85f706840d18fbb02ca5a2216bc2670cae196c11e82d7121e0da416c834b204a3dfc7a081af2e8d055e02180411fca0da47bf4001800203b40ab834b06a63dfc0ac82fb03e5055e72c815685f707140e19025127a3d020abc0ed070608843ac87671d121ccc0ab8eeb207a195c32c8d7f0cfe40d42538491091e149ca688055044b1fd404c415787061d9c3a8815f0689000612480430caa196c17d81570d463964428838d1112222c42d8225000208049fd8fd12bf23c7c06988539e82011c57f8fa090a305040a881471f763dfc07687590dae40ec3f080990fb62142352c0431fa25cdc100950e8d470bec1a58353069e3dfc8128b7703963e820abc2fb0706088432a86571cb2055c7bf962106a61ccc81e8d790d4635fa0abc0390092055c3478e7920790bee17d84451f751a3e24b885f093a15cc81a42fb870612d417d834f204a0d4c7bf80ed2e4112d63b387511fae))) (q (ReplayFast.packedGroup 6 0x392a04fc4811e15024602980d901aa078c0488f050e66002c7958f1301463c8433f809f1e12044478541218ace3ca2088c00101463c8422684811e0e3ca40d38567289224a204fc0d90122078c3998f2b01aa3c140058f1301463c8433f809f008e3b8c088409f8002195432b803b013e2a4a088c09101b23c2a04fc65f1e21024632d81e30caa57e406a80010cae1ccc04f8f4b1e6e197c088812103ce012c1c38927069607440488f3083a33cfc7a28f4303ba00043ac87650caa3cbc2be856508ca06947968c072dda07420f3c0d5013e04847a281111e8600040f187331e96196c32a95f91e6e197c32b8f390cfe3bc439987a91e9505863d78ef08243035404f81111e8600040f187331e96196c32a95f91e6e197c01b80d10cae12c40b08f2f02423ce433f8a9511d244b479e83531aed058625881610002035404f81111e8611340f187331e96196c32a95f91e6e197c01b805301a21d6432b804902ba01dc12d8f390cfe397c0f393c7115a3d2404c862308fd079e42c976a82c3027c08886d70dbe146a090c04b070e23a4896411f809e014c08f41118002078c39980d5013e3d2c32d86552bf23cdc32f80d1009a0844253810f1e92048431d8110824303540f1809f00021ccc7a5865b0caa57e479b865f094e043c7a485731e8a18e47a2800102421554b9d8f2c824319542938e8482233d2401b81dd0eb21d9432a8f2f0af6069c474912d1e7a0e1c79c8353177635bc0e9851f2c65027e04f80a38a26043a04fc6cf03c6027c16e87510d121f5400080472dda1d9436f85bb012200dc03d93c101e6002c399865b0caa57e402787590cae160405184ff024205840888f4d1ed23d4c7aa8f610cbe19fc2b38eb082c33e1482881a703d504460278053000219542ab818b0222209c41588a71146058473d8e910baa119a0b0c00108ba3f4c23e91c682433e2482a8f6b2dde41140d385672c5d028e0f1807b01a2032c18192ac813f01ec0f1865b0caa57e4068875901460484a0580cb05b63db404f88451fb227bc7e7410f8cae1964355409f8002058432f807b01a2048406581e32816011c01b93c100161d643b287670caa195c3a8865d02622b9c42282110132027c0878f691eaa079c7b0410f80f6000432f8047006e4f04079800b021d079ea1d867f1d9d027e04f9734821f013c087882b10ae5dac7c9416183c601ec068812101960b6ca0587330eb240cc42289ef20a90486051807b03c61ccc06887590dae3ea40b08f8902421fa44f7903282c3196c0f186552bf201ec05184ff0a26034400580010eb21b5c37087670cae3e4c7c88f6d1f4611f410081210cfe22b43f483b91f3a0434431809907f24de2090c1cf05b6031a051c0a3034e3ea2051c1e300f6011c01b93c101e6002c027805301a200040b080cb09fe144c0518fed1fce11342b3811f83ce0482051c7650ece046c08480f303c6013c068836b2e26047c08983530146099c80b856720190dae0298835113e00047d4979b1f45089e226847a82c3078c03d8047006e4f043b287670236042416d822701e6078c0058047009e0344b89811f0abe08441b5835506a6409c804967304ce05846e9902886d703cc7f18fe706a259cc7ef8fe904ce028a113c1e305b60b0403d809f008e002c32d86552bf2014441b886306d6089c7f184251fc1089e32d86552bf200dc02880d106aa0d4c7e790090402099c3998161044e01dc81984a70cfe409a1b5c86306d610947e782151fc50dae7f082151f990b5e430811e83d7046c0278053000213fc28982d72082048422681e7906a227c23d41e381ba241457f807b03c613ac7ff41e381ba241457f80470002078c2ab8f572dda3e520f1c5c501ba241457f851102361d643b281eb03ce078c1b58bfb2c4621a428f851317f2578c5ed90031ff616042ea975f0ace39d21b5c047006e01ec9e0836b1fee07347ca436b88565d547f8836b06623d5a1b5c11b0eca1d9c085836b02120f740b68b1a8a233ddc0488f9482af3c6c7eb85111ea5038e071815696ef09ac98a465d8092197257fc0dd01b23c52531c04500863f9a530c85f208128160a8901092d33a1c3508e84927b413cbab90448cc33f7c3309008921f64842f585d116b523b602e81fc91b709ac9c248a98fe625da445c4ff0c222fba444c4ff0c225162440cf210a063ca2000d7190001217e82485651f09214e07382f290a317340f6468fa66624a22c7c58f1bee17646f8458f8bae17b472a42d7a0a241042b38f8484a35154a2c41139f0e044c2b085631f01044e81f85671f0502ae0ac95c28123012407f81368003163c0008f5f012203e47d040919f4240dc12880011ebe5cec7bf81192e1a084481a856502c2402c05596811f761a3c5028149008240e4048862f0902214c7a08b4b12d203540894251812209443258fba84a300047af8fa12f2212047a082d70d1240ec78f82511c42208446c973b20763dfc4289037012218bc32a8657140a165c3d687a920165c2481e42d780020b5c7af485d8eb21d94024804d0af9216e023958890a700047af8191031e407478f82dd06623fe4220900a909313d4300481f82c61a9625885a68d4704346e084791b491a3e0008f5f0346214a32ec0f7278118d63f887eb16f118c60af92828c57057c9c6428f89ea4da2121c6cf2dd5) (q (ReplayFast.packedGroup 6 0x18744ce436b809a012c02387292686132494782f5081e0dac4ce86070a4e26821b5c6210c2a149c53e431f809a012430f8625150e29e43d0939485b7029437a86b3063d0afe51d87f3148507ae06580230042021404386933102123a0f3c3ef07c233620f1c0a52f1507463cd940482c3047c31a87ed170d048e99581352d0a03149cb411f9ba22d3a088cb270fe6563c59540e98ff22ca204fc7fd1641013e3008bd10bf5002604f8091009e3dc400480e909ea57b4baf860081d3013c7c2809f01a31b3c3a887cd02c1027e048804f1ee2027c36787512e45028e2dd8518813f02440278f710dbe1d9432585310b7614647c2404f80121b7c3b286cf0ea2013c04f80d102225c8c325864d0b76044c07487330a625e7c28c80a281d300043b287590afa1954b858e731d6611842988e1081a30024074936909ea58d408f80a301a24d8436b84f70d9e1d443e68136823f002407480d126c2007c04f804f0caa196cafc9681024503a602780d1293a013c074809f023d058636f87650b7604da08fc7670ea218c41a140e9ae1a084407480012ebe013c00482a9023e04dc7ff90492082035c42f8f472f3e134c0b085550c623d920b0c0011cde39b4450860520a104de26f82bf09f1047e3b286df0b7503a6baf88490011027e04f804f02ca002401b80d10dc21b3c074811f066a046419882b70032007c133852d0141047e0278009013e03a432681110226059408f82a90522492a090c5312e61047e01b87670caa196c3a8811f2bf20d1a08fc00108ba1d943ac857d0dc21b3c15b8263289a291c85f843d1eb503a60689664813f013c068809f2cc9028e7ff80d71e8d027e004853126d101463ac86d70fc20264000845d1eba1f6cb92904c809f02447c680090122000422e86550cae196c027813700a2012c0268f3501ae3eccafc8733268e368c54a404f8122002432a865b01f2013c79a80d71f6657e4074404f8002024400486891f8203e47a885570eca03cc068963309a6027c02787590dbe028c7de8fc50b76160445285670bb239b2074c0010d123f047a8855708ba195416e87331f6e4d1c0cb8b50813f0024068809f0b2a5d7c048800108ba1d9c32a87510d123f0407480f91ea2155c7488b57032e3edc156934705220d12074c0910cae04dc028804b009a2a8479a8da301ae1ccc7d9409f81223e32029c7331f31014601b865b0cb2216a004c09f01b6047cb86821100123fec7bb80db1ffa15940698f3b00a212047ca405181b6034c79d80911f660344000845d217e2d2c0498f95114206fc27f94ea8013047cb86821101d2027c069809101a2000422e86550cae1ccc090800906960e1cb328f711e6a3efc7e38fb11b463ef41aa85651f723ac416d91252f060cd47c58b5e80130484074809f01a6024406880090016599479a400982421ccc08f970d042203a4048804f00a60144068800102c259947df8fb11b463ef4226856508fe58ec45680092ee905860908733023e5c3410880e9013e034c04880d10eb21d9c32b8f711e5e0ec48e1838102263572090c11f01d2027c0698091024244b4399970d04225c2c0898d5e824344b41c387332e1a08441c281e303d604847eb816106a610e47f0416188723dea090c6550cae07447c18f89076204840b041d183ce07420f5d12d070e3cf433081c7283d079e000845d0caa0d4c7f38fef238e15943d78eb283c7057c25a812283a340441a98fe882471d9c3a88344823f0344074949d023d0486000845d0cbe471cb7f83531ee5047e258809f01b6034c04880d10002117432a86571e6a3ecc02380a30e66002c7d88da3023e23a401d93471525047e7e38f710cae3ed489683530f5635fa074c09f01b6034c048800108ba1b7c367865701d2047c32682110c8e3dc479a8fb31f7a3f047e287330016159c26a8da309fa383a08fc7590eca193479a80a30b0103a63ac87650af6027c06d80d30122000410885310242047c7b8864b022603a47c241218002195c7df8f451ffa192c399800b02264124b0784d51c1d047e31780db01a6024402780530002195432b811f1e6a3ecc7de8733001611342b28da308fe383c75888a708c223542c9411f80021d6436b86df0eca192c08987e10b76026407490510fb640ac7a381c70002243408f855509023d9208fc001121a15447d240e989aa15446fd409f81223c3404f8f2101d20446326970d042103a607480911e1a04440e08f0a82233ca43ac86d7153a3c72074c09f1e42024478680d10eb21d9407498d10af503a63ac87670ebe195c3a893e9287d027e78480010eb21d9423b844d013e3c1c07a8f290ace160407481111e16048478281b10a06047a090c567000211340488f0d009e014c06896cd29d613fc08f847b036622bc78e883905ca048c789835326be3c62088c5670002113423b80911e1a1d6436b87650ece1d440d0811f11023c140e381bf0fd22b9c444809881d3159c78380f50002113423b80911e1a03a40d0811f11023c140df8f0a81d318bc78380911e1a00043ac86d70dbe1d9407486490fc216ec79380990aae2432074c56700021134027805301a211748c28f2517ee164c0d888d51e163c1445380e929d5027e7848121013e3c1406b8f151e521ccc7958f0508ee1d6436b86df0eca195432b85030b02146c7238e490d42) (ReplayFast.packedGroup 6 0x194008813b13b627e44c38589023a46aa15fc7fd126a1c9c50389e7063e534453882bf0ff62a9a18fc727063e4f4c538431f947224d44f3831f28fe0e5ea3e89be863f182c2c2893513ce1e5429f8893119e15ac08e965f13510afe2158a970ef2194418887b90a7e1e542c285db30de28844df84bf158d08de11b8883140210ac505423793ca10ac4f44123a7ee048c33783d313fd08a64f68a5b1556220c50741858de22482091caab13da22d470c8315141d004e49a82bf00ee0c7c52d8397063e061415f80770026048c52486191489048e062840f002a19d42489651046e08a2009c185072e031420782bf00ee5e34bc7813526760764009812303f90e5e18f82bf00ee0e5cb2382bf00ee00540c284652736123c32b842488cb0e5c18f82bf00ee28ac3118a44872f0c7c15f8077126a296a18fc185057e01dcbc6978f063e119423383970b52103c23f83130afd11fe1cb8015081e04d423f85830f4200ec01e8935046e123c2c084db273614f4a8b86790902289c54d91cd150a173c3bc94e2890300ec01e8135002a08dc24784db072e103c23f95170cf24e6c24081d50c9212d430e8a1914fe52844b544b5807a284c4b294a11469120600a8237091e4e6c009c013030511fe3d0837b06ee1da411b847d891e1602233c2bf00ee061418f8013081e5e34bc780c52676119c091818288cf0c7c0c282bf00ee031420781352e020762232c521030a0c7c1cb85310b510e5e3d081350af663dc3b4986c863f0afc03b8935063e0e5c232852108ce29043058531151d119e290860d0c4614c45194465944e18343118a1b0a4e284a1cbc935142a29dc2908a2d0c2214c4532431f857e01dcbc6978f063e134c00a8d38863f061415f8077126a0c7c1cb846708ca11f430686190a4e29ea23eca5f0c0e149c532446588ce24d415f8077030a0c7c1cb846514be18745164467926a0afc03b8185063e0e5c3da8015092219d42328a2d14d229b425c86eb28fa26dc233845111ee411c538446784da09c4c4889f888cb24d415f8077030a0c7c1cb840f0c4628d42308a37002a124401e84650ac2169451c86b70d424bea232c461007a1f6c9734397802a124401b803d14ee2a8c54d8461072e2a1433a8a4108f2435c426809512f50e5e30b86031482149c547431f881e0054b28823709560314114c73305d5061615f8077126a5e34bc78185045226cc18f8397132e1834293899e872f264c1cb87bf0f42151499393e7265626942e28465135a525c28f898b02f61bbc33783bb0f8e250447e96791352411c4d14465a64e05ec1d8c3d30cdd0c7e4c787ef135a188c4cb85450c22267c2f884670b7508a60c282bf00ee24d4bc6978f04520c7c1d880c908fa59f42328a130c52289a23ec47d0c52189453b447d9482189c51644658a8a11940bd85c308cf1b7c212446588ca18a42338a3d0dde1ddc4b285e90a8a1e843df95cf0cde0ea41dd87c7128223f405296792b2228e451a9047146d119e2328629063e25942f4803d0be210ac9c48a3502f611842019141036a4baa232c935013210963d080a506262aca1d8c1852f1e5e3415f80770452149c18fc31f0c2a374218fc935063e2a3c3078a77264e24d404c817b014a34a2114c2bf00ee24d452d82bf00ee08a430a8a4a863f0c7c314861514650c7e5208613151d08a615f8077126a08a452d8629145508a649a82bf00ee061452d8627148a1514a6e87ef14ad061615f8077126a5e34bc78229063e06141d8862114b6188449a8ab10eee17440be95cf141e0f841e09885180a24e4ad843b1830a24d415f807713661fbc4d64185926a0afc03b978f2f1a08a418f83b11366181c0c2899e876324d415f80772f1e5e34114831f0c4218245478185857e01dc215978f2f1a10940c28229063e00e401e8935076218845078a5b15360f84913915b0aae118491485f5144d0ec649a83b1136510ae3bd86fc863f24d4542831f13f610960be95ce863f266c1ca83fb030a266c4b581f3320108a615f8077126a08a418f4385814a0c4ca04422984520afc03b8425126a26c430d8a770f4224d404c8ce313fd08a620182bf00ee24d43a98229070a10ac4d88a0f0c12187c5478a4114b627fcc0394ef138a632c513442b857e01dc1c284258c420ec63f989a8872f1dcc4d44385926a0c7e54287f3150108a63b482bf00ee5e3c18f822911e10c7ea608753057e01dc36998c92f1e5e342018185126a0e141cb87530da6632401e8a7f133618a451784bf14920c7c50c4397af1e5e342018185057e01dc16086210c3a1864303899f1346263c28f898b1326118401c8037007a442484791a722ba034c347829a870b1d4c36998c9007a2a6c4d88a850c12187c5478a410a3e296c513831f88c244240d891a6857f24d4023804d057e0c7c521934309920dac543840f136618242938a90863f01340fc8935057e2a94329804b008e012418f870d1366103c175837703b25b2443c82f70706077453c860b0c2e2a44543817512fa28441df87b906d6297429f8385294a16ec51485c50be22ad437787770f8e250449f8945311260b444e839708910e1602580490ed21d6c1c0436b8096011c37286db05e90afe49a836b070a0afc31187f314e50e16026804b00921e842c087690a8a0e0420783850c4218a451843859322)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c6e942f1801e0bc24c9c00f1c45263e0078bb69317003c4f84987801e5eaa4c1c00f1a011216007848492f7003c5014975801e566a4b7c00f31e125ae00798d892cb003cbae4489801e12224adc00f2fd10c76007831c9277003c9a0466b801e19aa490c00f1dc111ae007846a921b003cbe44905801e5b0a47bc00f279523c600797428a67003c29948ef801e5b1a474c00f2899213e007884e91bb003cb1248d5801e2372469c00f11d122f600796c0916b003cb7748af801e5be2456c00f1275229600796029147003ca63489f801e503244cc00f2995116600784589117003ca204889801e4f62440c00f278921e6007930c90eb003c9ba402b801e00aa03bc00f00ed21863e087bf02fd1e26389878890bf01740f9485b8e3262e242cc08b09a1215e3ba9426909b04ac0ec484b910e0d72416c7650eb61d843a995089057234c1ae4827801e12c4a0d46c58ff231721dac61707690fde1fb86c4869300cc1a448138c5e22f23c4c78d11dd0d663c48358901b625cc8f47d58eee2032347c7950d1d19e605286788eff1d840f147718fae222a34bc7f30d2d1d0e1f488748e531c4c44c455d8ee6560a288c7790ab9132e0728510844f126411340c38996030a10ac24504291c0e20687428537034c14d46fd814a47b2370c0a510951ace05296a0868302941a04347814a0d1a1a1c0a506851a4e05293368d1f150c939419f8bae067a33cc2592f6519863c9969a8cbb0294ba246358f6662222edc6f5299d164e2e99842895f1dfc257457da4da61a202cc03500b10e061ee9904800f06c40a180f50ace001cb95437987020de408197628ae7003c0bc86db0992630a2b5c1a9034a44022abd77910590ea61ec83a9068b02941a245518aa2156402a8585181515465fd8bf70b162ff22a7c6b1291511ee27f888b17de181460c40b5801e334a031c063170e3b642eb8e3080c7018c2f685d516d9001e411889f016a001c23d453d81ea59ca296c02f01a61ffa288c513019113e6a5f96ca89ef188c3148c0283c7058c0f142f381de0bca26dc2c7058a4a6a215d12922420b0c89e43858046009c0c1431f81ca5912061c28101860232165d111248a0b14924423791c24cfc9a84069b20a508cbed4067801e0124a35406586a25d1a031cb390bb2386a01dc7770ba253dcbdd400f801e550c01d800f89b6306c007403da1d245ec1649180801f003c26d8ab12a86003c26d8ab100771c6418f40138a8616ca007c7a5001e54bc009842b00ce01a435b401380260f5ca3a84eb001d00e61ee8b24806f061c843401584e60b2a007c4db001e2a3c3fe8aaa8023088c64c400f88561f0c26d806500c6004400a806700d2003c54f8a9712de1f4c29896b9143a153c2d28037012a1c141c240378856293426d806700ca018c0348a9f007200dc01e9185014a5afcb50803a801f004c032806300ce01a400789d312b6004c26d89d70fa6273c3b885312d7227244e589cd0bd24f1c2a085890f2e538c35089d0801f004c007870528e9003e11b82f9001e161a26fc7b72f29003e26f80010be217d4328842b0f76136c007801500ce01a437b852709a213dc34f86b72a5e1c5c5138a5b14822a1437386eb12321c5425c87b704da204a27bc4db0e6a51cc38c89c489bf17d4215806700d2137a275c6f70e321cd211bc42b00ce01a42c385f5046e137e37b84df0e321cd4a9786b689bf136c513846114b508de2c385f10022003c01e823707a6060c90944db93fa1fcc3fa801313a601541f686f7014a5afc3d294ef0f9a281c1dd8a2114a617c413995e7150112d61fc95b88903174c37f4467a16a061c92644658b72060a1cbc4e50d4d0e164e0842b1379048e37993fc807729344f288831401004e01b803b070a004c2408465144226fc13a83d72d9d004e09189fd070a0e5c328812300ca018c033806908ca294c5108779046e0f4c1dd8975140e09c41f18467150215042e99547112e2014ad3801313ce1e3c6f144678e0600dc01e8466872f10ac1cb812288cf130c2f984fc870b12042158123070a0e5e3f98a96870b11941cb8465070a279c25a8467140e51fc4ba889509ab17a46ad4385870a12d62328a52870b019c032806300d2004c09184b5070a0eec1eb83d30fe62a044df8a070a8212ec13883e327a112d626a84b50bd211944ba44d5824617c43fa8dd0896b10ac01c8037007a119454b897508c2466486c8193012a4b741eb89be890327f4091447f808253ca233c315116911963f9812287e70f9cc4c431f916a1d743f04237870a6462114d6e90b5d06ee0ef82a682470194031806700d2048c0dd8229002602945558a5b13fe1a5c215991b1536289c37b84e70f9a17c454241bb824608dc0dd42bf8c4a4b5a11bc011001e597c0bd41bb824606ec4fa893513be0c44529878900ca004403494e72cbe04ec2d28a4513260fcc08e82371492150c30d91ab2b6a1eb4bf14237a9ce291449a89df2cbe264c08e8065002204ec52980672fa228ac1c986250712475a0ddc935057e08dc50389e700aa539cb2f8a7113521e541f981bb154e1ddcc938a812d8a28841e09570837710ac3e98a9715021de40dd4237857e24d40328039007a01a405e94e70b4a597c18f888313c2260c2c487f9046e27a43e989e30c364c14916916113ba155c2fa9234863f) (ReplayFast.packedGroup 6 0x1c1c15086e6806f00dc8fc4931926210ac0c7906094b7037452d42bb832a065c84542018e0e0aea006c2010019000e06b8002887f10fc21c9248950f2b1c90340a7814e24aa516ca872401136e15497d4885728b490342c989b610ac16492bc9873627c1ec4bb1886611149524b9b831606448ac4a5394a62e6c8814aef828e2ec2262c4c501192b1e5638aef244530a60cc9082958f06445634c0fa976170a57fc3cd07923182549ca93181e063c0c59064953b2bfc54e4c1fa2ce061c84c4c1b95961fe45644c11850a032a54aca9521d9303e85c8187230513f636786df09f9212e1a1884b067d30161d283d885930b249484bd18f7a041cc1d840d02f92f3646e8342977703dcc3145a180c201742d0429f86860cfc3b3829e976f428484e8435213d2ec61a98002886f42cc21b90b0975f195c7e28fb51f7a3dc47d88da30ace0d4c6ae4b9b834e451a5aec07516b92de618b834496d3011402091ba96cf01bc03585a496bb01c42d24b51885e4b1a5a7d19f034e485a155c2ab291928b64989162925724ac51698df22a100de01b9154964b42240c3915696430efc1e68bd495ff41c4867818723212bd67c58f0d1e9e3c2a577c18f21152b1e0c69094956741fc0c3914e9563110485d44db89b610aa549d251152645a2553c33b057126860ef81e913412a9635997ee95472a9c5518aa520c606648ba4aab970e0f045934aa7954e06340c4819120d92a9ec07818b031e41a2552c19716d2429a551d0a116d245b254fc40d03b12a769349179032642aa54dc4a909252a5e14e954e952b061c0c5905e9527065484e4a9184e25b5a24ec74317620f8c5e042b18e4e0bba14fc2b1053d001e24e8006951f0d441aa929494af24d43cd8a572a965d0252bc0df00f6295cb1140438082010a543d1090346469a542c1ab21dd06960d281a724552076296881d016d010e021803f21e52a06025825b00ed29fe89c913494fb44bc0d290f684fb1b5413e82752571140e49a965303a2140a53dc353071929e61308267067d036606c910f01a6427253bc1a3034e44aa538c41503b1087e10f834494db0984133834494d3443c8d881b124a5036606c80d520b5299621e9316949b052c5264a5fa1c645440d1914894bb128c250919694b7035c06d905894af21140654a4982b62922529c1ab034647d2526c14f028646f2525c14502a64532524c067071e291607f813a94870b0c16390e69483072c9f04a3d8c1a180c5b84a3b8fe6394a51cc7610eae05640b3857a946f182457a4a3586e64dea1a4c155069128ce1469240946328c4954824d251128c61278253250928be5648095173924ae516818d125528b6a43915880070b140014a2ba20a46740d892088a07071caf440078a06001a514d66103ed289e4418b3e94431ff45884a1d8c0e2d6a50dd52f021904be111862508f204ba50cc183187200aa442c5432a16412a364c0a50cae1e7cb4f466591024ee205ac16501de02d223ac5d131364e4ca7a42cf8dca1b74332412f81621c54a0382cf110a1b2423a400f808e003a003c0d3000d031e00f812f018d285607f976294270294aa44a11804a007c1434a0f841a00aa505c5f1315d281e29f87952afd280e8ad91ff030e4232500cb5d0c322d9a4f6c91303050f564f683d5183e3abc30d8ecc93ff425c91c819522c927f6025825f00ed1dc6317877093f753542fc48fb8a8615046394529832606348bb45238a52148c03b43d587aa23ec60843d58c420f52462c0b1118927e656086210c522d0a4fac6190c3a2d024f8d0cd231e061c933451188c2239c47288b71192613c0c9851093df2014ad344df8786137a4f6c9ed0c2a183c3048ea693db27b460c8603181d27b63068607180502fe36a86cd017d27a6bb6823893cf18ec4f2c63724d5278e309860f1c9d2786a0786150c2218345f54251a8b609423b8c7710c0e18545f649dfaf1a5e3c0c149dda35e068c886481380ea59b2128c25110263b3226fc2710de6137a4e7c2e329821b9a4cfd323279a273c2d786c9133d19f6052831507a619f24edc5b902f9212e18b821e8417082c37347858f0a329c3f98ca2905704741ac478599461e1462d95431892220c63c47858f0a1f8c624478599461e143fe8c968f0b4fdc61d8ca30fae1e1463794d11056323c3e987f919491e169fb8c3b0f0a2f2c5cd478587ca328c1c4952f1942088c3c296b91906326408e884b1215275e3bb8bcc931f13344c7482b990631e46538ca30f2a1c94a9787e719420f6c206822317360474762838910550d7e1af85670d0d274e9c0885526b9246e132826b068921f63fc805490f71fdc76048558d5a5f4a002c0d710fa21ec42a881d1236001405949d181da0a8c577412780fe049a4e7c5cd0b61251e2a289468ae709fcae7840306d615ca4e6c6210b5d0b5e18983408007091c16a88210166000c00282d693971034aa949c9877e523a4e2c1d52c2e074a4e0c3f92bbd16b625d85d70b5926fe1308340937b615493e49b78ba212f401d927d0d7e50da4d9c25930f526c63fe8e68846308c43589500801b010c0068214935b130422d43e987d21d024d4c6f31de526961f48b32934707bc0f8807689b311e426c499f8e920e7a2d1c7250b45266e11f824100ea00a424749978f2211e43868617097a150c4608504801f)) (q (ReplayFast.packedGroup 6 0x1c0c79e4c9d8e1a0f941118c991216201ca9c8be119393d5618d840d2ca53d16ad6887d1e960c6c38c98e31ae601541c4965f1e893d4e2b1856123cd3d3e13898569e9b354c67b8f191d0d3d2ea97831a9e93150c3c3861708f251dc44288e7120e1ea49ce4f478f2a088c1f2941719313cf679e8f1d9e3a3ab27a2cdd51a223b9c01c8d72888f111c5454f41897a4e948254f3f8812241279ecead1d960cf472d4f3b823657d279cc4cf099a0dac015490582ea5b244824f379ba236ba504cc1314122f8279acdd11cdd1b1e3dc86c69e63150cbed4f2f920e5632795c03908860052794c22130ed3c961108c9886bf2254483835e9e43013c2de4b25964a47ea78fc54300d13c7676586171cb53c661c480389b931af46e44f1584fe6142789c3df27a13c465759793182527c61f18740915f0f6418b8217068914a63b28759115d06264f88529215206248374ae784a22872190c28306420832457c767115e2b9a40ec03f10392bbe06b8aee9e171efc36986db09865f62784c5630ac246ea782d1ff036646726ecc14b149a45ca2c6c7fb06db0db42c68dd89deb098c1bb436db2063a6219ac36d1bf6163470842b5866a0ad216dc6b505b53bce25695309de312b49084eebad060eb41428109005510ee321843a9dd35a9468a4ee385021312712ce2524113b860f3849c9dbf0c4c1a142d184120b4414340818996008c0404e49a45606a48864e25834a46bc558c1ad234910ee31b920886db162c2c28e04820304041b6813e886f10dc21d8ab096f744fc8f081a324dd26ee02a8e490fe62dea277c4ef1c4a26ec7454ecf8b0a2d82766cecd16a93b260a48ec89d9b162c5a54ec581d63b149b44ec982aa46ca06ac0d5249e445c92d91bd15de491a0a2c151028a474a762d53706fd1d8e3ab876306f53ad63f687f11d7d3ace3f98b609d6303acb194eaf814a5a7a06ed0c120fa0d4c85640d59d5e037406a91269d5f493c06b911691572fdc4558c0a8bbb1774c888e9c9d53051c8de446b8e3a11aa624c25d18913a9e3f98e309cb339645c34e9f8c86412273dc7f31d4534be5eb83bd174133461f08d2e979f2f1c5e784611785316e6688d14924b249473b858b0b0a3a6a59dc5f718f118ce3198e7a95ff316c59d8afe9d2314d429780769d0b01ccc8b4e7b9d0a18dc31d927684ef09dc01546338c6639ea744c21706713a16981864324f539ee31e864124f139e63fa8edc96f739e42ec8b7a9cf31fbc7664e61a23606bc8e04bc1985a2f5c5e0888318012c5658a8b88924310244904e5f8b9a17947104d6d9ada38646e74ab3956646fa54aca95223135d66eb8e191ae939663f98b8a9c931fcc77740af8f3a02ba5a8cb512411290e521917d058a43aa5a8d165030e425a2bec57d16a2497258acb591656220c58a4e479c8e1fc43fb8e9c9c8f3a6c3f68e98983b1fe460e4e458ff61ff46154b518afa2d44c4e4e3f8e3a4c3c39a4e238e36146a710ced90fe63b721abc3571e05383e3d0933c9bef32bc6f396271b0937c636f88af263d00b6016926e9bc707941f7926e860f0c1418380769bc30f646e9c309061601da6c1d4a9255611149294d7787c60fb45d143e98f1e0fa25fac3df321d1c8e01096b68d331c8cc1d447d8d3211f25f7d7fd1aee47c40d1914497632d24542c7f3168928ae2238bb093bb28ac4ee81a715091dc69c885fa8c13182430a8b7088f711ec5f7877117e90de63b48378824717a40914485890a4c9a63cd0f9236924c6aac893093c718544f1446581161192296c03f0a5913de30e84f689f7050c27d4a4b81ce31e20a5c14b149511a626084688eff1d6c3bf4d798aa6466a116c71d045924461f2891092d71e744b5446b8f7e11aa4b2c79d12c912260528488946b3d9c51a8fc29aef069c0d590fe9adf06ac8854a3797de1dc451b4d5d80ee237448d43eba846551a0f3c3eb03cd299603f8a649ab70764bdc80ff0055355eb9d81d29a7303840fe4d2984ca083218dc0550fe60c6a4cdc691133534062ba81d899c71f04acf4cd3a0ea06548a54cb5a0b206548724c6f86a20d3c8e24c3bb0e652ec2df4a6598764d824beca6518de17ac2ec8e38915322a44be4ca798c638646274ca5994a27d45a1862316b532965b28b710c2e2d225cdd7b71736187430c8e4a9737394c3118ea2947b3ea450e8fab2d1528d60c58fa6943b48e4904818f212d0c060eb8a3503a50bfe18082ff00ed28065008b7b147a2d92500ca01147a28720cbc19722c62e6c8a84197994a065c0c49206994b32948b68b9b231932960cb9222994748e4904818b22c932867cd81911f4d24c6b188241062e0d0245ac8b51f8d10ae2158931210606548a84c97a40e48e40d391ac991f0394a8a4c838bee63cc5dd4c81acbe63d263cd7172d0129fe92f8a7f087246d2639c3d9055a0d12637ca651c7e174c72a4a65967e2d1c2e88b42887f299421f4a5394a6447262ec9cf276d29de3f287e70eba56ea534ce65097a3b5252dca7714d1036652d80d894ef29dc87a91ca969f1abc5a797fd034e2aca5a7cb4f0356069c0c590e0969f5fe40ca97fa887f10fc98b42cda8f60b32561cb4f23f12af646e8346847708f449a823a87fb0c84015412f87fa04ba0cbc197173647f255dcac915862aec4418abc98b72cec56983cb1651312610482389877) (q (ReplayFast.packedGroup 6 0x1af6b9d81968d6b0c4c1a246879d4e38d2340c7db16a118d60ec8a4503ad163e49d8878896b0f7403444a59bf6220c69a422d9ae6149c11643c787ba3c7a1afc3ed12b90cde3c1878d1b8108b66b9822d278e597cc7993df2a5e1d6c3c083db066e0d7c6e18da719ae379c696810d0e1a11e411183890d0e3d1c484890b120e1ceca0e8807110e24cc5f0835d18c212946ee86a10f62158c1e38dcd097a14121e3d4a5078e3662252d52b2af2129434f86b50f6208fc2b1929e878f23e46da435f86be34146b08ebf1d760e241df803886bf0f6c1df835f14d2342c1df8273078e3c6464e435f877e0d7c7a283c71e320f1ca528d4b1a7a39743878653120e436c9ce8681189a1a7cabc8d7a878f399c5ba8d8486bf360477e88831d290cdea9798f32cbe0cdc1af83b58ff237021afc7f9078e340c6af8f2b1d710cde9ef83db278e1e04a9798f32cbe0d7c25a8337021a0ed425e89550c2e1c3423c88e709d3230c28243378a860f1c27484bd0c2e0cdc35f93d089d30f1c2ec84e906221fe4149955e89d31fe46a444b5896a1fe46e544b5896a1fe46848d6916ea3b4a25ac7f91ca50d7e9e3875b2a5e63ccb2f835f076a1fe41e6810d294a33546958d9704461bbc2f68c99120620043e387771b650ed63fc8da486bf1fe4b2f98f32a5e4f1c9ef83db0eb652941af83b50ca61c3425a84e919824dc467c44e9878e09cc6e486350e76399225acce116ea34ea1dac3c70f66345c7158d7f04e61c54a4786ef0bda12e4a0c86bd0d950d7e1e387f91a9233b47958e62852735246768e63139209cc387822306bd08b66b9822d096a0a4c1da8ec31cd637ac76e8617067a23aca0c84e907023622274cdeb0c2e0cf4475941911ca233c47389070a86103c47f8f030f0e0c4c2748cb304e20e7c3a3858f1e021c3426f85c18a6238d22c7c1f91e764b42274c275060663acae2822119323c021dac4e9119902a623c86530a8651dc1da8f4111ce02a413689071e4a0bd2274c6ad1e9e50c42748745067913a61df83e3030214c42c74293845a0a4c3f786c485270f1c3f784e90b820a4c7278d63062226dc73b42938bb20f1c4ec8617111e0e0414945c189d21fbc756840f0bb20f1c76a84bd12aa185c47388051186250c54488570ff232c477c8509317a1c3477f44b59ae608b42e084b51bd6369c66b8dcd1b86150c3c683ed0e82174c6da44b58b8235cc11684b51a3e3b0c7358edd1cb623aca0c88ff30cd12d635694310d8e393468284bd0e520efc25a46c78f1a1b1c48cce5b0e8b20144a883e316651b1e67783bf26491ab63f98ed88b8335cc11685c10d5a1b166e78dc51b5237a447f876f1b8e3b1a356c6ad1d7a17643c685430fd6369466a83ed0e811ab63f58dca8b831fbc27485c11d5916ce3a2873d0e8e1b1c2d945c18bb20f1c76a8617111e1fe4c338d1c89d31fbc11684d58ff23b6a116c6c513821b1427483570d5a14c436284e91c6a39ac76180990e3a1efc20788ff1d3a3c0c116858919660f6404a84d51df61bd4c5e85911e02432423c8a9b218d13562f4846109aa232c2ae44e98d8a3d3c36286ad0a621efc48c8ecb1d4e1c44a228b33129e252c47e9323077e628486d85c109d237da2e0cf5d0a7e1e343f985c11ded3d763f98e989bef1fcc6fb49198f7e103c7658623045a0f6457f83e325b508b613a83032b8a08b22e0c7791232170434f83112de631327acc7f31b091ab636286ad138337ac466c7f31bcd1ab636287b91382347c47f8ec31cd609cc38a8f030a6238d474e85e9119a3bec72e886b120e304c65995790d3e1ab4c3248cd88c21d54466855c93833d3c7ac8ecb2c863d5c1df86230f1a27044a593230972253cc7d890707f2628486d87f31dee32bcabc869f0d5a4e7477e4f5b88f2141a7acc5311d4d3d5e3f98d1a9e9f1fcc75f4ecb8fe6399a362c6c51a993b1e2988d9a9d7b1fac6e04d4d8fde3b1a362c7bf078e35342988ecb0fde385473b86ef0bda1ddc3e38939267e1b146b1947f19165bcc274869f25de3ada362cecb1a9a14c43f78e150dde17b41e38e770eee1f1c4a08e4f0f7e103c3628ebd045a194c38690db19153b2e3f78f4f0cc63b2c1494f4f8f7e353429887ef078e1ecc20797650eee17ac99c86ef0f8e2504362822d1daa12e43fc8cb11e9e3bfa116c4e904591b16b28879f317a1a7c97786c49a7f38cc70488831a7d3ab63fc8ec09a9b35343f7870a9a9b3d343f7853126723ab43b78d4c9d5b3ab474d4f5585ee5f2a7a6c7ef1dab1fe47344ead8eee3532732c89517e935361ef8dc893b327646a64dc9878e17b46e44d19877e619a685ccc31a1633bc7568380993b35ac6a58543193929a67328a691daa34647a5c5430c2e56e27a2ccc31a36220c67d491f8446247a79ecb7519e93cde1398d1c9e3b4b8496f856323b13b9e3f98e7287334cfc1ef98a107313b2e1ee93709d5b508c72dc617067935ce08f887d86362f2c43e4d1187ca282267bc3e50e1e282243ec87d063633dc37b94050e9a1f3c1dd8055017a597ca9798f31e9a3cda67bcf37063654bcc79965f00aa02f47378d531c763a1c5ba8cf6993b185cc13487d86363d2c43e8ee71e8a1034bcb8f551ae60c6c20687031d963ab43c887191e3a396c25e84790e1a3274688827f1e7a239c46189070a1625343434f3d8636) (ReplayFast.packedGroup 6 0x2ad4735809904f254e41e886692fea1bec2028efb02da05c46c480111e021c5c9be8f0307da32fc33243ed8df638d4bac866708a90bc617885d31eb90bc626f8e4d1a0a0fb417844df8a861e34765874107da3d5a23ac80d1d390bc617885411ce90bc63a087831d7d00ee3f98efc802709bc11684df0fde004c8c983bb1c9e1024a9c803b1915004e8c983bb081254e417885d90026185c4aa88051286498423a89150ede3a6a009c5d918e2004c40289430a15004e2a180132fb612dc5858df8807712f4378803a89bf09bc3f7855d1d5a3b542ec861712aa20144a1926109be14222aec22d1daa12f4334855d1d6e0f34374803b807639da2aec5d912aa20144a183cd0ff2215c77c450babae39021f2c3e50e1e2f82284cd1d0ede245226fc4bd0bb21edc378891509be1ce4473947689bf245439b941084df08b46b9826f1c4205d4c52890507b6102420280a52fea137c7358e9d1c6a347c6c48cb30972304c38a8a0910ca21b47808871117251bc09182212d7a3bea26fc1752fea241420483db314a3b2c26f8d051c2639d464484b90bd2304c04a86f310da22e426e44df9666253c43587f31d4e346c6098cae84df08b46b987ef09aa0c543d98175314a3234bfa84df079a1fe4284850b0de2575c7048cfd0bda12e438a826f18261f1c43287371011142e63e8c6d0eee17acac24509928221ac6588d1d182638ca26fce4119e231c436595972bad134623c88c3120e142c4a68c98867b0cf42d644558df65f5c268963108aa1a6a240c175115a23ba1f8c271302e2194470933f26a50cf64378c12845b35cc2938068830312ec26f83c30b6502a626486f72fc901a61168d7300d202a4b2f952f31e6043419e93c727be1d341ed94ef2d4a17141f884810e1a06046668d251b1e2824283c70518a912066648d211b161c3c504870518a10fc66d58d9d1996348c48f874e867b54bc08698f32cbe1f4c6cf8ccf1a4e1c349e393df0e9a0f6ca778d9114120cde3828c5683031e4423c8617209622144738589120e33540088d2a815301a41168d73015236a46e28db70d72373c30b85d3290a239446488cf1bd21574283845d08f20434052991b10aa366ca938dde815301a405487f31b8102a66b9822d00d20cf40c0833707e2646c240880512a2239446788c911ce230c45b85d3097a18642a086c70ef6198c25e87110e820f6c30c87b51b2e0fa45758d2b19aa1c7428498bd18be043437980a88d8f1c143f98d971bb6048c62f46638aba141c22e847908af215408643f18fe6369219ec6b905271fcc6e541818fe636ca034c22d1ae606043e9965f31e601a4149833d302223aca0c86f7278e4f7c3a683db0f9e254c1dd87892ac209cc3828c30867b54bc3e993c70e9a53bc19e88831a123b4c5ba8ea2867b1ee465e8d671a6e09cc38a86530e0a12e462286f32d6a304a149d52f0cc61bdc9e393df0e9a0f6c3e783bb0526558444b88051cb633cc7398f191ce10a4e25e8cb91e96353a034d8f32a5e597c3e98069067a174c2a084570622220c6768e631c960fc41df8793052608a222bc7d3067a649422b40698fa6339c71b8e391a820fc49e3854300d21d34a778dec8cc733d47368d5116ea39f222bccb730ba34c219ece53110635120c0c22d0f7635cc36386b903021c14c8d8457067a5ef4331981111ce23ac435884128320e0439e81f90e26322cc308e148e27604447594191082239446788e710d6185c389473d9a7e618462747138e2661846588f5b19591c4e7198f5b1c5d198ebde87b90f76642c70f8edb04e212e43798d6d03f23b5cc2b8451107a22544329860867b1ee485e8e831cee198c63e8e09067a12f40fc82710de6239cc2b8e9688af393c72b8e4118e237e42e998d31e61060635c81811dce115c388870532361c4c73d85d30a8227c222bc7f31c95060635c878d0302115c29f873d0ba627c239ec7050e220efc1f18b33129e252c99198a10e7a436c3a2c7f319251cf6c8d84ab8fe6386a22bc6230e22646c1df83e31666253c4a593cd26460cf4c50880121b637f20c0c0a503021bdc3e783bb07c6533451d4181ad4a0efc2e28e37030238e20fcc1f90956115c36447138e7a1e0c7518e1109be321a363c6b90d8e1c4c6788d0d19fa60442e988e711d621ac42094190e0a646c620986119c91c4e3898755014a1bdca9185d30e8a120447594190e0a0f8caa394cd186906061f181808e8b0efc1f187448eab33fc67583bf07c61c44599894f12964c8cc50991b0e0a337c86d8c368e27339c67a891919e51b1e35c871332361d543be83bf0d8e61741df888732151df63be8df88eab390473b8e831cb623ac40294190eaa646c70447559c821c5413987b90eaa3a4c9a783bb30cd1c4ec8d87128f13174c4de47138e261ca62e285868e271ae41df83f904e61ca43c489bd111e1fcc389488f9c161c1463f888798261bcc1cc88648e271c4c1fc8b330302253c4a593233142386c38290db19251e261fc82730fe6221a394c3f904e61e244478dfb1cda12e430e872927a1223e1fc878d0c4606046fe8f1110011e261fc8e390f1238da443ce531c7a579c6fa48078ca24e8a400c70518e91df672b985d1c811d16674818119d51b2e6388c131bf11b1e1398df91c3e38542a184bd0c2e3c4a2d9c7370b651b1675f877d1ce9)))) (q (q (ReplayFast.packedGroup 6 0x55c004811f0dae1d6411241158012055204bc0090dae1d643f08d1480cf03c425888d280a30024318902280172a6c7ee82531fbd002608a87330c8e03c4028864b0dae1d643f080090a6e5d6c36785270d76043c29887510f9e1b7c3b2973b0bfe44b429485c302f20e1c5d7841b0dd9002602881150e66191c325862f1fae0cc40a9970b2e761ccc00080350cae0024b86912d04220e1c005811328f23ae4c47960e80a31b3c3a880510f9e1b5c3ac87e10132192c54a86cf0ea201443e785310eb21d943b386892195014608a87330a4e191c35d86d70eb21f8432580970be20144b858b9b25390146317864b0c8e0454293810f0dae14c426d80970be25d7c35d853701e21d643f0809904ce019c089805107a605fc1168eb280a32bd43af80511695025e08a8fd70e661b5c29884db0a4e043c0058647093e14dc32588d50eb21f8400080350dbe1d943b387510bfe14a42e194ed02f20f646f0828921be5bcc1a2815b072251e420e8ee10012520c04b880a822b192c8114097822a025c78380791e59025e40b8115012e3c1a3afc2670eb21d943b3875f0ea2581cafb889895df000432a87ef0fe638c477b84611d312b1e3f58098952b25341e2c7f30fde2e1a0c2c3c50309298e0898a16844b1f84112424b94c6095c1258fde94c740641248fee940b000432a8a0480172a540058a62953709241238ff08c832c8c1e08b7c8c7f414c31f904e8c7b19047df863d1f8119063208e9e942f000432a8a17148e11845354a0592e2259c2308962893f127c00041159052000422e963f230a04520a9c153140a3efa54ac045007e3d0a46acf632e912126132834082ab2124baf828e82a705540a98fb482f31b7c32d865902f22352547d6bf04590fc61e183f0951310942fc496980aa02f44b44a878e3a59fc2c844f58032017408c40eb81d613d45cc4a6999423e3a21bc437176d23b692a82d706ee1e7ca6447f7a1ca064c82c467f8cfe29ba3f6c8ed0fe21fdc3f68aac8fe32ad43f88aa894b301dc241823c949b018402f8c9e82af3f5c04c86551a2a0d34baf8243000211743999347051e055c32f8eec948b1c74a8649a5862649544d28376945f32c404a8e329413329c6584239ac622de411c49d9adbe38fa4e0c0250231001600282fc937b0f6461c83152f323042353c0f10d4e01d418649bb9b0e0f746f444fbabca13ea4dbc7bd0e32267a4d2c79f30f60d124cfc6f909ca1b9a4b5c0a50eba0c4cb47495d84ae0924127928092ab07fc5bc828692a313b4300436786ce106a1b8c41d08360dc4c3b494d9e363c347db81931ea1252eb7b96a4858f0b1c0c7ca95031e32d249dce45183a0152499c6fb0e3203acbec48a1b12a1f3224fc499093e40fa15dc2bb22b11df62aa88a0828b1df40a28ea924b5247e9109205031a424a48cca2f17c524563d0837c9193232490c48fd8a6217fa0c3d195030e49ba477c7a911f902b605688ee9227102431bc27f2855184631b8b508c0f18443038e52921742448af818724051ec63d8920492130a3c31948fd983e482a34ccc4b18be30f400a8ca8815b1bdc3dd879d0e2e1a6405648ef870a123a476d7a300a9233676d86051cd10c6e3278633063518de31d863724092326844819322ad22e68ce818d20e51a4634892ce914b2a3c63791d4831f063c0c59056911f3d5c68f412781d6049a408c8112435221e72f89ba90f7195c38b814a890b37c42cc848490e315142bc857b0f3a4c22175c2eb31d658d2227c04d089e24ea437c7c131d1052e3d08235307505260a58148848b48f49218245247d128e25184a124e121b636f8f0a8f271e4c8fb486585420acc37343238a920c8c08448578af2013445248518e9a1d4c2bd4811a35a442c90a8aef241d065690d9089032a455a406c80d1aa217646aa480d8bd6174c6b54809950e2b1c61491fc83075ee409a87a1030505265268dd90292452a3d7c7af314d1ec68b0818721251e4e8a9818721091e2e018803522e1060e48981828efb054c764475593b236a239ec7a10e791d3eb18881127691ce639c92b28e6f1cdc93141838a2e229409881828d33195c34c473d826a57fc9d84739a586476c89b8aef25310d7e1f1835e8e6f462c0c390c888cb08cc77188a2841733ec661888319ad02b632b8089020e02b44b58465041501be0378f2284530c441144713a5ca15948ee46e98c6e360a365ce8525051b1e38e92d888d71be42618a5908d51ae602d88ec8d3760549c642298a8608a2340c335012a5972333c5cd0bbe3a0a331c787273a546c3d845c18b9a267a2dac2db0e6916ce75a887b1d85157631788508a17101448245098bbe178c70444df818a50b2268c5610ace476a23ac047009a388a233c7f31c09115622a918924ba061c8614455a2d6062c0c7906687db1a04501433d8f16119c3ed843324a50bc621583a520d509e62d1822c84df14849b440139ae6149c00941f98052124201dc7910f0e3bfa009c22d179608b46b9826f002609e4204803b2a7232cc2e08ec30a8639ac30b86768077004c7a78279045a09bc009871d081216aca18827f0f82150c76584bd0e2216d4473880509a2254401d81f9134a3d6213cc01304de16ac1168d7305e23b0c735827908ea412a13cce6b1a3e185c2a185ab04f232cc19e85c084f3239c48388fd1a3e) (ReplayFast.packedGroup 6 0x4432459980021662503c0011d1128160008ec493af000475749cf8002344a4d4c00114c9262e00097a692eb0004bec496980023172155c001055516460008590929b0004552493d80022f42493c001152d19960008664924b00044e749178002368227cc00109f1155e00085568533000414c477f80021dfa212c0010849078e00081e291df00045cc48df8002262a19cc0010671235e000897491ab00049ea48b58002341a044c0010111226600098d6910b0004c1c485d80022cda40dc0011669205e000967e901700049f147f780024ac23f6c001256d1f7600088de8dc30004370407f800201fa3d3c0012ef5041e00081068f230004bc5432780020c9a1b0c00106c11e0e00096ca8edf0004b46476b80025a2a3b3c0012d211d96000965a8d670004359475f800259ea1bfc00106fd1d6600093b681f7000407d475180024df2373c0010dcd1d26000876a8de31fe44dd46ed846223a236fc6f10dde31b236bd3bf09b91b3e22e88d68d771e9c60a46a987b61e22099c13310ad1a8620781838306611a33fc76f0eee3a6a32fc7f916c119763f98b388cb71e0c3c78b10814f0f6405346599dfa11e475f46579ada3b6a32ac095135112a60118029099a21e214ac295095118fe1d28c788c7b1fe45a2462b8e9201420d4c1a9239d185672c83c5878a4bda2b4c6fb1036216ca9c43cf99620f3c781455b8b12156c08587b08a67302c48c856320f514a61e697ea8a234ddc27ec7f30fde30aa263c7f30fde346c7188ebf1cce3bf41f784b90fba02c423c84c689c71ec43d68b2489b71bec13a8303154e15a2254cec30c363b7224fcc0d0c32305a24cce430c4e2fb223fcb3b031111be0ef8a8a88c7297c2aa8a2c870335241c08da486b30f9c1ac444d869604749f091c087ff18bc0094397872e2d9430d8b70872f18843138b5a870f1d6c3b4841b083a0b941be437987ce4cb21a6c3cd18f10a5631098ec85232c9c1fa8b1084930924c0181ab034e43f2125c803188509268a19278848723bc3d8422587b22bfc63c410182022d42108c629296506968fe81a72345061e7128f05034a2ac20bccde90736361a089cd851cce0ffc314811282c31e0c3c68b6082af1fdc88941558c52392a0a9c15302aa06b40da910482ab3924904415382a647fc0d5910682a7392493741519e06603474e4101af3e04044ee414780025e9420d41158c52189c5a04113830e4352087c0010b6e338a080c13d30ea04fa068c62f124902f630a8de28147040432e4099826a383a01ac1470069025e3ad837881231934b4a406789c63bc202cc6d3072d014e6ad81d680a31e446f240458c2e221201ac24914f500ce2e889d6801b1bac288400b8c4a281a004c0330019000600080350d72002a000c009000200d40684001808a000401a800b0dae1b3c39a84b108be222a000c035001601440298631001241240008f650aaa414c22e84fd0dae195432d89172bf21ea47728e8e80a705540054051806a002c02286310012014c793904900023d942aa905300a21ea4b944053801241240008f650aaa002caf68051aebe195c32a800920a625a43ac86d70fc2391a022c0090e660a447ff8443202500d629880090ea25a943ac93c715de0262005c00b008a025a005c009008a03440048fc10122002c022859f2f1255ac2af8035096201da01ac00100124ad482984a1006a195c32d814102c605a40ae8f6520263e1407a825708fe0d2c1a9823d1fd5002e00480450cae1954005863d12d1002e0058009008a22d47e3863f023d002e00480450002195c32c805109a614bc290873305220a54247863d02a6002c02a80bd1d0e38ec029844d00b211e404884631f7d014e81f87ad2019014600480450522090c31e805509de002482487ad202501163ac8765008a014464d8a0c80a3293402680490012000432a875110ba014c2988051142e24f403385e708c25a9454c40678032005c32a853314aa1a84527405390ba2934026804b0092002432b90531fd64104530867e80a301340248a4d10ba285c49e804b0cae288c50f81130b12583a022c0090486011429886df0eca002405140458dae01443ac87e10132002400080350d9e195c32d8fc120a202443ed85272056043c82080450932014c829873500ce249c8098feb049605443d586a88227195432b8e0080a3193c004c7590eca002403080510226192464d96588227044c02886b90011044e089800910ba013402485f514c5044e08980090eb21b5c3f087ec8227192c028c00900a2025e526804d009601243ac87650caa195c64d85a1022629cc5338a6b14de1a84ba78da280a3002402e805b002e017c03080512ebe17d42f884f526c228144a68af507a6277a028c009009a01243ac86d70eca326c32381130fc229cc5638a748013014400487590dae1b3c3a887e1269901460288097001218ac028809706623f5c0b0811500125c2c02a86d70eb21f8404c800108ba19540ab817906990586399805180a2025a08ac09700121d643b2859f2e7a12a4b9d8580812f058404b975f08de1d9c004811522fe0d120b0c6d70d9e1cd408a800902ab117c75041158d9e1d440aa87cf022a0554004894d0dae1d643f08161013105e631d934682af1b5c3ac87e10132000432a90551fb2197c1a64155a04600243ac86d70fc2)) (q (ReplayFast.packedGroup 6 0x425a064cbe3019231ac4759419265d08460c087d912a503ae3828c9281933814ad38e1a802318bc075952f0022597cc798bcb2d72149c116821104762e0c58980c916c508ee3fc822597022c445938b4516ea2d82108cafd0ff22bea064cb4716ea2ca2053c3c1310d01460418ff2802303ac00880a700a2306c9e3879b27be105c1ed875b0a4e54bc29b96b9092614c429c87bd0b8a040410896a3027a04fc0388025003e08ec06485ff0b861b94158873306062bfc11282bf02a108965c38b11164e621c5aa421193ba530440b83d915fe06220bccb1f1e922c620a8cb03144e2c62028c0a7002203aca9793f70fc629dc57696b90a4e53640bc811b2c1a306c02881510ff22d8a0a8c2110e6605446c14211a5ae0546312815080a32e045888b5516c22d14386822308f214fc312805082f3277460d41518c7a2d1a053c01101d61ef4053817f0b725ae49e3852727be1e6c5268a411576105c40b822482272d845838b4b11062c72080c65f16c5029e00880eb2a5e1ef49fb87e3191e149c29b96b90e3214c49ef93e109260ebc1d281010ebe1e0cbe580a715962b1455b83cb0311029e0538c78820316e49e18858814f1e0c21e8a5a802303aca9787bd0b8a149c47e85ef020226e42548495002214e438c93c727be23bc3ad879b082e170c37294c1014e297c59088ab031205540a840a7ae7604f409f80a700e20094181823b05610046254952f13721ef49fb87e3117a256c45683bb0a7214dc38c93c708da23bc3a6875b0b861b4c267821105560044089828b02f10aae60587f918190a2e038823f092a054408b833b141d05e647496d102f22f746058bb518122e9c5fb88f9180d05e6bfa81790ff200420a8c7b102a22d42008cbab184a2fc45fe8be318562ef4aec8af9002108464dc952f14be046cb9d813d022628b4038823f0f2608443128d5f1d72088c68142119a92398c1118cec820323f42f7852701d654bc3de86890b72293408083870d5661e49e393df0f36290420b881707b22bfc11288ab03133c74268871282032934a9793f70fc614dcb5c871927be4f8444f83a50df61cc4397810102f214a421f97f703121cdc3fc853282034f841248a53069a1ea4080419b97aa30ac5ff8883177d05e65f28bad184e2fcc5df8b9f0e2a34420aac4db07b105462b185612351044e64196a309c504066158e991c62361475f811d03be46f48e090751e120254bd88491195e46e4c1193b308c23bda075c0eb1cb214c4080862f002603ac29385ff2d0a12240a885390a6e044c254931f11ee21c4267973b025625bc6ae8a6d2a65044e2ff96850f7e16e40ba86870fe63b2c25c87111b0a3bf46f38653077e044c40b8f2b111d054671a83571b123c04735817512421c34bfa8d1f1a2232ca089cd851bce32bc18886f31521040630a815109fa04042d580eb02a2149c35685450a720554212811282ab170c52f886d2e762d443148eca82271a2452681790fe6399c089862902a905e61f7973b2fee299c92f8e67087211143148c792a8249ba080c15101d6171429885ff0f7e149c27e8ea70a721fcc1088e991d7e399c08081df07de1c4425c871d166623bc4a790a9116e230c04a874b0a0a32bc77b99070cb104061088e311d7e399c68d878d097204020aad5410311054607585ab1dba05442128c2f03be3c0c2f78e350b8a0d5c6c483e70712029418a8af31e02149c2b48e6b051e32cc25c86f307924ef404a88b111763c3c84f90a108a2227419784490516426a0a8c0eb185e3b0c0a881df24f21894c0940eb8c2a1fbc07581790a62149c2e285ff2d0a0f340aa89c7057a1d5437795d9128222dc9de88190e96282422e952b1df2377c70c8d7c82ab4ebc0ba84b72fea1fe40aa976482f318543f780eb0a62171415588ff0bfe05e40cd8387b04612a20bcc9c717820af4aec8939267e1fe40bc42ab81d614c429385ff084a0f3433f85ff0b8a15a436f87c7128222dc3fc8e331cd24ef4658419b8a8a149c29b87a115ee15ec247812d0dd9055671986ef079e28bc36b95d881d718bc0758013078903ae07583c48203100446240eb94c614c429385370a7204040cd85110952123415580eb0fd60552075c7bf01d62d44346838681d71efc436936901d61bec50687090e2e131a1c3cb512e76297c4ee818729b2100c1c342ab8ff20aaa346d73b110a061a155c34b1cd2299434681df2b9e53649f28d1c8337066c27e936e8337298c3f78527149a14c42e2867f0556285412483cd26721bbc3e38941128622dc41f87f91d3639a425c81df1af2066a155ca4d0b721a243df87f9055511fe78a8782855729941e681df1b0611fc854872d055628ba346cec11d3638cc7348de90dde1f5491984790d1904063f7810082ab189c0aa41018a62149c535851114de077c1e692670ff20cc47608d87089a0402535c51114d629be3fc8a6494d7360c39992d71d8230b46c381df023a11345164a6784921eb492f4a659d8218947344a638b561fbc26a449989ee1262530d4d905d2249252fc5c3149f53044ee4a4d81ca53aa516c1010bee46ba2d5c5ab11f9288e3108a1f8c3a2fca50bd2370f5a4872000c001151103ae00080ea941b000454341278002049a4cfc001133d26de00089b692670004499496b800225aa0a5c001029521be000886e90cb) (q (ReplayFast.packedGroup 6 0x1142018527030604440b085410a4e27c4542411182222c5c58e8b272c2616243b98b2328d205e422e8456808b149c3db8b2b167a2d645a48b151712011449b81350d421d4c2a3857911ea3bcc35582730e2a21545bf86510dd61402022c77316922d9465287872a4e16245bf9469008a1dec22e847910aa2e120c1c52713e9014600680110c5e01440c0c1812d7208b20c0c3d3139501460088705001a1144317822d00a2029400885f50be21eec2e286f70a6e149c3808181030604d43d086a1033f15e4c7b871710f6074c0db831e8307060c2a087f31a760fa46fa41839b1a381470c8d32830318bc1168e0918da366c6fc82bd04e21aa40c14051801a029400885f50be21eec3178451045a014437b87050a7214dc2938181026a1e84350857931ee1c5c43d823103a60c3418f80870e6a02143af41818e0a4da437b84bb0f7617140cf823700a6106410881811162238499f86ff0fe60e02108c71d042204ac18385b4846f28243aa86f3277a612445842118e3a07542bc81d3266a0b8c39a8c59297a1d7a0cfc4bb014a17141c280ad2fbe11b439588e729e222dc0c0c1810dd61bcc3c2418189ae137423080950f09014600684510c5e08b400885f50be21eec2e286f70e0a4da429b852700a21a844e387f303021c4471e40ad8dee1eec48b80ad026215e2028c19f00a2014c20c81350f4215e40e998f7063e1c5c0dbc087010a1b9a029c1d52e760fb2028c0a500a2014c09a87a110f663da029c3850a2e067c20c805301121c243f98180833f33f463e8db705f20fc2006c0110be200341e5819f036e2c7c5a68b6d1106550c58441b7833e003400883cb2d7217c40bf85f5036e2f7c6fe8e0b03be48142c48e1a836f067c00887bb0bea00341e5848d2d7217c40bf85c5036e2fe46018c150d76156c49a88cb175221ac3828c13172d06de0cf8011001a0f2cb5c85f102fe17140db821107c2077c153920501d616243828c7e8423004400683cb0be21eec2fa848d033e06dcb5c8db903be372c2c490a5012a0cda0dbc5f10b8a36b41f081df054e20020cfc3cb002200342fa819f0892067c00683cb036e550c55d41b7802200341e5819f2d7217d42e281b704221504223421185262d2c0e889350a86122459f41b7833e004400683cb2d7217c40bf8b1b163a364c593419f80221eec2fa800d07961234b5c85f102fe17140cf81b717862f6c5ee83bf17c6156c2c488c7240a10cc2c941b7ad7217d43dd85c503be4814108854104960efc1f082bf046e61148ff87c91076210cc3e810b0aaa4804bd881b71c22129412184e308a60d820dbc61b2a0606da125d6b907cd08460ef96b90bea123c6fd419f80221eec2fa800d079612342f8817f0b8a067c10885412fbe617425a88e711d621ac420941930c20fecbef88eb2832210447388b7077e12ec2374211ad7208445fb83c71e622e9447594191a310846b5c95430b8a0efc11b883b03be084438283eb0495067eb5c85c50956131c5e48bd30ab6231c470904b033d131eb5c85c503be08442478506896f1c1462f44abad722f1c6d581df091f186c904448d92664da2224cabf162e2cbc2a0844903a224d45968489840623d2224cb171602220c59c4447afbe632c47288eb2896211ca0c844703a224d447a82030e0a2b52223d3730e0a0f845688ad90622617c30d811d0f2a571c1bc429396360f849b98b4b0c361c141494401894a38421fdc705171e24d45c643c7926a539c5d983c717ed0fae47d84b487cf36346cb85891b1d0f2e00885f12a7e0aaa1a6d52f16bd084625d80950de64c4cb93883c801b00442f88451001a0844158c44916e108460088451001a17d42e287050dee1c04108828b959a1fcc564421184220a2c471862107f6225c4f78293965e2b5c25d95672a8d0a2e59e8b5931962b92108cb2b03771fcc593400d8be200340dd8c190be210020ddc7050be217d400682110b8a0a4c3a284ab07f606ea108c5c51b9e566470f8c950193077c158400d8bea17c42e2800d01921c140bf828b04222f0c5c983e72b4e0f8c1f5421185160d341e597df11d6506410843cb8fe62e721a6c28b069a239c37f819e869b1bdc05287cf17221eec45b886b0caa304c22e8bcf174619ec38e833b065e2f4c2c884e285172f1c5ed8b950796111c1f8419f8a4e2f12064c5c50e0a30045f397df11d6506442088e710d62f5cc308ba0801b1c142e2800d0c4217c40bf828b2b4e23aca0c88e7116e1bdc2fa870111c60d340cf87f30191067e04a8655033e4da4849434d8fe6317a145c5f50b8a1c14310828b1b1a319499783c3112e20144e685b10e7e1b04a82428b8c4212ec2d888eb10825064ae8880318a50036382828b0a8217d40068d9b18da0f0c13898e50699003614585f102fe5f7c24483bb077e00349a78dde89135f7c47588410b8a4c44bef88eb2832210447388b709761714631846fb1ce077cc3e86bf1af24812145c5f50e0a0a2a228d6bf002111263f98b6c878b1dec1e244038fe62d52200c7f318290f9e30e852717b1067e2aa819e879f0eecc5643cb8c3a149c5f443c58f3e176a1a6c5271bf10a2e704828b0c3e149c72042bf83be0efc8fe42b187c20a9a155c3d32db24d3c34995dc851730042378c7c81932f8c6cb8e1b0c421c1406441819b66060463d423b831a) (ReplayFast.packedGroup 6 0xa642ce852285330a64c5f815d271e56da14cc7532b6e1e7439089470a421cbc3f094e11a2904b6adb93d704be0d7c096852284f300a420a84de84170c4471484332ae503a67188ebf0b923b6201cd65f023e168c252803900a603a45768b811e562c9a074c725094a00a408f85a32cbe00e402994d104f203a43fd8d1a81d303a43fd8efc81d303a43fd8de681d300544e482f7112a3cbcbe54039a9a200e43fe82788073552c252811f0b46597c39287e70fc21d7401494d10a421ef41c48aed07b600e457683bb01d20c4410594fb0c8219841e08b8284171becb38966b03025544567821d0a4e5e146b987350c660a6426485fc80731fe45c180391651047e382802880a72aac1e683bf1bcd00a629080532cbe00a41dd9676805300a4a6884a50e4a149ca9787e7081a043408f809f813e2c9a08fc22d0ffa317c6cb8cf719a900a601484a52a960e54a028797023e4c1c34c931b112a21ac21e981719c20054715411fa9a2149c3fe8279023d014ea6880530b4600a4252965f2a5e082cb0284490ff6346c00a8efc889354bc2528279087b2bb400a8b8084171fe4252802900a6597ca97838904161ff413c8b83002a2bb2105c3c1077a30fc7148caa80a7014c3fc805329a2168c3fd8279164d014e2d18d9918c212942d1952f2cbe043466b870f1a222ca2014d7970b46129420a843d0052014c10587f9187a3caca978ca884171fe462f41f98ff2321a029c029082a0be402987f929a2340a029c2f9005210f420a83db0b46129402987f919a9014e3fc8ce12ae2014a014c4150052168caa581f905f2082c68d41f9887a105401485a3094a318461f8caf071200e4a978caa80530bdc2528725278e59dc37b852709d654bc3f394d12cbe1d341dd87cd07b610342e28d7303f200a4224829303d212bc66682a7186912be17c8c870a0e3c64642444988920be4257860304521ff462f44af98ae324478c8c92889311243fe8d088893150c30184490452331a224c4b50cee30ca014caed05f22b4c5708f1915bd008e00e8023004e00a4143844883f31c943f3840d0966597ca68952f0f7a1324be881730ebe38740fc8286895727b40ea44a5acbe148429393c70f3212943a696a52cee1c943f3840d0dee60843de85f909925f443738e1d02e60f5c143852503f112969e38799094a552c2d18d850ffa08b458944a58ff61fe4aa593c70f3209e45884499814a23743a4448f90262b3a244c5591d9d11ee2df85bd0db660a2237c719103511763fa8eaa88af0c541e9953c88a701fc061439b877e077c1cd889106f1114643789ce88931eec37b88d683d72774b9d81ea888f1e643b743cb879615d4aae44338d3e3d52201c0ff2a9910064fc8ac116e2187c5a443fb865a1d221fcc4b313f90ba61168e5100250b8e0ea81d32c560b8c174837e87eb4dec2b78748837706ec96543f18b4e18ca1f6ca3708f50fae37b88b487d31fbc70343e78c5e19242bc822d2bba004a1e5c76f28a10f1e006864e870313ec494435f809252b21acc76f027d0cf66e882b0859b0f7c1668bf485633aac74682b11b5e56ac15fc3d32ced0ac69bf8e8b014a01547558e8d0e0a500c63b83bb04e24f1cb5c879b1cde35cc6a98bfb06224c6c08e889328960d62155c1d703a604d420c4237846e004a149c2bf1c260cf43178b31151e0a4c6f7833d057e384c1588dfb02c238542e285f11c161bfc47594190e0a319c5988bdd05564cbc6c742b1857e161c70942938a4e0cf20b0c2bf1c260584b5f8d8e82c30cf415f8e130fa6382c1588bdd080224d40e88cdd1bde0584149433d9c221ff4706433783825fd215fc7f91c210ac63178bcb045a2cc20b0c3bd0782319c3828e12819f54ec0b080ce852756fc44a88c32ac50a460af8ede84f71c0457f427781d6487a125c027095d03aeb3780ea848728ac121842d08624922121ca2b2c5108de33e822c846306640c897f881d70d7c075421184f609da0f5d15122ca06ac87140cb83a6075420a80ca837715942b192cc836f29b418640a787ba029a0cfc6470019060e34a84990d2a13dc30c862117d50606052961082f339f47368d511c723cf46d641518df61d42008c01117d2185c5fb41118c36187c6a140eb998a0f7466c40ad902e5304a1640538ff233e2022c7f91c09004630d861f1c6d003600885f1001a0114028965f31e654bc02988f516122dacb5c93df0a4e2d6c2068b4316ea2c7a029c62f0301014602280110be20ac400680110a4e1bdc02285f50be21eec31780a52d7e08b429c853700a20c4c09a87a10d4215e4c7b887b0462074c47481eb0722510a028c70526d21bdc38080a50f76195c51d80510e3a02b410887f30e221ed46e58e1b1ad203ac76884b92c4e1bcc138880680a3195c37b87bb083263f402981312e76245c39687f3067a03ac17c8d08808b00340088051008a597cc79952f11ea5ae49ef8527081a044c0a88179022208920bccb3f160a2dd45a9415196362c9c0868b190b12265a088c8830b1205444cb8b0e808b014400680110bea17c43dd85c508a21bdc29381110a6e011449b81350f421a843a9819e82c3021c37340458b8a00442f885f5001a01442288045080604440dd85370a72150429386f70f76196c32e8bb10c3a1d0414883f507f2139c47a8b0d0e3a08443bd80ac8223))))) (q (q (q (ReplayFast.packedGroup 6 0x24d4597965f1a662f6c30d839a88cf119cb5c8e0887af54bc166c4671c1109ce528805a8193032426b8e808193032473f4179897202c438a82730f720be437995c1059a21cc3a3931c81932d3424584d104be36b405283d718ea1ff4158991b02f25a946fe8bf90b8a032226bc7f91cfd134673f848b0ff259dc74044c5816a2bc2245c7f31d05097e73f825f014a500c73f87f907a63a0212fc7f91d0105e608f965f0e32638cb5c93df2a5e10340bc412d8916097c0968578845f1c5c358822f2ae9130636e86d501ca1d62145c4af051512d60248764895f306c38c87e10f365afc55d43fd8ffa0cf2003c00707f912660038498878f001c1e34211800e08421c3c007070d014600380508953001c2b4400d800e00320cfc007033d129600384a8816b001c05a4485800e2962240c00709091196003846488eb001c2c7446d800e1202234c00713450b6e00382da860f001c1834463800e374a17fc00705fd11660038d5c888f001c5e64409800e2af21f3c00714310dae0038b7686bf001c413431d800e264a184c007131d0bee00388de8243001c4c34117800e260a07ec00712f502fe003895a815f001c18e40a3800e19aa050c00711ed01de00388e880d3001c4694061800e22f202fc0072629017600389f280b7001c4514059800e1162026c0071115012e00388888093001c4404047800e21e2015c00700550076003807680371be438c87bd003614c400e93df2d720e8c37384e50b3e011a00ec531179607da00dc01b2d724f7c00387190a62148437c8735096614d418a98cf2b7a02943de840d0146536400e93672cc60124025826b2aa2236cbc28469067a18cc4db83af1dd5012e00384b3062a1be41a1834104ca03f474886b72a5626b408b821900562814044828509890126247881f068500763ad93c68037001c18a98cf0e3256f400e97f50035007600393df014a1be438c87bd011223c400e87971279007600387bd0e321be41d786e709821f740448315319e56f4498801d0cd229443328309061603e45e6966b159e0bec35b83c700b2011e319833c803b001c00dd8152f9a0d041308e90803306bc8d74017834e4452003c007095e006a003c71f0036001c02e80470092017c00e862f2d724f1c293879b27be016c0308017017e0e4c00c83a514fe001c026804b130a269c4cc8991130211e411183cd252d0066023804913ba137a00bc061000e007431796b9008e149c9ef805b00361f0c00c8017009205ec4ee84e280c3001c00e862f2d72149c9ef84a500b71034034401d898e006e0238049003a006c35c8061135e2774a4f805b1ae236c426e824880c3006c00e8a8d09a2001c00e801b151a07a435c804b008e012438f871931c629c46b8835f06d61374923405b803600743f88a8c8037016c00d801d0032005c023804900c205ec4ee89ae80c3006c317801d00c2001a02dc01b0c5e0074003805d00b607cc030c22d2d72135a00dc01d00ba016c00d81f31796135a00dc01d003626bc2938a3f00c200743148625156a5ae453a4061803a001c0ef805b002e011c88d85310162028451289d52152139c04a89c280370184317801d000e013400d8047009205d4bdc8527153e2a0c2028409147e2ad400989eb015e27541b5861d0f1e2a845759321155213f44e14061803a011c02484b503a626ba00ec00700ba016c00c8017003a011c02480612d7e0f9c0f9817b088e048423a85f509ea028423684f7131226d44fb84630f6113de003805b0b8a01740f984b5133a26544c685412fb6617447388eb130221ac420941909ce61844bf447580325afc00b83e702f6016c02e81f3008e01244ee833d0ffa26aa090c447000e0064b5f801707ce05ec02d805d03e6011c024812113ba0cf44ce89a10b9a481a090c00709ea04842154447800e0064b5f801707ce05ec02d805d03e61bdc22384f709f613d4436842a888f17c4280800709ea005c02d85f3014217c400c96bf07ce05ec02e81f30b421ec4223833c87cf0f9c2c385f10d7217c403085f300b6011c02481d30b7211d2280c05d009a012403085a90af10f9e05296a500b6017402f96bf00c2277c023804903a6001c02e805b009a01241f381fc89fb253c48396930cd22a6227dc5f1114113de02d8061188e61cc29d44e784ea0c0c38e94b6817f102c05f44e3935e137e3fc89aa89bb2a3453a858b15510dae4ea8aa1044627aa05fc36b017e2262257c7c30fde12ba26bcaa90fe62ad2268d4610fe1131e3fc87fb00a912be55687f9156911c62f382b0888f111c52a858b148d111e2ac858514e5001e223897900ba016c26381fd095e07cc0e08a0b12da1344a8e8971009a005c00e8047009201844b384f508e21de426b80a112c612ec23085cf2d764bf48f2919921b2450400392f889af131c02d805d0a6207f2268c4c700b60174a4044c7898e111c3d28978898f12bc26384d1082622a2268c44712f213441eb895889a3257c26384d112c212bca3f889510ee22a438f841512e60f9457644d1888e0f4c4bc44c7895e006400b936312ae12d6023804913b912be9ef88a888eb11d429d44a580b6217a223c7f912ed0d961b296a32a22111c20d44498c0a51da1fec10507fa05ea21ec7ef267110ce314861f1db90a668fd91a1034e487212fc79d0e424f5cadb988304be) (ReplayFast.packedGroup 6 0x1d743b483132472158c61d857b176a35640888621280a358a01ac2a306566054b5283b28063053c085808f0856038401f8193244606840e39747245227fc41b8563111a0e04018816503de06542ac8429071a00d490a824f241e483415182128063042c047803f2e8e20c44148057245e20dc44688350082053c0c99223085600c40fe862f00be0654059838f095a007202fc429242a017c91d82572c921eba059c32f06d6483491d95db01b60a6a01fc10b011e10ac1a5803f01c202cc9148143235a0d441aa8195241e05940a6d66b10e9050e085808f007e10ac076c0e103864afa059c42b038e0fda01fc10b011e10ac01f8ff5246900fe085808f085600fc07680b3235a0bf4085808f085600fc07680b3235a064c911832f241a442c06983f3125220d4aed80b5247502ce0e283b4807f042c047842b01da442c1f98195048e5c848d6814d01662084419803f125248d42af949d0c5e08da059c10b011e03b42158195048e5c848d68353241e442c03c80d307e60d2c05982c10472050c12d9214829b023c0858195085603b41239721235a0d4c907910b00f2034c1f9834b045607cc0b39235007e208405982c1047e54bc20f403f86a6483c069803f07e60d2c0188833255e24a429e814c848f023c08580ef08550536123923a81db042c047842b24520e2c0ca814d06a246b40ac80ed0216023c0fe842a8717023c0859229069610ac0b2843105375f3490a414d811e042c914910b085606540a680ed81da10a490a414d8216023c215819506a246b40ac834f241e05341f9862f01a600fc1a5803103e610a490a8a8104b6125c11c82c1311a0a6c11688210abe166c46c880f246a0e2c2cb43f387e60684085808f07ef10ac070834b045607cc9b58159032a46b41a98351241e48a417289e887e7442c0d083f707e646b21fbc10b011e10ac126c22b22de213a123d2310abe4e0a0a1c10b011e10ac7fa923507e6091c907807901a6050c1fb8835105e208c05997af058213fcb18920d049a576c296923b0936266c91843f792520bf62b19238848f034c085808f0326488c12382c5088606541f9829b104a21fc197920d051a0bf21f9c1b124710f3e4fd85fa876b581c036936a869b057c00e426984ca19c46ff9636809b0984026405f84d2017a17fc1bd08050ade9158201a20e06c48d24179867a07a4145409d85fe09d43838201056e027410d801c825f117421341138c5218945b24101825e047431284790c5500560808eb316ca2c740bc8aed002a2d047598b6503a2044a0bcceb316ca24d408941618a9a00aa00ac7190dee1c1456c870105f2058425798e3160e00541a6416185f205e41fb81611a8e2d6a199c72511a90146325805084f30c0c13a8adc83bf186c1994123ac6a5f140e940958a621abc7588ca28017597c1da800b012a0f3c13c89351a5a0e245ea811d0abe077caf58123278e1d6cbf691d70c4a369c4348649203e36d20efcbd51a5a157c1c487fd1baa0f1caae83f303be2ca21f9cd2d023a157c8d98b5d159d0f3e1da83cf07f9039637b80e4879f0f3c0cf864b079f1c9cb0a96a4876b002c04a89351bce0ed46d2965f17a634ac2af8b2703be0f3c3e997d100aa07dc307844c879f34ac5e9811d0abe372c0bf861b241257ac8d743b5879e0ed402a800b1bce2c9c4599401096d0f3e1da8055012a22fc4a48a1a876b025449a8d2b0016379cb2f87d317a6372c30d83b5108612ea1dac7d31b96150c9e685ad164d002e04a855f0e4e1f0c13c87f9076a369425c965f0fc22f4c3cb8625021a1a8c386800b09d22342005c0950ff21f0c13c83b50e4e1f843cb810d1b4a597c5e989351a56002c6d943b5898e2dcc1aec64b033d09e61ae83cf012a150c13c89352cbe13441da8d2d17aa2ca42eb85af11d6211c1f944d18c2e186c5e243b58ff20d7613c80950abe24d43938d2b1bce372c6d287950baa150c30b904b11ca512c467965f17a604742b684770d461e5ca10869d07b60884a03835d0e7610e4ac04279812a09e41da8de717a6372c6df88eb108e372c13c8bd30c3624d469584bb87e62c9a1dac27902fe1ff41da83cf8ff237321dac279012a24d43fc855f1a5a2ca45ea8dd5023a175c30d868f235e160caf583c6812b539c04a41238ffa375204acdc1012a1ff46dd4095876a539c6e18dab29ce1f4c6dc965f179202541448506812b2c742a097db11d6210447388b70b9e12ec62a8095024636f41e7934e876b539c1da448f8d66123a245c69f2f511226178818f831e06d4357437f85420dfa0f5ca3d1946042c0f54467872a079cc624457867a122476643e9a4524ffc8ff43df82ca4dacb4480e12e6661da1ebd2d325420d4c8f743b180b6082a1cdc2591de90b361c7821b05ad082e3d089d681cb03944b44045859a1c641cd8cdb07ae380c0228d8d07be0ec463295431a66082c1c48e04876301146c682cd0736336c1eb8e0305f20ef400a95431a650116b5f8044873701141d8846707362f6cb2f8e09165e1fd4116439b876236341f48467073634cc49a82cc873737ec22b8e090fa60ac4307839a88af37ec313839b87362cba1d8c3e9062a3234268848b1c0e1bdc50983b107d616e422b448b89a251921f4c48b07d23824268d8e1008b011470343e989165afc1f4448b9b1a0b3406484671bf6)) (q (ReplayFast.packedGroup 6 0x15da180c0550c0e2332141c60d06b5004e11696bf002509961b08ace801f003c195831505060c0418d8af10966003c07784c5205e09941a0400fad7e0c74007835106990c06b5f831d001e0c549c38301076d0d460068d148507464c18e800f274210149ed8283063605d41a8834d098a06f44764351863a029402883ce869b193c62d432b81de4dac17986fc84cb09941a6431d863a006c0529403001e0f1c19e86010c650c769e3879b062a272c179902e86030704180431b862a03c418d8f1486030f1c68a426b89f215e212cc083099615e202ec2850055003e18a800f068605a41a382630639003e0b1831d062a058c02e800f15e209ac424400f82c612c400796b90b49003e0078259062a4e1cb20806d02c60174258841f05d610fa17ec2eb1229096618a825902c6017400784b10e3a09fc33798cf05de54f452685270b51096612e82590681017618d835e801f0bf4ab7979105fa12c418a80a506860d1c0b48263003a01dc00780ef0b4e340402e42fd880a0bf425883152e7a0bc217ec315080a0bc4293864d23261f040f1830105f90c6e13389be86030a141d78ff3060203dc0e942fd862a10141789791076d0bc61a1834704c62b3a175c38f07220072171c2810dcd0b662fc858685af14fc4a484790b0a2302167c2cf0f5a1ea486242cfa1821eac86e41438286135476e4201840206cc0da90ee859b1e84aff837a858f06d40d990fe8577442c0d891ac8553485c221921c83cf079c2338bd6854b4bd40d8913c8023004406440ddac5a1bf2001c14501aa1ce40c680dd216e41f482e8003215908c65f7823118f10a867ae8356853f02244ed845085370a5424f8c2e852310f4343425bb1822e2a12bc5ed0bd60112128c4632f9504ce00f80250f4204ca127c1830a4e0f52123c0352f8a065a11fc2e52edd08de00d83d8845300a41454039a80a1e5c01c42158bde0b3a051c0f90efe028a107c1f70c65073e0c9803083771ff41124193837e07da0c0c6030451056609282c71525053e08d81ba829b1ef424641438fde1ab2092c2f115450446018910a80831d4c020410b8112114a07dc3ef1aed03ceb5c8d7281bf1b8c26040518c8e0142065c1c9123901ee4d4897480eb219414f4057914a015a01ac2bb244500c60189635019601d415480350ed640b42189000806b00c4b1a8075055200d407680f300f63f0c217900080f700c401a963500ea032ca9c80a52e7601ec11b862f01f6037c52b8ee881f758d4076945f18e625ac0ae863281bf18bc076815b2cd60fc203dc0312c6a01d401a80ed019654e4a2f807b026a04ac09880fb0222042c3b480df00b504463cc831a821700c403a8035019658d407682a9014a1d24192857c81f75e7c03d856f2dba15d424c84f1135903ce01880352c6a01d407680cb05520fa4198857c806b032c01a922881bf009452881190cf20e4c639409dae5e0ec201ac09d018a032c0ea80312f3e5c44b1a80752a72517c15482a100f6037c079862f03de08dc07d80350216044443a859b10ae08cc0f7814c8223029452882ed00b61b643a4410b8f420e4c12e82ea806b00c406f807b0196075403a96350552517ca9c979f2e22027406280f30c5e08dcc66809902161bc43ed8034821751141ab40fb8eba1da4326857a81e7595c0fe966502be31cc457875d108a215c1288034813b032c0ea80312c6a01d4a9c945f2f3e037cb15809d0a3e07f4b32845f02be31cc4d2875d2c9a03aa04ec0cb006258d403a82a12f3e40b43ee4075806201d47d3876a80eb03cc0189635019657c4088807501f602743de80eb205903ee018811100ea1c6cb15409daf3e58ac25f963501be147c0fe966502be0a7a03ac71d006203cc0658fa701da58d4bcf8707021609d4a2f80a501be12d418c812502be03ec0fe809d0c5e01d411b879d047a060415282ec824b0c641a181092cca15241ff41118196065cb9d81d4821754d416c8a5081e703cc07686bc81e7032c018963501e61dacba0934b14d20f7c3b140f3806258d4065807b01be075407981fd2cca0a42079c2cd062618bc23482370f42166c2bd88570ec2281a065c03100f6037cbcf8fa70ed6071c0e780f30a42032a079c0f300623e9c3b581c7039e58d4bfa979f138a0b8a079c0311f4e1dacbcf81c7240e58d406f840f2c5603cc90d8391071e147400e40f38706110490a82a505520b5a018c031021600c4070815f03fa04440188fa7014a18bc11b8143242a03cc3cc876681e703cc0708fa7038e48a40af80a50082082c075956f07a65fd429389bc81e703847d3973b038e48a40af80a50082082c0a7855f235a068416082d9241e5a0407981252f9a20dc90d886308420854911833b2419050e0188111038e050c914414fa35a057c1a88355243605349074143884610a49118331243504460188e2d0062042e40483312436111490340db863e15e2059c515124a13043d3405f8eae1d842bd4057a53622948ef8353258d01063ad8790807f1efc2de875b0ecd00d6960842925a900c621580e1212a458c01a803f03e6070c8d680310c9a48d201fc0351a7210aa01ad163212a10ac0ac8167235a48d401a803103ed00d62158165032a458c84a81932446029401f920d006a110c90a403f885607bc0ac91ad02ce48d40b29163212a00fc070820f068a) (q (ReplayFast.packedGroup 6 0x167c4f180d124f1008601083930f7607dc13080270dee1c6438296b90aa2167c6a3859112324292013c39307f900861c9833d02ee1ff4616401d8042003c1c981f700420cf4b3b868b07b6000c00e80fb0d8e10942cf802713c60fbc0688aae804f0e4c2cf81f702f2154493c926313c234ba010c02107b60f4c9ef801c80430f6c00187bb004e1d4c3ad8043008e1b6c010930b01f5011e1c981f707b6009c0218545012e152c2a6875b0f76011c2df87cb0fca03ec119871d05c600aa023c54507260cf42cf85b70c65010e2a28393067a167c3ad87530242043c107402787b6009cb2983d301f5009e1c989350612009c21281f702f20e4c19e80030b3e154493c87fd13c230b2013c00307261eec364842503ee0e1c19e849513c60fbc0f2927507c236a408684791b89008637286db099e13342e380af1e7215343a4401d8e8612741f78cd080070e4c054801d264e167c19e87a50f96000c0fb811f0be613243dd80210e361b9a010c0612c3e009c20e80fb0041009e26480c2803b02a41c987a50f921f2c00181f7023e13243dd85b7003a167c38d84b101120a7c2d48027008e05a417d85712a82146c2ab8242803b02a43d280030992010c3e587bb0e3614942958089053e009c0828065003a1164536949080cb02a43d287c90f76132400187cb053e011c07f886f07260cf402181f7023e05ac1b380210e860e4424e80bd19a1010e3e587bb01f21c6c2284023ac3e049a010c9e724de190c97940038012000c1c9833d023e07a4097400987a611b2001c393067a047c097870507260cf408f84c90f761bdc38d852b0dce0084042808902de000c240842503ce03ac20c80092ee255ac56789548013279493740038e0a1c6c264852b0dee1eec3738021010a05bc04480a90b6e09bc1c9833d023e17cc2e284ff0b3e000c0df80ab038201bc22f968103ce07f4b32928f1a1e16640a08477089e112c00489d70d6a3b7c1bb878125720eec11082d10d3e008c34080432576110c9624043885a10c49534023833a0a5c41e89070d0a043401183e301a1008e8608429216d002616083930b3e09b437b833d034229149b682f70e6609ec13e80a100120b3c868845d1375002601192c523a644c48c3928725260d5407a80790011008e4ae8043016e008c41092a107ae0b548f74043885a44ea011c0b7103a208452e84a110664ba403291e280070e4c054859f0e0a1c6c264852b0dee1eec3738021010a16dc137833d0342047c2f980230cea03142cc8525089e01cc3d180432e765fdc1ad8bb905be0b4c21b86810005010e3dd852500e60e4c2cf80a5008601c2039c0c513ae103c0ec837502520c1c6b240718a4a031403982df26da01c431a40738726167c37b87cf04da17141dd80730396359417b80a124d610b492d40a1866a597434086f3306901ce06281a117720b4c37480d480871e2c06282c1034213fc3dd82eb2daa29243d1804317720524193832505a619ec0ab824501b25e1405c8a9d1042128c40740238dee1eec38d808900460a1c24c82090f4601cc4aa852505d501ceb9d963d2fee0ddc03981cd09224a3a042c393067a047c26487bb263e586c25280a10b3e1d6c2a68d0f010a07fc14381e7067208241a0973b06620df44e24085810a030425393a68043132437b87bb0e361b9c38280a904de14ac2f98393128e042c2cf8a11057e586c050875b2b2a0c7c01080850666117cb409665043d0cce1c9859f067a074cb9d8340863f28441c9833d050e079c104869d06820c7c6ab42bf89921eec3738a11072602a44a3859f067a047c2f985b701121b240f380eb0832428c340926a823f047c15f94d10e4a1eec1c393df01ca54bc1ce85250921079e1c996812cca255207dc0fb03cd05de1c9845c80bb05dc02e83b8826304c4b40422f860e08ba074ced90c06157c2d18333185603a40f288eb108e0de21d7cd951ded068e0d191b3222206bc92c439386ba4054028858687070e0c00e438f83e211a41c1c67905f90c262b983ea8497046419d824a849f068412742db877e0f2462f426182f2079419e420daeca3a643f98e9c820f041c2198e55144639aa083cc17143e30ba023c025003e041c02341a9884a001a066c75b2949032e9fb800b1b2d0246aa3808b8e0a32c2003c00706ba50bc08b95772712151404581bd0196072c1e38d010611022e29b8539285e1b6c37286d32dc24cac2a283830b3a01dc130820d0eba153c066400786ba59f49c497dd03523ac41c180912f22001c1ed841b2a8204943e88614800f4e240d483832f2202442ce859b2dc250bc04580070a7201dc53686d32a66153c16d97850485098636d86e5041a54cc1fc8d28841b1ccc540826108fa1d74106438d81c219b4607438b9b0e1fbc6c24383adc24cac2a298710d5615e215bc1d3266a1fb20d4c2ff2ee60f1a00cc2b7003244320a7c14f2596475c2b091d0834729f40d181a886f70c54817436b806235bc903407faf8a57b4010955b00fd0d464ee835086bf15bc105435183a60a2a07bc0f706a10d6e05283fa86af1dfc027435187ea2eea192c0a5064a1d221a0c9090c2101162f185df0089042e39084c90b3219d4085848708e9069e0d39072865718ec90242d989a60b620dcc1e10371030e2cc80c3008d0c761e185c0845f08bc4ec431b80b6) (ReplayFast.packedGroup 6 0x4083427180020a6a11bc001046d09be000829084db0004a5a425b8002096a134c00108650556000815480a70004029424b80020a52124c0010c2909160008e20848700044a842298002221a110c00108d5087e000880c84330004447421580021dc2107c0010d89083600085b28413000475341ff800222ba0fec0011e4107b6000836c83d300042c641e7800213ba0f2c0010bb90766000897c839b000463941cb800230e20ddc00115fd06e60008c04834f00041d44137800204da07ec00101f90676000890e833700049c841858002385a0c0c001294d05e6000851882ef0004a4d416b80020f620b4c0011ac1055e0008c0c829b0004682414b800239320a4c00117e5050e0008bac828300045df413d80022e1a097c001195d04a60008e30824f0004733412180023afa08fc0011bcd04560008dc2822700045b7410f80022b8a086c0011625042e0008b62820b000459440fb80022d5a07ac001170503ce0008b4681cb00042fd40d980023a9206ac0011d3903460008eee819700045c540c580023622061c001184d03060008efc817b00046c240b98002346a05bc0011d7502ce0008ec2815f00046f540ab800239aa054c0011c69029e0008edc81430004300409f80022f9204ec001191102660008b9e812f00042fe4091a106069c84b408f822a044c5a4408b800217fa044c75700c20dc203cc0012c09002e00580790112032a005c00b0bd617445b6400b8116029c9fb800b0a62365a045d6b91d46022c9fb8dc081171504b5c965f18161ddc1d08781278d0226b2f83112d721c643de877700f24f1c3ad87810f2e4f7c1ed8089030a022c377808f190e3ae41e096f30606205c9fc94130d3e530448186c31e521a0a047d6b92cbe01e49e3875b0f2e0224053408b814e0a4a044c34b0b8a179c434847b2dc20a4c5f18e2b1bea4f8424a84d8810b0004aa1851080f308542374073800224ea038c0010a210196b5c853100e201943fc8bd318162ff45f183c10eee179c37787c7014e24e45de81d1126a2fc41cc8baa80e30194036c0012a86066a032c0010fc614c4b5c806518562ffc6068be5177e0e242938bf3000216243b987e3177e1c64a9793f7184e2eb447c86630916308a032c7f900ca149c5f840658a622f8c37787e3177a1ecc25c952f27ee30945d58911005a2e72031c8611f4d013e00081428087000429880628077000462687f9189500b61e8800e805300041064027800215740f685cb16c500860008eca803b000468a40098002013a001c0010ff639e2000c027072601540bb801d00065afc0048edb000207dc0bf81b91859000600e817700125afc6f483930b0e015401680290076148401080011b0d00ee014802d02ee5afc0048de904e200740018edb072601540f486f70e02161c2e280a50f9e1eec73483011e2e2a2c4758e33108250640ce986701220e7c0478d1d07b626ec187871d041602642bf814b065e11943fb809c805300b40bb96bf001237a400e80031db60e4c02a81e90b0e17147608603063a23cc068864480130e4c37b96bf0e0a1eec38c96b9278e4f7c3ae879b008600240328029082a605434d97cd15d20d14641963d056d0026021801d07261bdc05287cf278e1e6c9ef96b92d7e161c02a802d0e0a000c14780650052002401d98db03820aa2004c0091ca6180c72540658726015400181f702fe10ec195923680870e4c023403b83d2360c8549253065e28ca016d6bf005a1c14001839300760b64634403b8e0a000c649801d0e0a17343fa8cb12d724f7c16d83db278e1e6c01d402d805a1c141c9845d196100b6052801d07265a94a01801b0b8a0eec9ef83db2d7200b443e98f300771c140018c871926317c0c08c4a805b00743828003072607dc0bf833d192606e45ce401d804e00745b08393005a0cf200ec01d07b60e4c19e93df025d0076001804307260cf43fe80650a860e4c19e8603003a04bc3828ae104e20ef41ca8393067a1c644a5930b0b8a2c4401d9365045101961c9809f003a3942030c0b314c100760bb8003003a010e0138b6c80772c9c5888ae1168a09c498d942308910076394801d0a860e4c19e86030b5e23aca0c8393067a1c143fe8b272a8e2b8200ec54307260cf430185af11d6211c00e840d080e0a2c1c9833d04c20de4510401d872611ca004c60b0c0a3a8a001c177003a0e4c00180f3000600241c98dd70726000c00e83951ae610946ba80548007010c03096bf162a010c03080031a8e2cf45ac8b49084a2d9414182e116fe0f145c2803b05ad018600e87030006597ca9798f315da5ae40dd4043808601843828d47003a000c1c986f70e32597c03286a709d501961c98003003a4f1c3ad875d2a5e5ae474286a50dee0294a01870309664b8cb31806d129a1adc1258341068a05cc0b7821904d20f9a023d6b90b3d010e0f480030086011c93284250a12002415e8755280222ec4209312808f000c4d8839301a2167c0f48061008e49e2030c3931a8e000c36540478ffa182c760400980120072021c7fd011500860f48e1907ba00842f182a6805b5ae409740218fea38ca00ec02100060e4c3dd8d470e0a5afc0fb833d04c2007438c96b9029a4f1c9ef80e50b3e1e6c742813d2ff209243408456803b00841c9845d003a000c02184250eaa106c309802c8087)))) (q (q (ReplayFast.packedGroup 6 0x2a011c19708560dfc159802280db1764031406580da1fec032406d80da01c2085c10b17961c2c3f7810b97960862022c04503cd041618982fc807b290c01e40178366005a013c62f004d03c63eb824e81c706841c040418ec20102062c0f108fd02fe01c8c80817309f43fc80c481274f7c00e4081934a0e6c35a400980121d840d0876b0142134c072854d042a024c0c385f72f7e2d4450187b1035a454419e86130c1e13b404092010efa242a049c0090ec2068404980a0805f1dac0b0802f1255024e2798060805f38b41dd876b005e202404180f902f605f464794c127ee16ec3bf834c805f00bc04180f9017205ea017ce2d033e00bc3b5809304764822049c3bb037a039410a891f017e158c08a406580ca0cf2017ce2d2e761dac45c8105005e41d40c8907f2f22003483e8639067900be3b5973b11725fdc0c6973b0ed622e40cc91bf2f2246f4006808301f205f42dc802f02f604140a28c8f149a132c121825904fe217427f8b6923763c248dc84f309360a4c113875f0126229c07187fe820b42040c691c081c71dac45c83bb01c609540c6907704a641e2071c08302f6038cbb092a282034d74102879d121a0c6a055cbcb003900867a68021015503563f98054815302a42f480d481eb144caf440cd8db21b8c96440af9a9a02bc3f9811e8163175c137408584360ae2032c07100da1c649e993df01621fe402a83db00ca305404293c7019a2ef40008be317a655c45fe406580ca01c403687f90e324f4c02a80b10a62149c399873117c603d42ea81011b8e412c610876d11ce1b3c339406580ca01c2080c7750ca21ecc6e38543102a03d449f940503a21e040008bbd12460c445e940fb84da06a408340cd819a1f82036c0c100d903d60a487f917e103ce15291de81d317ac2ec825e81b318bc0d48012819708d400940c38182105c9ef40c180024f1a05ec0a506c20d8c13940b1816202e61dd800e81630f3400540ad90a6073204fc2bb247101769038d6f2471005605281a10f8207dc00a80e5026e0cf402e8c97013e0004aea96b906b1027e09b80e5034207dc304826124f501760d081f706d607aa00ac33d002a066c0d081f703c21fec2cf81ed2409005622e833d034207dc18a97f50f82029426380cb02ee043c07d8001137257343a4810b15da15342a5858505f20174203810d06b204748de91b12f12204c186400b813e002c12496b9002a02b401c80b101e502b6056852705160924b5c801527be1ef4005813d013e03cc05c86250226550c052952f070e043407a84950712047423c92cd06ca47a205cc4bd27be0f6c2a180b10516077c10188e515da512c208810d062220aa058d3df08261054086952f15da2dd407a400b8ff2092405887fb067a24d4588800b16a902c612496b90ff20924a9793df2a862bb420b8039044902b6056833c813f2c9c3fc8104813b2b6c08785d115ad026612d8b5880e729dc1248a7705d218bc00e405596c20154009820d00e62f2c02a407380aa0264116405580e601549ef93c700021e6c20b4055813201549ef81210822357c0058e7281331fec09040739d821fbc0904001a7be1034000840b0a4e536404c87bd27be1f7c00085310a7223bc206840b0a4e53643cd8073078e191c3cc955d013a027c05880b708f628743fc8c150c2e2fc205bc3a5001d02c64ee83a50461027e145835117de1f1431f4099a7be10343cd8799000201cc1e3955d08161e5c00d800f074a0f441a889dd0186050c0a0809f19ee0262039c0b127be10343cd87992bd6000404e879722de193429885270c96124c23d807281634f7c2068001013a1e6c3cb8799074a149c115916f0c9a5544af58493029e10e40c4407382f20a0a000c33d000202743cd879727be102c20680730ff61ff405e80c1025e02e408083e5024e21cc29088670252304c056400180024f7a056c7fb0ffa04f2000c33d013a1e6c3cb840b081a01cc3fd87fd017a030405c8101024e202c000409d8f3203a479a82330f321ef4058840b2cbe02b404e40b184661e6c3cb87990f7a4f7c3ef840d013a1bec0a88527019e07e40a680b11abe3ae46058e4b050e088c891861f1d4614c425440b18f321e6c3cb87f902d202dc0ab814b044602c4891861f01b2006c25441f9a01e4d64a99409d83f20272143cc0b1a0602c472542338f361e5c3cc93f700360a4c119814d050e197c085428799ee02dc3fc8eb88467357c3fc8168829b05343fc8d0281d31e643fd87fd024102263df871d0df6205c13a8303015a133426794c105de022420d823301d10406111870f02010a0e14191eb1ea647c2141c2832606159c97f42839ea64c02117c3372a71029e26a80a683cb1b4437182b902d5070e2988a4a81a30794713847101a106f6bc88282826318bc00940178362005a095c04f0342041c30f8f4c816b02d409a812b034a193c0de81c5038625bc29b822f24520714b5781bd026a03ac0988315313e246c5368af0816b02d431781a5ad72007205ac1a5237e02d402a96b903de15e442880770a6200a413797b123ca118414386f52da102d60d291bf23d61eb43d491d5016a47ca0d2d1eb03ba190c32780552d721a5a08ac3cd077e04520b0c1a5244903a63df81610931000600080e8850f00041d7428380020d5a13ec001071509ee00082a0820f) (q (ReplayFast.packedGroup 6 0x72030c05903750176c46815480b3205c20c4055804e0072025c6af035a06cc089404780ee0c14489404382fe002e1ae802700160364124400b8016149c003822b22de19b4b1680ef0a62213c9b5800700ca009c01480b70836107476f808902d500a6079824904de17a4014400b8352010c02381310072002c79f835d010e16fa023c0430a4e293400340438086012c0328047002d012e021803903a5011e1ae864f00860d744ee85311d62009c02382310491011e4ee81a1004e1efc0dc83a50e4610740238817055a016407c404793ba0684391800b01462d3a021c04306ba045c327802502ba04ec28580708087001cbc083c6807303640ba800a802b07dc0bf8014805f02e43f9827c80330064060802702fe001a013c7190f7a009c9ef87e12d72550c060952f0e9a1d743ad8039078e2d745b382650086030c00397910e4608f41a1852702d653ac01740438032009a01cc0272d7200e4098805c8073009c06080072c5a550c06187190fc21d6c3ae952f0e4608ac11e902f0a4e05ac1c6802f860661da013c719305207f401393de802f005c090402783ea1c643f080472d72009c38c80fd0b7216dc3de879b0f2e00bc01c80a102e605bc23784ed0a5e124c22d83e70422081c11b96992fee1022017c33d082e205c017810d041d00be032860f03d21ff493c807903c20474972402783ea0cf4023863280334f1c3cc80010262002a008c1150022192c0d24011a456004403280190c5e009c00980730015009e00c801100ca076c013802f0062002a017c02700160044032811503b64e240138ff50af24f7c070802f0056129c175402f822a4e247fa93df0e7a00ae02582450ba609ea013c115313e0a1413f864d0022019406d81da80330064b57801c80334f7c0088065004e0064b88987301a2060401582930bc211c2015c60d0c460ac42f38df2803300646b94027822a004403281db039e280403289050015006650080270c1a199a008c1a1000d002602e8248800f001c008801500120d7432682f3247248dc8b285530051004600493df0182001ca9780152d7208ac015824d235e550c9e387190c9a105caa8875d246e285c0298055244a15940b580ad246652fc4938278800f005400480650022010c00396b900ba57ac1ae8531005e027a003c0110012019400c800700c20202003c0070a4e04aa021c01100120d7402140618c4e0352021c01501c207ec716802b0ed6002461d806d00c201740188195043e0e24021406d802a038461d81f302ce03b403296b90af2144c0954061802a038461d806500c201b40184011802a45bc115884f0021020602a87f90165006603286250a4e0082008c00906ba006400a822b22de0024032801101c2140c61d808100c21004082812d047d020600a80e103e6059c61d8503003245bc018806d020a15e417280f480db019413880f10bb2029a008c065013e0044032805d00c210940bc8521080101861cb9873011d0176060800a80230024032802f2d8a012c02e96b90a3e00440ec86250339017628f8106809717ac2ec80c8805f00240bc825708f661cc07d809880330054032801903f603840f98167059a0ddc71693df00560c4c76f86b50102495410295cf05ce1d6c0b5802f0212249c0258182805f586c1c6402b9f5600bc01587bf0f7a0054004806500ba28e412580f1014e0d74036405d8f7a1f0420d876100ca5a240f980e1019a3ccc0d88f6e805f3eac00a80651f3e06cc0da8f6f01da3cca015c7c10015005600480150a621efc0bc808b1f4d005600483c700ca00540a989dd02ba029408f83cb06e6262a00ac009002a5cec08a802f00ba00ac3bf820b0352037c42d8061133e022a030c065002a5cec017802b00ba00240f1875d0efe082c08a800101be0edc20f892f15860cc414c833b03525fd43b58091192e05e428f844100c202742008a3280c3019400a973b192e0174004802b0352078c0bc851f03b200bc00081eb01d209a202ec0150056058c25885a4805f0054b9d8065001600bc0b581150ed6002402e81550839017638c852709b61bec0674015801200541ae805d022a018436693d30ed610ac124405d802a047c015c3c70011005600480150c9e00543b5842b0056002c052800900ca2d9c02e8c9700c714c40bc405d8796018cbdf402ba98216fa00ac35d001307dc0048065002a039402e4015802a04f40fb802b2e7602a40054063ab9e031a02ec13700b900ae3de800900560fb47d5402b8012148404b818500c50056004806503ee039409b8c968013019400a80090206170c2a685450272056c41687bf2e7607dc3b484a500163b7c35a80a902d607fc0e6829d011a00aa004c065002a040c0fb806513ba16fc004800a820707dc0818a4f00c9040e081973b098604bc09e84250272002cb59806b10da04a209ec01500c904be0cd813e8207040c0fe4129814210aa086c7f900a9033635980a5028e0dbc06640df84fe037a00bc10d002e43ec0d591b68033080400c412182422dea043c0870a1e3fca058c0b1009d049e3f1801c81f32404aa080f9014a0d8435a41218ad6398208fc0a506be0f2a08ec3a5001504560c381d500c903ce07982c7228a06bc8f8411399a62aca087c18f20d5043600b81ad036a43c2054c0650ed6002421540998132095c054407181b2) (ReplayFast.packedGroup 6 0x1c38e853106ba008c13787bf146a175c0274007803e003400297f50032005c00d84190a4e24b40034005803e0064028801f000e07c40f7800b001a5fd400c8005002e00ac018803708326424c6a83f92de500de00b801f00320034bfa800b005600c4a1680eb245100d637d853700ee118c0424025802e03ac01780af0042013c44187890c3a3cda00fc00d2fea01b2006c035001a05ac00f8315000a072c0128003000e002c0d081312f3207140e381f10646042c0db805100c6485408882c5006e19e490740378006005caa88239102100d6006803b02d50096006800302d6007c012803708550096006816b003e4da4298801c803f2f2c003400d8006007c006845f000a55ec0dd8003002e0074c6d902f0f7a009c38c833f10960c6418b807f0dea00d43738049012d0036001800d003f065c147892a801b003429895ec801b001c00b8003205e0c5c0f781f1000a55ec0dd81310032003401a871d0c9258040e280ed28560bd453c84848037000c00b841901d6280a006c017083206ec13b40058dca1b743718003002e0034002801b003e00b440b80eb0032009cc6d8075004a232407284210069009637286dd0dc6249cc198344803f006c00f816b007600940f88006807702ac00340258006007c0b583a704fe06dc00d800703de01dc48d8af0803f006c00f800d0006009401a801b001a000c00b902f0eba1b743f4803786ba007200fc0e72a6d006e00680030036007c495963503ae001a00fc01b001a001436e86e30006005c0b583a704fe007c1a29631140a000c00b8b250f260d3c0038bcb005d007e00d816b04fe003400286e50dba1b8c36a8003002e5fbcc028c4900f61e4c01b82c30216001a00dc00d000a1b943718017005a205c9ef80ea801b003400d8007179601b200dc01d001b000c00b80190036007c01d83ad06f6065c178800c8077006400d86e50dc6000c00b841900c20a041ae8246803f1b943718017005a016200dc0170746106413a816a800b024c1ae8019001648a429880b08007000c1ae80048023005c057802f06223864029971c800b01540728003800600141b480050386000e0038003078e000c317801900264e2400280170b3a0464b9d801f03a6048c018802d0055000e00b801b1776000c0e980068007001c002979f0062004400d8d730bca177c0019873044258aa001cd730b9a000a00dc01b0f8201b200dc00700224e2400d81d30236029400b803b016a03dc18a806c80774e24114401b845200c2008d6b9000e005c5dd80bf000b001401d801100360052008c03b0022001429081a52e222b9a01dc5310009004600285310c61001600380451aae011401f863103e200147d380112446057c88592150076485400b83292cd60ad443a81bb241e5e64162810a807710d490d4011802e057c31897cd000a04c400c803f007601dc0078305016a046c008403b814a166c02696990ecd00167fa803f008a18c40af813103e2001401d805d014a006419d832d066201c43e080410dc201cc0e283a30f3a09aa039c131065a029400b81db023603dc05a4071802e05ac20c80eb00220a24231902d227a4b1c869929b251603dc24b80d306924bc201dc0170a1a2a04241935b26b250b40e5400586620cb419d815f0c6204c40208019007e011400b8a3100e20d6c3ce800502d65e6408580730396071401d89c1048100ee00c80170076472494892a906a600ba01dc03b00f20a3482f82c5215d01e688f82c524fd00ee00b803b00f2448487f8353226501e61628443252901ce1d1991d059100160d08017051208bc26d8add083203acc8e928b227a4af416480d7000901c63e081e4807f029401f8185003202c2022c03102f2002c0224011883203ac008405f802e271c3f7827a804b55bc0dd4017804a005c02f812702d5009600b801d002e2ae40364017804a005c003405b89122a8a00bc05b016e009402d87e300ca01c400b80730a4e14c4336802880e700941264017804a017c03285272f822934087973b002d01c602d87e300a1017e016806d004a00b4021405b8086009603c862f002604d4189805f041615240128579078e129c1c7402580e201e431780cb02d6004c02f820b0a92151c1088025026a002c189859b0b3a0e3c1c184ab00b61ad405e809b06162b7202dc07931e618bc009805f0416152409a80cb00160c4c2cd838f0956103c2ce838300e205ac052832f042e0abca21805b136602ec43d82aa80bf01c403c862f0026032c0b58025026a1e8418986d10db21d842c0805f068a61aca2182a30e6a07fc348405f80f218bc009813500be166c29c82ea804b04d43d08313014a0cc4039986b2886020436c805f02c6166c08c80250d220942040c1e30ece0f1a038c07100f363cc00e4071862601c41a3834304c60e4403b407180e218bc009807902665a041e3407980e218bc00987a103c65e447fa864714d101ce2bc877f0b0101c6007806c8087010c003406d803a0056013806d278e5ae400a875d0eb608b4038807300f202041a1407380e2009c9e3875b0eba5ae4a97816b00e6021c03cd6b9004e207c03c4087868a0206247807981ca18ca039c7190f7a086c10e892705465f0ca994071804e00549ef8415278e1d74a97871931b601bc22f8631068a40bc0b589d1043a1adcbe5406daa86))) (q (ReplayFast.packedGroup 4 0xa8ca1680e5026e015c164828319750046002800d00324a0a006c0051fea000c002962d002e000c00282ff03ba01b4317800b0086004c0e081bf2c0240bc1dd816b285a03ac057802f2ac2225ca0c8805128a0054008800d00a202d200ac01700550036005804f0c5e004c2af81a11252038c41c981109c200ccbef889b004218b428f8208800b001400c8014800b00140364007803a00160288003000a5e441e34005800a000c00b802d000e5fbc2ca8125001a0194a89804a801b001401680070006005cbf7859515460cbc1d581b92cd61f04098816d02e200340e4801b300a084c034871d064215e44b284f8803704c42938ff30e3a0bb443a859d078d0036098802d0006005cbf78595154606e442697cd008e008a003c005005a0c5400186fd034e06e4003800d024a006c098801f109a011c574802382b2042a00fc13100060724c268429152629b403b401b800a0034092800300ca006c041804b000603fc005817c8037016c032400d800a00b4be08002800f000c1d5801708aa0b74b1a85950e9e50ac035800702160b2401e818b0595001e001801700ca51740d140058086000c01c8131070a017c0028527012a14c41e38eb10b3a2a8c01a83bb04ea0092002c003002e05ac551807d0b2a5fbc2234003803e003400280190006) (q (ReplayFast.packedGroup 3 0xc00280ef0016059400996652d0e01dc023817517960144298826704ba006c085400b81de003400287c10006005c005872d005a00540c9845f0d3600440628f15014a069c03389d305e90056002800b005a000c077800d002e0bfc00c80510a6214dc293866d002a00140f78315060e06da005cff5001a005c00182ff000a024c00c80510a62149c005866d0c6e00b400a817102da0044098810b034e040400dc1790591005601480648027005cbf64011801e0012006d62d000500160018017000a0bfc0068019004e28a40c981f700de117cc6d83850a2e1d743cc879703825ac4248823d0022057c1a2902f02d6) (ReplayFast.packedGroup 1 0x90016001c00280010006003c1d287e480170014001800b03820e9400980dc8017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35986 : (runProg 6 (evenMask 217) (s35986,get4 s35986 0) p35986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5971 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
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
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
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
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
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
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h13 h32 h64 h78 h90 h96 h104 h106 h111 h120 h124
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35986 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3331,Z6480,(R u1 Z6 1)⟩,⟨(R u1 Z814 1),Z4398,(R Z7299 u13 13),(R u1 Z814 1)⟩,⟨Z1573,(R Z5020 u106 106),Z1573,Z1573⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5666 u106 106),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩⟩,⟨⟨(R u65 Z208 65),Z3574,(R Z6761 u111 111),(R u65 Z208 65)⟩,⟨(R u117 Z1065 117),(R Z4638 u124 124),Z7499,(R u117 Z1065 117)⟩,⟨Z1790,Z5158,Z1790,Z1790⟩,⟨Z2634,(R Z5766 u106 106),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z427 65),Z3784,(R Z6914 u111 111),(R u65 Z427 65)⟩,⟨Z1211,(R Z4801 u78 78),(R Z7827 u111 111),Z1211⟩,⟨Z1990,Z5278,Z1990,Z1990⟩,⟨(R u117 Z2786 117),Z5868,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z649 u78 78),Z4056,Z7109,(R Z649 u78 78)⟩,⟨Z1393,(R (R Z4895 u78 78) u124 124),Z1393,Z1393⟩,⟨(R Z2241 u111 111),Z5501,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z2999,Z6206,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3385,Z6550,(R u65 Z29 65)⟩,⟨Z917,(R Z4502 u124 124),(R Z7357 u13 13),Z917⟩,⟨(R u32 Z1607 32),(R Z5044 u124 124),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2417,Z5688,Z2417,Z2417⟩⟩,⟨⟨(R Z276 u78 78),Z3633,Z6783,(R Z276 u78 78)⟩,⟨Z1110,Z4704,Z7625,Z1110⟩,⟨(R u4 Z1834 4),Z5178,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2668,Z5791,Z2668,Z2668⟩⟩,⟨⟨Z515,Z3835,Z6967,Z515⟩,⟨(R u121 Z1279 121),(R Z4819 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5420,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u117 Z2844 117),Z6002,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z705,Z4096,(R Z7177 u13 13),Z705⟩,⟨(R Z1473 u13 13),Z4920,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R Z2290 u106 106),Z5535,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3041 121),(R Z6262 u13 13),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3458,Z6638,(R u4 (R u1 Z90 1) 4)⟩,⟨Z969,Z4550,(R Z7408 u111 111),Z969⟩,⟨(R u32 Z1623 32),Z5072,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u64 Z2470 64),(R Z5716 u106 106),(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨Z322,Z3683,Z6834,Z322⟩,⟨Z1129,(R Z4740 u78 78),(R Z7682 u111 111),Z1129⟩,⟨(R u117 Z1903 117),(R Z5219 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2728 53),(R Z5815 u124 124),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z546,Z3877,Z7012,Z546⟩,⟨(R u90 Z1336 90),(R Z4850 u78 78),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u57 Z2089 57),(R Z5454 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2922 57),Z6070,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z734,Z4182,(R Z7199 u111 111),Z734⟩,⟨(R u32 Z1504 32),Z4965,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2346,(R Z5556 u124 124),Z2346,Z2346⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6334,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3503,(R Z6732 u13 13),(R u68 Z163 68)⟩,⟨(R u68 Z1008 68),Z4592,Z7442,(R u68 Z1008 68)⟩,⟨Z1729,Z5113,Z1729,Z1729⟩,⟨Z2579,Z5742,Z2579,Z2579⟩⟩,⟨⟨(R u68 Z365 68),Z3733,Z6884,(R u68 Z365 68)⟩,⟨Z1167,(R (R Z4765 u78 78) u124 124),(R Z7751 u111 111),Z1167⟩,⟨(R Z1950 u40 40),(R Z5255 u124 124),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u117 Z2748 117),Z5841,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z586 68),(R Z3996 u78 78),(R Z7063 u13 13),(R u68 Z586 68)⟩,⟨Z1368,(R (R Z4873 u78 78) u124 124),Z1368,Z1368⟩,⟨Z2194,Z5479,Z2194,Z2194⟩,⟨(R u121 Z2940 121),Z6142,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z762,Z4334,(R Z7262 u111 111),Z762⟩,⟨(R u32 Z1556 32),Z4995,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2362,(R Z5578 u124 124),Z2362,Z2362⟩,⟨(R (R Z3258 u111 111) u128 128),Z6410,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3341,Z6498,(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R Z4412 u124 124),(R (R Z7304 u13 13) u111 111),(R u65 Z849 65)⟩,⟨Z1593,Z5024,Z1593,Z1593⟩,⟨Z2405,(R Z5671 u106 106),Z2405,Z2405⟩⟩,⟨⟨(R u65 Z218 65),Z3581,(R Z6768 u13 13),(R u65 Z218 65)⟩,⟨Z1076,(R Z4662 u124 124),Z7518,Z1076⟩,⟨Z1805,Z5163,Z1805,Z1805⟩,⟨Z2645,(R (R Z5771 u106 106) u124 124),Z2645,Z2645⟩⟩,⟨⟨Z436,Z3791,(R Z6924 u13 13),Z436⟩,⟨(R u120 Z1221 120),(R Z4805 u78 78),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2001 u40 40),(R Z5289 u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2806,Z5962,Z2806,Z2806⟩⟩,⟨⟨Z664,Z4068,Z7124,Z664⟩,⟨(R u32 Z1401 32),(R (R Z4902 u78 78) u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2245,Z5508,Z2245,Z2245⟩,⟨(R u57 Z3003 57),Z6226,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3413,Z6582,(R u65 Z33 65)⟩,⟨Z941,Z4512,(R Z7366 u13 13),Z941⟩,⟨(R u32 Z1611 32),Z5050,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2421,Z5697,Z2421,Z2421⟩⟩,⟨⟨Z281,Z3644,(R Z6790 u111 111),Z281⟩,⟨Z1116,(R Z4724 u124 124),Z7639,Z1116⟩,⟨(R u68 Z1853 68),(R Z5184 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2691 u56 56),Z5796,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z525,Z3841,Z6978,Z525⟩,⟨(R u90 Z1317 90),(R Z4824 u78 78),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u104 Z2065 104),Z5424,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u117 Z2848 117),(R Z6018 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z713,(R Z4110 u124 124),(R Z7181 u13 13),Z713⟩,⟨Z1479,Z4929,Z1479,Z1479⟩,⟨(R (R Z2294 u106 106) u124 124),Z5541,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u64 Z3069 64),(R (R Z6282 u13 13) u111 111),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3469,Z6674,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z978 4),(R Z4558 u106 106),Z7423,(R u4 Z978 4)⟩,⟨(R u32 Z1627 32),Z5096,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2493,Z5720,Z2493,Z2493⟩⟩,⟨⟨Z329,Z3710,Z6843,Z329⟩,⟨Z1146,(R (R Z4748 u78 78) u124 124),(R Z7702 u111 111),Z1146⟩,⟨(R u117 Z1911 117),Z5224,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2735 53),(R Z5820 u124 124),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3881,(R Z7037 u13 13),(R u4 Z555 4)⟩,⟨(R u90 Z1340 90),(R Z4858 u78 78),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u121 Z2125 121),(R Z5461 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2928 57),(R Z6090 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z742,Z4206,Z7234,Z742⟩,⟨(R u32 Z1514 32),Z4970,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2350,Z5561,Z2350,Z2350⟩,⟨Z3203,Z6350,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3530,Z6738,(R u68 Z167 68)⟩,⟨(R u68 Z1015 68),Z4598,Z7451,(R u68 Z1015 68)⟩,⟨Z1744,Z5131,Z1744,Z1744⟩,⟨Z2585,(R Z5751 u124 124),Z2585,Z2585⟩⟩,⟨⟨(R u68 Z372 68),Z3739,Z6889,(R u68 Z372 68)⟩,⟨Z1175,(R Z4770 u78 78),Z7771,Z1175⟩,⟨Z1957,Z5259,Z1957,Z1957⟩,⟨(R u53 Z2758 53),Z5846,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4013 u78 78),Z7070,(R u68 Z592 68)⟩,⟨Z1375,(R Z4877 u78 78),Z1375,Z1375⟩,⟨Z2210,(R Z5485 u124 124),Z2210,Z2210⟩,⟨(R u121 Z2944 121),(R Z6158 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u32 Z774 32),Z4362,(R Z7275 u111 111),(R u32 Z774 32)⟩,⟨(R u32 Z1560 32),(R Z5002 u106 106),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2366,(R Z5585 u124 124),Z2366,Z2366⟩,⟨(R Z3263 u111 111),Z6430,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3355,Z6514,(R u65 Z21 65)⟩,⟨Z877,Z4420,(R Z7333 u13 13),Z877⟩,⟨Z1597,Z5029,Z1597,Z1597⟩,⟨Z2409,(R Z5677 u124 124),Z2409,Z2409⟩⟩,⟨⟨Z242,Z3591,(R Z6772 u13 13),Z242⟩,⟨Z1093,Z4672,Z7574,Z1093⟩,⟨Z1815,Z5167,Z1815,Z1815⟩,⟨Z2649,(R Z5777 u106 106),Z2649,Z2649⟩⟩,⟨⟨Z462,Z3803,Z6935,Z462⟩,⟨(R u57 Z1248 57),(R (R Z4810 u78 78) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u104 Z2009 104),Z5296,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u53 Z2820 53),Z5974,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z668,Z4080,Z7135,Z668⟩,⟨(R u90 Z1423 90),Z4907,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2258,Z5524,Z2258,Z2258⟩,⟨(R u57 Z3013 57),(R Z6238 u13 13),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3424,(R Z6592 u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨Z952,Z4524,(R Z7379 u13 13),Z952⟩,⟨(R u64 (R u32 Z1615 32) 64),Z5058,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2455,(R Z5705 u124 124),Z2455,Z2455⟩⟩,⟨⟨Z301,Z3671,Z6818,Z301⟩,⟨Z1121,Z4730,Z7645,Z1121⟩,⟨(R u104 (R u68 Z1862 68) 104),(R Z5191 u124 124),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u120 Z2699 120),Z5802,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z532,Z3861,Z6987,Z532⟩,⟨(R u90 Z1326 90),(R Z4840 u78 78),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5443,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u120 (R u104 Z2901 104) 120),(R Z6038 u13 13),(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨Z723,Z4118,Z7190,Z723⟩,⟨Z1495,Z4952,Z1495,Z1495⟩,⟨(R Z2319 u13 13),(R Z5546 u106 106),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3076,Z6298,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3488,(R Z6690 u111 111),(R u4 Z153 4)⟩,⟨(R u4 Z986 4),(R Z4572 u106 106),Z7430,(R u4 Z986 4)⟩,⟨(R u65 Z1692 65),Z5104,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5725,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z334,Z3721,Z6851,Z334⟩,⟨Z1156,(R Z4753 u78 78),(R Z7724 u111 111),Z1156⟩,⟨Z1919,Z5228,Z1919,Z1919⟩,⟨(R u117 Z2739 117),(R Z5825 u124 124),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3885,(R Z7053 u13 13),(R u4 Z563 4)⟩,⟨Z1347,(R (R Z4862 u78 78) u106 106),Z1347,Z1347⟩,⟨Z2147,(R Z5465 u106 106),Z2147,Z2147⟩,⟨(R u121 Z2932 121),Z6110,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z752,Z4234,Z7241,Z752⟩,⟨(R u90 Z1531 90),Z4974,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2354,Z5567,Z2354,Z2354⟩,⟨(R Z3207 u128 128),Z6370,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3536,Z6746,(R u68 Z171 68)⟩,⟨(R u53 Z1032 53),(R Z4610 u124 124),Z7463,(R u53 Z1032 53)⟩,⟨(R Z1762 u106 106),Z5147,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2602,(R Z5756 u106 106),Z2602,Z2602⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3757,Z6902,(R u104 (R u68 Z379 68) 104)⟩,⟨Z1179,(R Z4775 u78 78),Z7787,Z1179⟩,⟨(R u104 Z1963 104),Z5267,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u53 Z2762 53),(R Z5854 u124 124),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z639,(R Z4028 u78 78),Z7074,Z639⟩,⟨Z1385,(R Z4882 u78 78),Z1385,Z1385⟩,⟨Z2223,(R Z5491 u124 124),Z2223,Z2223⟩,⟨(R u57 Z2948 57),Z6174,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z793,Z4376,(R Z7287 u111 111),Z793⟩,⟨Z1564,(R Z5009 u124 124),Z1564,Z1564⟩,⟨Z2377,Z5655,Z2377,Z2377⟩,⟨(R u64 Z3270 64),Z6450,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3375,Z6526,(R u65 Z25 65)⟩,⟨(R u90 Z899 90),Z4482,(R Z7343 u13 13),(R u90 Z899 90)⟩,⟨(R Z1601 u96 96),Z5035,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2413,Z5682,Z2413,Z2413⟩⟩,⟨⟨Z250,Z3596,(R Z6777 u13 13),Z250⟩,⟨Z1103,Z4688,Z7592,Z1103⟩,⟨(R u4 Z1822 4),Z5173,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2661,(R (R Z5786 u106 106) u124 124),Z2661,Z2661⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3809,Z6942,(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4815 u78 78),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2022,Z5305,Z2022,Z2022⟩,⟨(R u120 (R u117 Z2834 117) 120),Z5986,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z672,Z4088,Z7148,Z672⟩,⟨Z1469,Z4914,Z1469,Z1469⟩,⟨Z2268,Z5530,Z2268,Z2268⟩,⟨(R u121 Z3037 121),(R Z6254 u13 13),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3430,Z6614,(R u68 (R u65 Z63 65) 68)⟩,⟨Z964,(R Z4542 u124 124),(R (R Z7392 u13 13) u111 111),Z964⟩,⟨(R u64 (R u32 Z1619 32) 64),Z5066,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨Z2461,(R Z5709 u106 106),Z2461,Z2461⟩⟩,⟨⟨Z306,Z3677,Z6825,Z306⟩,⟨Z1125,(R Z4734 u78 78),Z7650,Z1125⟩,⟨(R u53 Z1874 53),(R Z5212 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2722 53),(R Z5808 u124 124),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z541,Z3873,(R Z6998 u111 111),Z541⟩,⟨(R u90 Z1330 90),(R (R Z4846 u78 78) u124 124),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5447,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u57 Z2917 57),Z6050,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z729 u13 13),Z4162,Z7194,(R Z729 u13 13)⟩,⟨Z1499,Z4959,Z1499,Z1499⟩,⟨Z2330,Z5551,Z2330,Z2330⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6314,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3495,Z6716,(R u4 Z158 4)⟩,⟨(R u68 Z999 68),(R Z4584 u106 106),Z7435,(R u68 Z999 68)⟩,⟨(R u65 Z1703 65),Z5108,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5735 u124 124),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z345 4),Z3727,Z6859,(R u4 Z345 4)⟩,⟨Z1161,(R Z4759 u78 78),Z7737,Z1161⟩,⟨(R Z1946 u40 40),Z5234,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u117 Z2743 117),(R Z5835 u124 124),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z3980 u78 78),(R Z7058 u13 13),(R u68 Z577 68)⟩,⟨Z1364,(R (R Z4867 u78 78) u106 106),Z1364,Z1364⟩,⟨Z2157,Z5473,Z2157,Z2157⟩,⟨(R u121 Z2936 121),Z6126,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z756 u111 111),Z4252,Z7250,(R Z756 u111 111)⟩,⟨(R (R Z1550 u78 78) u96 96),Z4991,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2358,Z5572,Z2358,Z2358⟩,⟨(R u64 Z3220 64),(R Z6390 u111 111),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3543,Z6753,(R u1 Z176 1)⟩,⟨(R u117 Z1058 117),Z4620,(R Z7480 u111 111),(R u117 Z1058 117)⟩,⟨Z1782,(R Z5151 u106 106),Z1782,Z1782⟩,⟨Z2610,(R Z5761 u106 106),Z2610,Z2610⟩⟩,⟨⟨(R u65 Z418 65),Z3776,Z6907,(R u65 Z418 65)⟩,⟨(R u32 Z1184 32),(R Z4779 u78 78),Z7799,(R u32 Z1184 32)⟩,⟨Z1968,(R (R Z5274 u106 106) u124 124),Z1968,Z1968⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z5861 u124 124),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z645,(R Z4044 u78 78),Z7080,Z645⟩,⟨Z1389,(R Z4887 u78 78),Z1389,Z1389⟩,⟨(R Z2237 u111 111),(R Z5496 u124 124),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z2954 57),Z6190,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z4386,(R Z7295 u13 13),(R (R Z808 u78 78) u96 96)⟩,⟨Z1568,(R Z5013 u106 106),Z1568,Z1568⟩,⟨(R (R Z2396 u78 78) u106 106),Z5662,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u64 (R u32 Z3277 32) 64),Z6462,(R u64 (R u32 Z3277 32) 64),(R u64 (R u32 Z3277 32) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3333,(R Z6482 u111 111),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),Z4401,(R Z7300 u13 13),(R u1 Z817 1)⟩,⟨Z1590,Z5021,Z1590,Z1590⟩,⟨Z2402,(R Z5667 u106 106),Z2402,Z2402⟩⟩,⟨⟨(R u65 Z212 65),Z3575,(R Z6764 u13 13),(R u65 Z212 65)⟩,⟨(R u117 Z1067 117),Z4644,Z7502,(R u117 Z1067 117)⟩,⟨Z1799,Z5159,Z1799,Z1799⟩,⟨Z2635,(R Z5767 u106 106),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z428 65),Z3786,Z6915,(R u65 Z428 65)⟩,⟨(R u120 Z1212 120),(R Z4802 u78 78),(R Z7843 u111 111),(R u120 Z1212 120)⟩,⟨Z1995,(R Z5282 u124 124),Z1995,Z1995⟩,⟨(R u117 Z2787 117),(R Z5872 u124 124),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z650 u78 78),Z4062,Z7114,(R Z650 u78 78)⟩,⟨Z1394,(R Z4896 u78 78),Z1394,Z1394⟩,⟨Z2242,Z5502,Z2242,Z2242⟩,⟨(R u57 Z3000 57),Z6214,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3386,Z6562,(R u65 Z30 65)⟩,⟨Z935,(R Z4504 u124 124),(R Z7358 u13 13),Z935⟩,⟨(R u32 Z1608 32),Z5045,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2418,(R Z5690 u124 124),Z2418,Z2418⟩⟩,⟨⟨Z277,Z3637,Z6784,Z277⟩,⟨Z1113,Z4706,Z7633,Z1113⟩,⟨(R u4 Z1838 4),(R Z5180 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2669,(R Z5793 u124 124),Z2669,Z2669⟩⟩,⟨⟨Z517,Z3837,(R Z6968 u111 111),Z517⟩,⟨(R u121 Z1280 121),(R Z4820 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u104 Z2061 104),(R Z5421 u106 106),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u117 Z2845 117),Z6009,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z710,Z4098,(R Z7178 u13 13),Z710⟩,⟨Z1475,Z4923,Z1475,Z1475⟩,⟨(R (R Z2291 u106 106) u124 124),Z5537,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R Z3050 u124 124),(R Z6266 u13 13),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3462,(R Z6642 u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨Z970,Z4552,Z7411,Z970⟩,⟨(R u64 (R u32 Z1624 32) 64),(R Z5092 u106 106),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u64 Z2473 64),Z5717,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨Z323,Z3684,Z6835,Z323⟩,⟨Z1134,(R (R Z4741 u78 78) u106 106),Z7692,Z1134⟩,⟨(R u117 Z1905 117),Z5220,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2729 53),Z5816,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3878,(R Z7028 u111 111),(R u4 Z548 4)⟩,⟨(R u90 Z1337 90),(R Z4851 u78 78),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u57 Z2095 57),Z5455,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2924 57),Z6074,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z736,Z4184,Z7200,Z736⟩,⟨Z1508,Z4967,Z1508,Z1508⟩,⟨(R Z2347 u111 111),Z5557,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3158,Z6336,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3505,Z6733,(R u68 Z164 68)⟩,⟨(R u68 Z1010 68),Z4593,Z7448,(R u68 Z1010 68)⟩,⟨Z1734,Z5114,Z1734,Z1734⟩,⟨Z2580,(R Z5744 u124 124),Z2580,Z2580⟩⟩,⟨⟨(R u68 Z366 68),Z3735,(R Z6885 u13 13),(R u68 Z366 68)⟩,⟨Z1169,(R Z4766 u78 78),Z7759,Z1169⟩,⟨(R u104 Z1951 104),Z5256,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u117 Z2750 117),Z5842,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4004 u78 78),(R Z7064 u13 13),(R u68 Z587 68)⟩,⟨Z1372,(R Z4874 u78 78),Z1372,Z1372⟩,⟨Z2196,Z5480,Z2196,Z2196⟩,⟨(R u121 Z2941 121),Z6150,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u32 Z766 32),Z4338,Z7267,(R u32 Z766 32)⟩,⟨(R u32 Z1557 32),(R Z4999 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2363,Z5579,Z2363,Z2363⟩,⟨(R Z3259 u128 128),Z6414,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3351,Z6502,(R u1 Z17 1)⟩,⟨(R u65 Z854 65),Z4414,(R Z7305 u13 13),(R u65 Z854 65)⟩,⟨Z1594,(R Z5026 u124 124),Z1594,Z1594⟩,⟨Z2406,Z5672,Z2406,Z2406⟩⟩,⟨⟨(R u65 Z219 65),Z3585,(R Z6769 u13 13),(R u65 Z219 65)⟩,⟨Z1077,(R Z4664 u124 124),Z7535,Z1077⟩,⟨Z1808,Z5164,Z1808,Z1808⟩,⟨Z2646,(R Z5772 u106 106),Z2646,Z2646⟩⟩,⟨⟨Z440,Z3792,(R Z6928 u13 13),Z440⟩,⟨(R u120 Z1224 120),(R Z4806 u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2003,Z5290,Z2003,Z2003⟩,⟨(R u53 Z2817 53),(R Z5966 u13 13),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z665,Z4074,Z7132,Z665⟩,⟨Z1403,(R Z4903 u78 78),Z1403,Z1403⟩,⟨Z2248,Z5521,Z2248,Z2248⟩,⟨(R u57 Z3010 57),(R Z6233 u13 13),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3417,Z6586,(R u65 Z34 65)⟩,⟨Z942,(R Z4514 u106 106),(R (R Z7367 u13 13) u111 111),Z942⟩,⟨(R u32 Z1612 32),(R Z5054 u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2423,(R Z5699 u124 124),Z2423,Z2423⟩⟩,⟨⟨Z289,Z3647,Z6791,Z289⟩,⟨Z1117,(R Z4726 u124 124),(R Z7640 u111 111),Z1117⟩,⟨(R u68 Z1854 68),Z5185,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2692 u56 56),(R Z5799 u124 124),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨Z526,Z3854,(R Z6979 u111 111),Z526⟩,⟨(R u90 Z1319 90),(R Z4825 u78 78),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u120 (R u104 Z2066 104) 120),(R Z5428 u124 124),(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z6022,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨Z714,(R Z4112 u124 124),(R Z7183 u13 13),Z714⟩,⟨Z1481,(R Z4934 u124 124),Z1481,Z1481⟩,⟨Z2295,(R Z5542 u106 106),Z2295,Z2295⟩,⟨(R u64 Z3070 64),(R (R Z6284 u13 13) u111 111),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3470,(R Z6677 u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z980 4),(R Z4562 u106 106),Z7424,(R u4 Z980 4)⟩,⟨Z1659,(R Z5099 u124 124),Z1659,Z1659⟩,⟨(R u104 Z2495 104),(R Z5722 u124 124),(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨Z330,Z3712,Z6844,Z330⟩,⟨Z1151,(R Z4749 u78 78),Z7713,Z1151⟩,⟨(R u117 Z1913 117),(R Z5225 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2736 53),Z5821,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3882,Z7038,(R u4 Z557 4)⟩,⟨Z1341,(R (R Z4859 u78 78) u106 106),Z1341,Z1341⟩,⟨(R u121 Z2126 121),Z5462,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2929 57),Z6094,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z743,(R Z4214 u106 106),(R Z7235 u111 111),Z743⟩,⟨(R u32 Z1515 32),Z4971,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2351,(R Z5563 u124 124),Z2351,Z2351⟩,⟨Z3204,Z6358,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3531,Z6739,(R u68 Z168 68)⟩,⟨(R u68 Z1016 68),Z4600,Z7456,(R u68 Z1016 68)⟩,⟨Z1750,(R Z5135 u124 124),Z1750,Z1750⟩,⟨Z2598,Z5752,Z2598,Z2598⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3741,Z6892,(R u104 (R u68 Z373 68) 104)⟩,⟨Z1176,(R Z4772 u78 78),Z7772,Z1176⟩,⟨Z1959,Z5260,Z1959,Z1959⟩,⟨(R u53 Z2759 53),(R Z5850 u124 124),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z595,(R Z4018 u78 78),Z7071,Z595⟩,⟨Z1376,(R Z4878 u78 78),Z1376,Z1376⟩,⟨Z2212,Z5486,Z2212,Z2212⟩,⟨(R u121 Z2945 121),Z6162,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u32 Z778 32),Z4364,Z7283,(R u32 Z778 32)⟩,⟨(R u32 Z1561 32),Z5003,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2367,Z5586,Z2367,Z2367⟩,⟨(R u64 Z3265 64),Z6434,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3357,Z6518,(R u65 Z22 65)⟩,⟨(R Z885 u26 26),Z4470,(R Z7335 u13 13),(R Z885 u26 26)⟩,⟨Z1598,Z5030,Z1598,Z1598⟩,⟨Z2410,Z5678,Z2410,Z2410⟩⟩,⟨⟨Z243,Z3593,(R Z6774 u13 13),Z243⟩,⟨Z1098,Z4674,Z7583,Z1098⟩,⟨Z1816,(R Z5169 u124 124),Z1816,Z1816⟩,⟨Z2658,(R Z5778 u106 106),Z2658,Z2658⟩⟩,⟨⟨(R Z464 u26 26),Z3805,Z6936,(R Z464 u26 26)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z4811 u78 78),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u104 Z2010 104),Z5297,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u53 Z2821 53),Z5978,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z669,(R Z4082 u106 106),Z7141,Z669⟩,⟨(R (R Z1445 u96 96) u124 124),Z4909,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2264,Z5525,Z2264,Z2264⟩,⟨(R u57 Z3014 57),(R Z6242 u13 13),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3425,Z6594,(R u4 (R u1 Z38 1) 4)⟩,⟨Z954,Z4526,(R (R Z7380 u13 13) u111 111),Z954⟩,⟨(R u64 (R u32 Z1616 32) 64),Z5059,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u64 Z2457 64),(R Z5706 u124 124),(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨Z302,Z3672,Z6819,Z302⟩,⟨Z1122,Z4731,Z7647,Z1122⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5192,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u120 Z2704 120),(R Z5804 u124 124),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z535,Z3862,Z6988,Z535⟩,⟨(R u90 Z1327 90),(R Z4841 u78 78),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u104 Z2071 104),(R Z5444 u106 106),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u120 (R u104 Z2904 104) 120),(R Z6040 u13 13),(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨Z724,Z4120,Z7191,Z724⟩,⟨Z1496,(R Z4956 u106 106),Z1496,Z1496⟩,⟨(R Z2320 u13 13),(R (R Z5548 u106 106) u124 124),(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6302,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3489,Z6694,(R u4 Z154 4)⟩,⟨(R u4 Z987 4),(R (R Z4578 u106 106) u124 124),(R Z7431 u111 111),(R u4 Z987 4)⟩,⟨(R u65 Z1694 65),(R Z5105 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5729 u124 124),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z335 4),Z3724,Z6852,(R u4 Z335 4)⟩,⟨Z1157,(R Z4754 u78 78),Z7725,Z1157⟩,⟨Z1924,Z5230,Z1924,Z1924⟩,⟨(R u117 Z2740 117),(R Z5829 u124 124),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3886,(R Z7055 u13 13),(R u4 Z564 4)⟩,⟨Z1349,(R (R Z4863 u78 78) u106 106),Z1349,Z1349⟩,⟨Z2149,(R Z5466 u106 106),Z2149,Z2149⟩,⟨(R u121 Z2933 121),Z6114,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z753 u111 111),(R Z4242 u124 124),Z7243,(R Z753 u111 111)⟩,⟨(R u90 Z1533 90),(R Z4976 u124 124),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2355,(R Z5569 u124 124),Z2355,Z2355⟩,⟨(R Z3208 u128 128),Z6374,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3538,(R Z6748 u13 13),(R u68 Z172 68)⟩,⟨(R u53 Z1038 53),(R Z4612 u124 124),Z7464,(R u53 Z1038 53)⟩,⟨(R Z1763 u106 106),(R Z5148 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2607,(R (R Z5758 u106 106) u124 124),Z2607,Z2607⟩⟩,⟨⟨Z387,Z3759,Z6904,Z387⟩,⟨Z1180,(R Z4776 u78 78),(R Z7788 u111 111),Z1180⟩,⟨(R u104 Z1964 104),(R Z5268 u106 106),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u53 Z2763 53),Z5855,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z640,(R Z4032 u78 78),Z7077,Z640⟩,⟨Z1386,(R Z4883 u78 78),Z1386,Z1386⟩,⟨Z2224,Z5492,Z2224,Z2224⟩,⟨(R u57 Z2949 57),Z6178,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4380,Z7288,(R (R Z805 u78 78) u96 96)⟩,⟨Z1565,Z5010,Z1565,Z1565⟩,⟨Z2382,Z5656,Z2382,Z2382⟩,⟨(R u64 (R u32 Z3271 32) 64),Z6454,(R u64 (R u32 Z3271 32) 64),(R u64 (R u32 Z3271 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3376,Z6534,(R u65 Z26 65)⟩,⟨(R u90 Z901 90),Z4486,(R Z7349 u13 13),(R u90 Z901 90)⟩,⟨(R Z1602 u96 96),(R Z5039 u124 124),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2414,(R Z5684 u124 124),Z2414,Z2414⟩⟩,⟨⟨Z257,Z3613,Z6779,Z257⟩,⟨Z1104,Z4690,Z7601,Z1104⟩,⟨(R u4 Z1827 4),(R Z5175 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2662,(R (R Z5787 u106 106) u124 124),Z2662,Z2662⟩⟩,⟨⟨Z493,Z3823,(R Z6943 u111 111),Z493⟩,⟨(R u121 Z1274 121),(R (R Z4816 u78 78) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2029 u111 111),(R Z5310 u124 124),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z5990,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R Z675 u13 13),Z4090,(R Z7167 u111 111),(R Z675 u13 13)⟩,⟨(R Z1470 u13 13),Z4915,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2273,Z5531,Z2273,Z2273⟩,⟨(R u121 Z3038 121),(R Z6256 u13 13),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3451,(R Z6618 u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨Z966,(R Z4544 u124 124),(R Z7393 u13 13),Z966⟩,⟨(R u32 Z1620 32),Z5067,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u64 Z2464 64),(R Z5710 u106 106),(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨Z309,Z3679,Z6829,Z309⟩,⟨Z1126,(R Z4736 u78 78),Z7655,Z1126⟩,⟨(R u53 Z1879 53),Z5213,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2723 53),Z5809,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z543,Z3874,Z7004,Z543⟩,⟨(R u90 Z1331 90),(R Z4847 u78 78),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u104 Z2078 104),(R Z5451 u124 124),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u57 Z2918 57),Z6054,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z731 u13 13),Z4164,Z7195,(R Z731 u13 13)⟩,⟨Z1500,Z4960,Z1500,Z1500⟩,⟨(R Z2342 u111 111),Z5552,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6318,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3498,Z6719,(R u68 Z160 68)⟩,⟨(R u68 Z1002 68),(R Z4586 u106 106),Z7439,(R u68 Z1002 68)⟩,⟨Z1706,Z5109,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5736,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z346 4),Z3729,Z6874,(R u4 Z346 4)⟩,⟨Z1163,(R Z4760 u78 78),(R Z7738 u111 111),Z1163⟩,⟨(R Z1947 u40 40),(R Z5248 u106 106),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u117 Z2744 117),(R Z5836 u124 124),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z3982 u78 78),(R Z7059 u13 13),(R u68 Z580 68)⟩,⟨Z1365,(R Z4868 u78 78),Z1365,Z1365⟩,⟨Z2159,Z5474,Z2159,Z2159⟩,⟨(R u121 Z2937 121),Z6130,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z757 u111 111),Z4314,Z7252,(R Z757 u111 111)⟩,⟨Z1553,(R Z4992 u106 106),Z1553,Z1553⟩,⟨Z2359,(R Z5574 u124 124),Z2359,Z2359⟩,⟨(R u64 Z3221 64),Z6394,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3545,Z6754,(R u65 Z202 65)⟩,⟨(R u117 Z1059 117),Z4622,(R Z7483 u111 111),(R u117 Z1059 117)⟩,⟨Z1787,(R (R Z5154 u106 106) u124 124),Z1787,Z1787⟩,⟨Z2611,(R Z5762 u106 106),Z2611,Z2611⟩⟩,⟨⟨(R u65 Z421 65),Z3778,Z6908,(R u65 Z421 65)⟩,⟨(R u32 Z1196 32),(R (R Z4781 u78 78) u124 124),Z7810,(R u32 Z1196 32)⟩,⟨Z1970,(R Z5275 u106 106),Z1970,Z1970⟩,⟨(R u120 (R u117 Z2783 117) 120),Z5862,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4046 u78 78),Z7095,(R Z646 u78 78)⟩,⟨Z1390,(R Z4888 u78 78),Z1390,Z1390⟩,⟨(R Z2238 u111 111),Z5497,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z2977 121),Z6194,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z809 u96 96),Z4390,(R Z7296 u13 13),(R Z809 u96 96)⟩,⟨Z1569,(R Z5014 u106 106),Z1569,Z1569⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z5663 u106 106),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u64 (R u32 Z3280 32) 64),Z6466,(R u64 (R u32 Z3280 32) 64),(R u64 (R u32 Z3280 32) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3337,Z6486,(R u1 Z13 1)⟩,⟨(R u65 Z840 65),Z4403,(R Z7302 u13 13),(R u65 Z840 65)⟩,⟨Z1591,Z5022,Z1591,Z1591⟩,⟨Z2403,(R (R Z5669 u106 106) u124 124),Z2403,Z2403⟩⟩,⟨⟨(R u65 Z213 65),Z3577,(R Z6766 u13 13),(R u65 Z213 65)⟩,⟨(R u117 Z1069 117),Z4646,Z7508,(R u117 Z1069 117)⟩,⟨Z1802,Z5160,Z1802,Z1802⟩,⟨Z2637,(R Z5768 u106 106),Z2637,Z2637⟩⟩,⟨⟨(R u65 Z430 65),Z3787,(R Z6917 u13 13),(R u65 Z430 65)⟩,⟨(R u120 Z1215 120),(R (R Z4803 u78 78) u106 106),(R Z7846 u111 111),(R u120 Z1215 120)⟩,⟨(R Z1998 u40 40),Z5283,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u117 Z2788 117),Z5954,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z651,Z4064,(R Z7115 u111 111),Z651⟩,⟨(R u32 Z1399 32),(R Z4897 u78 78),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2243,(R Z5506 u124 124),Z2243,Z2243⟩,⟨(R u57 Z3001 57),Z6218,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3388,Z6570,(R u65 Z31 65)⟩,⟨Z938,Z4508,(R (R Z7359 u13 13) u111 111),Z938⟩,⟨(R u32 Z1609 32),(R Z5048 u124 124),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2419,Z5691,Z2419,Z2419⟩⟩,⟨⟨(R Z279 u78 78),Z3641,Z6788,(R Z279 u78 78)⟩,⟨Z1114,Z4708,Z7634,Z1114⟩,⟨(R u68 Z1848 68),Z5181,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2680,Z5794,Z2680,Z2680⟩⟩,⟨⟨Z519,Z3839,Z6972,Z519⟩,⟨(R u90 Z1315 90),(R Z4821 u78 78),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5422,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u117 Z2846 117),Z6010,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z711,Z4102,(R Z7179 u13 13),Z711⟩,⟨Z1476,(R Z4927 u106 106),Z1476,Z1476⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5539 u124 124),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u64 Z3057 64),(R Z6278 u13 13),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3465,Z6646,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z973 4),(R Z4554 u106 106),Z7412,(R u4 Z973 4)⟩,⟨(R u64 (R u32 Z1625 32) 64),Z5094,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R Z2476 u40 40),Z5718,(R Z2476 u40 40),(R Z2476 u40 40)⟩⟩,⟨⟨Z327,Z3686,Z6837,Z327⟩,⟨Z1135,(R Z4742 u78 78),Z7700,Z1135⟩,⟨(R u117 Z1907 117),Z5221,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2731 53),Z5817,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3879,(R Z7031 u111 111),(R u4 Z551 4)⟩,⟨(R u90 Z1338 90),(R (R Z4856 u78 78) u124 124),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u121 Z2121 121),Z5456,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2926 57),Z6082,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z737,Z4186,Z7223,Z737⟩,⟨Z1509,Z4968,Z1509,Z1509⟩,⟨Z2348,Z5558,Z2348,Z2348⟩,⟨(R u64 Z3174 64),(R Z6338 u111 111),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3527,Z6736,(R u68 Z165 68)⟩,⟨(R u68 Z1012 68),Z4594,Z7449,(R u68 Z1012 68)⟩,⟨Z1736,(R Z5128 u106 106),Z1736,Z1736⟩,⟨Z2581,Z5745,Z2581,Z2581⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3737,Z6886,(R u104 (R u68 Z367 68) 104)⟩,⟨Z1172,(R Z4767 u78 78),(R Z7760 u111 111),Z1172⟩,⟨(R u104 Z1952 104),Z5257,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u117 Z2751 117),(R Z5844 u124 124),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4006 u78 78),(R (R Z7065 u13 13) u111 111),(R u68 Z589 68)⟩,⟨Z1373,(R Z4875 u78 78),Z1373,Z1373⟩,⟨Z2198,Z5481,Z2198,Z2198⟩,⟨(R u121 Z2942 121),Z6154,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u32 Z768 32),Z4346,Z7268,(R u32 Z768 32)⟩,⟨(R u32 Z1558 32),Z5000,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2364,Z5580,Z2364,Z2364⟩,⟨(R (R Z3260 u111 111) u128 128),Z6418,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3352,Z6506,(R u1 Z18 1)⟩,⟨Z859,Z4416,(R Z7316 u13 13),Z859⟩,⟨Z1595,Z5027,Z1595,Z1595⟩,⟨Z2407,Z5673,Z2407,Z2407⟩⟩,⟨⟨Z225,Z3586,(R Z6770 u13 13),Z225⟩,⟨Z1088,Z4668,(R Z7536 u111 111),Z1088⟩,⟨Z1813,Z5165,Z1813,Z1813⟩,⟨Z2647,(R Z5773 u106 106),Z2647,Z2647⟩⟩,⟨⟨Z453,Z3799,(R (R Z6929 u13 13) u111 111),Z453⟩,⟨(R Z1229 u96 96),(R Z4807 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u104 Z2004 104),Z5291,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u53 Z2818 53),Z5970,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z666,Z4076,Z7133,Z666⟩,⟨(R Z1418 u26 26),Z4904,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2254,(R Z5522 u106 106),Z2254,Z2254⟩,⟨(R u57 Z3011 57),(R Z6234 u13 13),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨Z35,Z3420,Z6588,Z35⟩,⟨Z948,Z4518,(R Z7372 u13 13),Z948⟩,⟨(R u64 (R u32 Z1613 32) 64),(R Z5055 u124 124),(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2426,Z5700,Z2426,Z2426⟩⟩,⟨⟨Z290,Z3649,Z6813,Z290⟩,⟨Z1119,(R Z4728 u124 124),Z7643,Z1119⟩,⟨(R u104 (R u68 Z1857 68) 104),Z5186,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u120 Z2693 120),Z5800,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z529,Z3858,Z6982,Z529⟩,⟨(R u90 Z1320 90),(R Z4838 u78 78),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u104 Z2067 104),Z5429,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z6030,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨Z715,Z4114,(R Z7184 u13 13),Z715⟩,⟨Z1484,Z4935,Z1484,Z1484⟩,⟨Z2316,(R Z5543 u106 106),Z2316,Z2316⟩,⟨(R u64 Z3071 64),(R Z6286 u13 13),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3471,(R Z6678 u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z982 4),(R Z4566 u106 106),Z7425,(R u4 Z982 4)⟩,⟨(R u1 Z1663 1),Z5100,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u104 Z2498 104),Z5723,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨Z332,Z3713,(R Z6845 u111 111),Z332⟩,⟨Z1153,(R Z4750 u78 78),(R Z7715 u111 111),Z1153⟩,⟨(R u117 Z1914 117),Z5226,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2737 117),Z5822,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3883,Z7048,(R u4 Z560 4)⟩,⟨Z1343,(R (R Z4860 u78 78) u106 106),Z1343,Z1343⟩,⟨(R u121 Z2128 121),Z5463,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2930 121),Z6102,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z745,Z4218,Z7238,Z745⟩,⟨(R u32 Z1516 32),Z4972,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2352,Z5564,Z2352,Z2352⟩,⟨(R Z3205 u128 128),Z6362,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3533,Z6744,(R u68 Z169 68)⟩,⟨Z1023,Z4602,Z7457,Z1023⟩,⟨(R Z1760 u106 106),Z5137,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2600,(R Z5753 u106 106),Z2600,Z2600⟩⟩,⟨⟨(R u68 Z377 68),Z3754,Z6897,(R u68 Z377 68)⟩,⟨Z1177,(R Z4773 u78 78),(R Z7773 u111 111),Z1177⟩,⟨(R u104 Z1961 104),(R Z5265 u124 124),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u53 Z2760 53),(R Z5851 u124 124),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z637,(R Z4020 u78 78),Z7072,Z637⟩,⟨Z1379,(R (R Z4880 u78 78) u124 124),Z1379,Z1379⟩,⟨Z2215,Z5487,Z2215,Z2215⟩,⟨Z2946,(R Z6170 u13 13),Z2946,Z2946⟩⟩,⟨⟨Z780,Z4366,(R Z7284 u111 111),Z780⟩,⟨(R u32 Z1562 32),Z5004,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2368,(R Z5653 u106 106),Z2368,Z2368⟩,⟨(R u64 Z3267 64),(R Z6438 u111 111),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3359,(R Z6521 u111 111),(R u65 Z23 65)⟩,⟨(R Z888 u26 26),Z4478,(R Z7339 u13 13),(R Z888 u26 26)⟩,⟨Z1599,(R Z5033 u124 124),Z1599,Z1599⟩,⟨Z2411,Z5679,Z2411,Z2411⟩⟩,⟨⟨Z248,Z3594,(R Z6775 u13 13),Z248⟩,⟨Z1100,Z4676,Z7584,Z1100⟩,⟨Z1817,Z5171,Z1817,Z1817⟩,⟨Z2659,(R Z5781 u106 106),Z2659,Z2659⟩⟩,⟨⟨(R Z466 u26 26),Z3806,Z6937,(R Z466 u26 26)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z4812 u78 78),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u104 Z2013 104),Z5301,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u53 Z2822 53),Z5982,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z670,(R Z4084 u106 106),(R Z7142 u111 111),Z670⟩,⟨Z1447,(R Z4911 u106 106),Z1447,Z1447⟩,⟨Z2266,Z5527,Z2266,Z2266⟩,⟨(R u57 Z3015 57),(R Z6246 u13 13),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3427,Z6602,(R u4 (R u1 Z39 1) 4)⟩,⟨Z958,Z4530,(R Z7388 u13 13),Z958⟩,⟨(R u32 Z1617 32),Z5064,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2458,Z5707,Z2458,Z2458⟩⟩,⟨⟨Z303,Z3674,Z6820,Z303⟩,⟨Z1123,Z4732,Z7648,Z1123⟩,⟨(R u68 Z1864 68),Z5208,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 Z2705 120),Z5805,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z538,Z3866,(R Z6989 u111 111),Z538⟩,⟨(R u90 Z1328 90),(R Z4842 u78 78),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5445,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R (R u120 Z2907 120) u128 128),Z6042,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨Z725,Z4136,Z7192,Z725⟩,⟨Z1497,Z4957,Z1497,Z1497⟩,⟨(R Z2321 u13 13),(R Z5549 u106 106),(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6306,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3491,(R Z6702 u111 111),(R u4 Z155 4)⟩,⟨(R u4 Z989 4),(R (R Z4580 u106 106) u124 124),Z7432,(R u4 Z989 4)⟩,⟨(R u65 Z1698 65),Z5106,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5730,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z339 4),Z3725,(R Z6853 u111 111),(R u4 Z339 4)⟩,⟨Z1158,(R Z4757 u78 78),(R Z7727 u111 111),Z1158⟩,⟨Z1942,(R Z5232 u124 124),Z1942,Z1942⟩,⟨(R u117 Z2741 117),Z5830,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3951,(R Z7056 u13 13),(R u4 Z566 4)⟩,⟨Z1358,(R (R (R Z4865 u78 78) u106 106) u124 124),Z1358,Z1358⟩,⟨Z2151,(R Z5471 u106 106),Z2151,Z2151⟩,⟨(R u121 Z2934 121),Z6118,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z754 u111 111),Z4248,Z7244,(R Z754 u111 111)⟩,⟨Z1535,Z4977,Z1535,Z1535⟩,⟨Z2356,Z5570,Z2356,Z2356⟩,⟨Z3209,Z6382,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3539,Z6749,(R u68 Z173 68)⟩,⟨(R u117 Z1053 117),Z4616,(R Z7471 u111 111),(R u117 Z1053 117)⟩,⟨(R Z1764 u106 106),(R Z5149 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2608,(R Z5759 u106 106),Z2608,Z2608⟩⟩,⟨⟨(R u1 Z389 1),Z3763,Z6905,(R u1 Z389 1)⟩,⟨Z1181,(R Z4777 u78 78),(R Z7791 u111 111),Z1181⟩,⟨(R u104 Z1965 104),(R Z5269 u106 106),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z5856,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z641,(R (R Z4038 u78 78) u124 124),Z7078,Z641⟩,⟨Z1387,(R Z4884 u78 78),Z1387,Z1387⟩,⟨Z2225,Z5493,Z2225,Z2225⟩,⟨(R u57 Z2951 57),Z6182,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z806 u78 78),(R Z4382 u106 106),(R Z7290 u111 111),(R Z806 u78 78)⟩,⟨Z1566,Z5011,Z1566,Z1566⟩,⟨Z2388,(R Z5660 u124 124),Z2388,Z2388⟩,⟨(R u64 (R u32 Z3274 32) 64),Z6456,(R u64 (R u32 Z3274 32) 64),(R u64 (R u32 Z3274 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3382,Z6538,(R u65 Z27 65)⟩,⟨(R u90 Z908 90),Z4490,(R (R Z7350 u13 13) u111 111),(R u90 Z908 90)⟩,⟨(R Z1603 u96 96),Z5040,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2415,Z5685,Z2415,Z2415⟩⟩,⟨⟨Z270,Z3619,Z6781,Z270⟩,⟨Z1107,Z4691,(R Z7602 u111 111),Z1107⟩,⟨(R u4 Z1828 4),Z5176,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2665,(R Z5788 u106 106),Z2665,Z2665⟩⟩,⟨⟨Z512,Z3830,Z6944,Z512⟩,⟨(R u121 Z1276 121),(R Z4817 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u104 Z2057 104),(R Z5311 u124 124),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z5994,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R Z676 u13 13),Z4092,(R Z7173 u13 13),(R Z676 u13 13)⟩,⟨(R Z1471 u13 13),(R Z4918 u124 124),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2275,(R Z5532 u106 106),Z2275,Z2275⟩,⟨(R u121 Z3039 121),(R Z6258 u13 13),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3455,Z6622,(R u68 (R u65 Z65 65) 68)⟩,⟨Z967,Z4546,Z7398,Z967⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z5070 u124 124),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u64 Z2466 64),(R (R Z5714 u106 106) u124 124),(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨Z310,Z3680,Z6830,Z310⟩,⟨Z1127,(R Z4737 u78 78),Z7656,Z1127⟩,⟨(R u53 Z1885 53),Z5214,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2724 53),Z5810,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z544,Z3875,Z7005,Z544⟩,⟨(R u90 Z1332 90),(R Z4848 u78 78),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2083,Z5452,Z2083,Z2083⟩,⟨(R u57 Z2920 57),Z6058,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z732,Z4166,Z7197,Z732⟩,⟨(R u32 Z1502 32),(R Z4963 u124 124),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2344 u111 111),Z5553,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6322,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3500,Z6726,(R u68 Z161 68)⟩,⟨(R u68 Z1004 68),(R Z4588 u106 106),Z7440,(R u68 Z1004 68)⟩,⟨Z1712,Z5110,Z1712,Z1712⟩,⟨Z2560,Z5737,Z2560,Z2560⟩⟩,⟨⟨(R u4 Z351 4),Z3730,Z6876,(R u4 Z351 4)⟩,⟨Z1165,(R Z4761 u78 78),Z7744,Z1165⟩,⟨(R Z1948 u40 40),Z5249,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u117 Z2745 117),Z5837,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z3984 u78 78),(R Z7060 u13 13),(R u68 Z581 68)⟩,⟨Z1366,(R Z4869 u78 78),Z1366,Z1366⟩,⟨Z2161,Z5476,Z2161,Z2161⟩,⟨(R u121 Z2938 121),Z6134,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z758,Z4322,(R Z7254 u111 111),Z758⟩,⟨(R u32 Z1554 32),Z4993,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2360,Z5575,Z2360,Z2360⟩,⟨Z3237,Z6402,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3547,Z6759,(R u65 Z206 65)⟩,⟨(R u117 Z1062 117),Z4624,(R Z7486 u111 111),(R u117 Z1062 117)⟩,⟨Z1788,(R Z5156 u106 106),Z1788,Z1788⟩,⟨Z2613,(R Z5763 u106 106),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z422 65),Z3780,Z6912,(R u65 Z422 65)⟩,⟨(R Z1205 u56 56),(R Z4782 u78 78),(R Z7812 u111 111),(R Z1205 u56 56)⟩,⟨Z1975,(R Z5276 u106 106),Z1975,Z1975⟩,⟨(R u117 Z2784 117),(R Z5866 u124 124),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4048 u78 78),Z7098,(R Z647 u78 78)⟩,⟨Z1391,(R Z4892 u78 78),Z1391,Z1391⟩,⟨Z2239,Z5498,Z2239,Z2239⟩,⟨(R u121 (R u90 Z2979 90) 121),Z6198,(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4392,(R Z7297 u13 13),(R (R Z810 u78 78) u96 96)⟩,⟨Z1570,(R (R Z5018 u106 106) u124 124),Z1570,Z1570⟩,⟨(R Z2398 u78 78),(R Z5664 u106 106),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u64 (R u32 Z3283 32) 64),Z6474,(R u64 (R u32 Z3283 32) 64),(R u64 (R u32 Z3283 32) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3339,Z6494,(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R Z4410 u124 124),(R Z7303 u13 13),(R u65 Z843 65)⟩,⟨Z1592,Z5023,Z1592,Z1592⟩,⟨Z2404,(R Z5670 u106 106),Z2404,Z2404⟩⟩,⟨⟨(R u65 Z214 65),Z3579,(R Z6767 u13 13),(R u65 Z214 65)⟩,⟨Z1070,Z4648,Z7517,Z1070⟩,⟨Z1803,(R Z5162 u124 124),Z1803,Z1803⟩,⟨Z2639,(R Z5769 u106 106),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z431 65),Z3789,(R Z6923 u13 13),(R u65 Z431 65)⟩,⟨(R u120 Z1218 120),(R Z4804 u78 78),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2000 u40 40),Z5287,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u117 Z2789 117),Z5958,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z663,Z4066,Z7123,Z663⟩,⟨(R u32 Z1400 32),(R (R Z4901 u78 78) u124 124),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2244,(R Z5507 u124 124),Z2244,Z2244⟩,⟨(R u57 Z3002 57),(R Z6222 u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3412,Z6574,(R u65 Z32 65)⟩,⟨Z940,Z4510,(R Z7362 u13 13),Z940⟩,⟨(R u64 (R u32 Z1610 32) 64),Z5049,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨Z2420,Z5692,Z2420,Z2420⟩⟩,⟨⟨(R Z280 u78 78),Z3642,Z6789,(R Z280 u78 78)⟩,⟨Z1115,(R Z4722 u124 124),Z7638,Z1115⟩,⟨(R u104 (R u68 Z1851 68) 104),Z5182,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨Z2681,Z5795,Z2681,Z2681⟩⟩,⟨⟨Z523,Z3840,Z6977,Z523⟩,⟨(R u90 Z1316 90),(R (R Z4823 u78 78) u124 124),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5423,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u117 Z2847 117),Z6014,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z712,Z4104,(R Z7180 u13 13),Z712⟩,⟨Z1478,Z4928,Z1478,Z1478⟩,⟨(R Z2293 u124 124),Z5540,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u64 Z3058 64),(R Z6280 u13 13),(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3467,Z6673,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z976 4),(R Z4556 u106 106),Z7418,(R u4 Z976 4)⟩,⟨(R u64 (R u32 Z1626 32) 64),Z5095,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u104 Z2491 104),Z5719,(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨Z328,Z3707,Z6841,Z328⟩,⟨Z1137,(R Z4743 u78 78),Z7701,Z1137⟩,⟨(R u117 Z1909 117),Z5223,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2732 53),Z5818,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3880,(R Z7034 u111 111),(R u4 Z554 4)⟩,⟨(R u90 Z1339 90),(R Z4857 u78 78),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u121 Z2123 121),Z5457,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2927 57),Z6086,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z739,Z4188,Z7228,Z739⟩,⟨Z1510,(R Z4969 u106 106),Z1510,Z1510⟩,⟨Z2349,Z5559,Z2349,Z2349⟩,⟨Z3183,Z6342,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3528,Z6737,(R u68 Z166 68)⟩,⟨(R u68 Z1013 68),Z4596,(R Z7450 u111 111),(R u68 Z1013 68)⟩,⟨Z1738,Z5129,Z1738,Z1738⟩,⟨Z2582,(R Z5750 u124 124),Z2582,Z2582⟩⟩,⟨⟨(R u68 Z371 68),Z3738,Z6888,(R u68 Z371 68)⟩,⟨Z1174,(R Z4769 u78 78),Z7769,Z1174⟩,⟨(R u104 Z1954 104),(R Z5258 u106 106),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u117 Z2752 117),Z5845,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4012 u78 78) u106 106),(R Z7066 u13 13),(R u68 Z590 68)⟩,⟨Z1374,(R Z4876 u78 78),Z1374,Z1374⟩,⟨Z2207,Z5483,Z2207,Z2207⟩,⟨(R u121 Z2943 121),Z6156,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u32 Z772 32),(R Z4358 u124 124),Z7274,(R u32 Z772 32)⟩,⟨(R u32 Z1559 32),Z5001,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2365,(R Z5584 u124 124),Z2365,Z2365⟩,⟨(R (R Z3261 u111 111) u128 128),Z6422,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3353,Z6513,(R u65 Z20 65)⟩,⟨Z864,Z4418,(R Z7328 u13 13),Z864⟩,⟨Z1596,Z5028,Z1596,Z1596⟩,⟨Z2408,Z5675,Z2408,Z2408⟩⟩,⟨⟨Z228,Z3589,(R Z6771 u13 13),Z228⟩,⟨Z1090,Z4670,Z7568,Z1090⟩,⟨Z1814,Z5166,Z1814,Z1814⟩,⟨Z2648,(R (R Z5776 u106 106) u124 124),Z2648,Z2648⟩⟩,⟨⟨(R Z461 u26 26),Z3801,Z6934,(R Z461 u26 26)⟩,⟨Z1235,(R Z4808 u78 78),Z1235,Z1235⟩,⟨(R u104 Z2007 104),(R Z5295 u124 124),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u53 Z2819 53),Z5971,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z667,Z4078,(R Z7134 u111 111),Z667⟩,⟨(R u90 Z1422 90),Z4906,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2256,Z5523,Z2256,Z2256⟩,⟨(R u57 Z3012 57),(R Z6236 u13 13),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3422,(R Z6590 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨Z950,Z4522,(R Z7373 u13 13),Z950⟩,⟨(R u32 Z1614 32),Z5056,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2454,Z5701,Z2454,Z2454⟩⟩,⟨⟨Z291,Z3651,Z6814,Z291⟩,⟨Z1120,Z4729,Z7644,Z1120⟩,⟨(R u68 Z1860 68),(R Z5190 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 Z2698 120),Z5801,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z531,Z3860,Z6983,Z531⟩,⟨(R u90 Z1325 90),(R (R Z4839 u78 78) u106 106),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5430,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z6034,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨Z722,Z4116,(R (R Z7185 u13 13) u111 111),Z722⟩,⟨Z1487,Z4936,Z1487,Z1487⟩,⟨(R Z2318 u13 13),(R Z5544 u106 106),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3072,Z6294,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3472,Z6682,(R u4 Z152 4)⟩,⟨(R u4 Z984 4),(R Z4568 u106 106),Z7429,(R u4 Z984 4)⟩,⟨(R u65 Z1689 65),Z5101,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2503 u111 111) u128 128),Z5724,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨Z333,Z3719,Z6846,Z333⟩,⟨Z1155,(R Z4751 u78 78),Z7723,Z1155⟩,⟨(R u117 Z1917 117),Z5227,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2738 117),Z5823,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3884,Z7049,(R u4 Z561 4)⟩,⟨Z1346,(R (R Z4861 u78 78) u106 106),Z1346,Z1346⟩,⟨(R Z2131 u106 106),(R Z5464 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2931 121),(R Z6106 u13 13),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z748,Z4222,Z7239,Z748⟩,⟨Z1520,Z4973,Z1520,Z1520⟩,⟨Z2353,Z5565,Z2353,Z2353⟩,⟨(R Z3206 u128 128),Z6366,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3534,(R Z6745 u111 111),(R u68 Z170 68)⟩,⟨(R u53 Z1027 53),Z4604,(R Z7458 u111 111),(R u53 Z1027 53)⟩,⟨Z1761,Z5142,Z1761,Z1761⟩,⟨Z2601,(R Z5754 u106 106),Z2601,Z2601⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3756,(R Z6901 u13 13),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1178,(R (R Z4774 u78 78) u106 106),(R Z7779 u111 111),Z1178⟩,⟨(R u104 Z1962 104),Z5266,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u53 Z2761 53),Z5852,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z638,(R Z4026 u78 78),Z7073,Z638⟩,⟨Z1384,(R Z4881 u78 78),Z1384,Z1384⟩,⟨Z2219,Z5488,Z2219,Z2219⟩,⟨(R u57 Z2947 57),(R Z6172 u13 13),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z791,Z4368,Z7285,Z791⟩,⟨(R u32 Z1563 32),Z5005,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2376,Z5654,Z2376,Z2376⟩,⟨(R u64 (R u32 Z3268 32) 64),Z6442,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3373,(R Z6522 u111 111),(R u65 Z24 65)⟩,⟨(R u90 Z895 90),Z4480,(R (R Z7340 u13 13) u111 111),(R u90 Z895 90)⟩,⟨(R Z1600 u96 96),Z5034,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2412,Z5680,Z2412,Z2412⟩⟩,⟨⟨Z249,Z3595,(R (R Z6776 u13 13) u111 111),Z249⟩,⟨Z1101,(R Z4682 u124 124),Z7590,Z1101⟩,⟨Z1818,Z5172,Z1818,Z1818⟩,⟨Z2660,(R Z5782 u106 106),Z2660,Z2660⟩⟩,⟨⟨(R u90 Z469 90),Z3808,Z6941,(R u90 Z469 90)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4814 u78 78),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2016,(R Z5304 u124 124),Z2016,Z2016⟩,⟨(R u120 (R u117 Z2833 117) 120),Z5985,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z671,Z4086,Z7147,Z671⟩,⟨Z1458,Z4913,Z1458,Z1458⟩,⟨Z2267,(R Z5529 u124 124),Z2267,Z2267⟩,⟨(R u121 Z3036 121),(R Z6250 u13 13),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3428,Z6610,(R u68 (R u65 Z62 65) 68)⟩,⟨Z961,Z4534,(R (R Z7389 u13 13) u111 111),Z961⟩,⟨(R u32 Z1618 32),Z5065,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u64 Z2460 64),(R Z5708 u106 106),(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨Z304,Z3675,Z6824,Z304⟩,⟨Z1124,(R Z4733 u78 78),(R Z7649 u111 111),Z1124⟩,⟨Z1871,Z5211,Z1871,Z1871⟩,⟨(R Z2716 u124 124),Z5806,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z540,Z3868,Z6996,Z540⟩,⟨(R u90 Z1329 90),(R Z4844 u78 78),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5446,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u57 Z2916 57),Z6046,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z728 u13 13),Z4154,Z7193,(R Z728 u13 13)⟩,⟨Z1498,Z4958,Z1498,Z1498⟩,⟨Z2328,(R Z5550 u106 106),Z2328,Z2328⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6310,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3493,Z6713,(R u4 Z157 4)⟩,⟨(R u4 Z990 4),(R Z4582 u106 106),Z7434,(R u4 Z990 4)⟩,⟨(R u65 Z1700 65),Z5107,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5731,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z340 4),Z3726,Z6856,(R u4 Z340 4)⟩,⟨Z1160,(R (R Z4758 u78 78) u106 106),(R Z7730 u111 111),Z1160⟩,⟨(R Z1945 u40 40),Z5233,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u117 Z2742 117),Z5831,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z3976 u78 78),(R Z7057 u13 13),(R u68 Z574 68)⟩,⟨Z1363,(R (R Z4866 u78 78) u106 106),Z1363,Z1363⟩,⟨Z2154,(R Z5472 u106 106),Z2154,Z2154⟩,⟨(R u121 Z2935 121),Z6122,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z755 u111 111),Z4250,(R Z7245 u111 111),(R Z755 u111 111)⟩,⟨(R u90 Z1544 90),Z4978,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2357,Z5571,Z2357,Z2357⟩,⟨Z3211,Z6386,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3540,Z6752,(R u68 Z174 68)⟩,⟨(R u117 Z1056 117),Z4618,Z7479,(R u117 Z1056 117)⟩,⟨Z1765,(R Z5150 u106 106),Z1765,Z1765⟩,⟨Z2609,(R Z5760 u106 106),Z2609,Z2609⟩⟩,⟨⟨(R u65 Z415 65),Z3775,Z6906,(R u65 Z415 65)⟩,⟨Z1182,(R Z4778 u78 78),(R Z7794 u111 111),Z1182⟩,⟨(R u104 Z1966 104),(R Z5270 u106 106),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z5860 u124 124),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z644,(R (R Z4040 u78 78) u124 124),(R Z7079 u111 111),Z644⟩,⟨Z1388,(R (R Z4886 u78 78) u124 124),Z1388,Z1388⟩,⟨(R Z2236 u111 111),Z5494,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z2952 57),Z6186,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z4384 u106 106),(R Z7294 u13 13),(R (R Z807 u78 78) u96 96)⟩,⟨Z1567,(R Z5012 u106 106),Z1567,Z1567⟩,⟨(R Z2395 u106 106),Z5661,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u64 Z3276 64),Z6458,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3384,Z6549,(R u65 Z28 65)⟩,⟨Z913,Z4496,(R Z7353 u13 13),Z913⟩,⟨(R Z1604 u96 96),Z5041,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2416,Z5686,Z2416,Z2416⟩⟩,⟨⟨(R Z275 u78 78),Z3620,Z6782,(R Z275 u78 78)⟩,⟨Z1108,Z4692,(R Z7615 u111 111),Z1108⟩,⟨(R u4 Z1833 4),Z5177,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2666,Z5789,Z2666,Z2666⟩⟩,⟨⟨Z514,Z3833,Z6955,Z514⟩,⟨(R u121 Z1277 121),(R Z4818 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u104 Z2058 104),Z5312,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u117 Z2843 117),Z5998,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z677 u13 13),Z4094,(R Z7176 u13 13),(R Z677 u13 13)⟩,⟨(R Z1472 u13 13),Z4919,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R (R Z2289 u106 106) u124 124),Z5534,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u121 Z3040 121),(R Z6260 u13 13),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3456,Z6634,(R u4 (R u1 Z89 1) 4)⟩,⟨Z968,Z4548,Z7399,Z968⟩,⟨(R u64 (R u32 Z1622 32) 64),Z5071,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨Z2467,(R Z5715 u106 106),Z2467,Z2467⟩⟩,⟨⟨Z321,Z3682,Z6831,Z321⟩,⟨Z1128,(R Z4739 u78 78),(R Z7657 u111 111),Z1128⟩,⟨(R u117 Z1900 117),Z5215,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2725 53),(R Z5814 u124 124),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z545,Z3876,(R Z7006 u111 111),Z545⟩,⟨(R u90 Z1335 90),(R (R Z4849 u78 78) u106 106),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u57 Z2086 57),Z5453,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2921 57),Z6066,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z733,(R Z4178 u124 124),Z7198,Z733⟩,⟨(R u32 Z1503 32),Z4964,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2345 u111 111),Z5554,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6330,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3501,Z6727,(R u68 Z162 68)⟩,⟨(R u68 Z1006 68),Z4590,(R Z7441 u111 111),(R u68 Z1006 68)⟩,⟨Z1723,(R Z5112 u124 124),Z1723,Z1723⟩,⟨Z2576,Z5738,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z361 68),Z3732,(R Z6878 u111 111),(R u68 Z361 68)⟩,⟨Z1166,(R Z4763 u78 78),Z7749,Z1166⟩,⟨Z1949,Z5250,Z1949,Z1949⟩,⟨(R u117 Z2747 117),(R Z5840 u124 124),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z583 68),(R Z3992 u78 78),(R Z7061 u13 13),(R u68 Z583 68)⟩,⟨Z1367,(R Z4871 u78 78),Z1367,Z1367⟩,⟨Z2189,(R Z5478 u124 124),Z2189,Z2189⟩,⟨(R u121 Z2939 121),Z6138,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u32 Z761 32),(R Z4330 u106 106),Z7261,(R u32 Z761 32)⟩,⟨(R u32 Z1555 32),Z4994,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2361,Z5576,Z2361,Z2361⟩,⟨Z3255,Z6406,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3550,Z6760,(R u65 Z207 65)⟩,⟨(R u117 Z1064 117),Z4626,Z7497,(R u117 Z1064 117)⟩,⟨Z1789,Z5157,Z1789,Z1789⟩,⟨Z2623,(R (R Z5765 u106 106) u124 124),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z424 65),Z3782,Z6913,(R u65 Z424 65)⟩,⟨Z1209,(R Z4783 u78 78),Z7823,Z1209⟩,⟨Z1977,Z5277,Z1977,Z1977⟩,⟨(R u117 Z2785 117),(R Z5867 u124 124),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z648 u78 78),Z4052,Z7108,(R Z648 u78 78)⟩,⟨Z1392,(R Z4893 u78 78),Z1392,Z1392⟩,⟨(R Z2240 u111 111),(R Z5500 u124 124),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 (R u90 Z2981 90) 121),Z6202,(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨Z811,Z4396,(R Z7298 u13 13),Z811⟩,⟨Z1572,(R Z5019 u106 106),Z1572,Z1572⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z5665 u106 106),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3325,Z6478,Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35986 ok35986)
