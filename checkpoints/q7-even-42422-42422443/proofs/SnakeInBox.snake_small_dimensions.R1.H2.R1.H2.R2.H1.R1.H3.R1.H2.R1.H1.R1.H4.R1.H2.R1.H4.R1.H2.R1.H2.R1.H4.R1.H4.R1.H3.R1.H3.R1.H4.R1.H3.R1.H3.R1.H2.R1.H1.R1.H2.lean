import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s16884 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1080962874132037678) (lf 155655) (lf 155655)) (node (lf 103915728511117) (lf 7674728317161321299980) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311307530389) (lf 101162049830968) (lf 119311307530389) (lf 119311307530389)) (lf 3326229)) (node (node (lf 13624254603) (lf 981883682867068980) (lf 13624254603) (lf 13624254603)) (node (lf 105015642841239) (lf 8191246159524894654478) (lf 105015642841239) (lf 105015642841239)) (lf 17114587355) (lf 3408215)) (node (node (lf 963853893275631750) (lf 1080966173204283450) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 140200551866551) (lf 7010555464011580047382) (lf 140200551866551) (lf 140200551866551)) (lf 1958059) (lf 94566926450732)) (node (node (lf 10551960982613844475918) (lf 1144039658134372452) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 14564270277) (lf 8191210140623480274976) (lf 14564270277) (lf 14564270277)) (lf 7852433461) (lf 131950456012912))) (node (node (node (lf 7158066364012550996100) (lf 1144026463994478638) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 132503030833297) (lf 6493929531958414721038) (lf 132503030833297) (lf 132503030833297)) (lf 103367511432038939215151126) (lf 3375405)) (node (node (lf 1187857) (lf 9371864823832450269238) (lf 1187857) (lf 1187857)) (node (lf 833265998702641304) (lf 8191075026037589147668) (lf 833265998702641304) (lf 833265998702641304)) (lf 811043) (lf 3318163)) (node (node (lf 10805780631) (lf 8855401037858544992332) (lf 10805780631) (lf 10805780631)) (node (lf 3825606689) (lf 8191210135125922136086) (lf 3825606689) (lf 3825606689)) (lf 1957999) (lf 954862086109429812)) (node (node (lf 99517413499043) (lf 101161714286648) (lf 99517413499043) (lf 99517413499043)) (node (lf 51132458639373) (lf 792723701350400036) (lf 51132458639373) (lf 51132458639373)) (lf 16577781975) (lf 810742498980167724))) (node (node (node (lf 1630343) (lf 7822239241346715402292) (lf 1630343) (lf 1630343)) (node (lf 12550824083) (lf 7969687072256372719630) (lf 12550824083) (lf 12550824083)) (lf 12691900403601361141784) (lf 3522871)) (node (node (lf 11879456909) (lf 8486421110491804434490) (lf 11879456909) (lf 11879456909)) (node (lf 855787295844155546) (lf 7674728321559367811092) (lf 855787295844155546) (lf 855787295844155546)) (lf 108203214782563847118798886) (lf 3342697)) (node (node (lf 10805797013) (lf 117655797940302) (lf 10805797013) (lf 10805797013)) (node (lf 97926090784102505085681668) (lf 8191075029336124031002) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7584161841) (lf 963872583899070522)) (node (node (lf 1384489) (lf 5903624713299868942348) (lf 1384489) (lf 1384489)) (node (lf 1712209) (lf 7674701309857208188966) (lf 1712209) (lf 1712209)) (lf 16376496316) (lf 918828890037256236))) (node (node (node (lf 1384581) (lf 981883680853704756) (lf 1384581) (lf 1384581)) (node (lf 34638441930791) (lf 7305658328797149446158) (lf 34638441930791) (lf 34638441930791)) (lf 120410617757850) (lf 3211591)) (node (node (lf 14161207443) (lf 8412679170193105797178) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 7231844335302459260950) (lf 1564735) (lf 1564735)) (lf 108807751488355205487591464) (lf 3187075)) (node (node (lf 2214813711) (lf 1080980466855444564) (lf 2214813711) (lf 2214813711)) (node (lf 1035945575395639430) (lf 7010555469509138186272) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 679987) (lf 9060679758)) (node (node (lf 12416589993) (lf 720652912367501324) (lf 12416589993) (lf 12416589993)) (node (lf 14698586323) (lf 7231979461982978293816) (lf 14698586323) (lf 14698586323)) (lf 3514795) (lf 9371909854331165917228)))) (node (node (node (node (lf 1138821) (lf 100063611633710) (lf 1138821) (lf 1138821)) (node (lf 91276186993368266130636814) (lf 936825695286984716) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 134704738771093) (lf 936853183077679166) (lf 134704738771093) (lf 134704738771093)) (lf 3522847)) (node (node (lf 1155085) (lf 9371972909123995729972) (lf 1155085) (lf 1155085)) (node (lf 7010591510958326464662) (lf 999877188910809102) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14967054545) (lf 3178841)) (node (node (lf 1253401) (lf 963882476215320652) (lf 1253401) (lf 1253401)) (node (lf 4228358177) (lf 7010591492808599076886) (lf 4228358177) (lf 4228358177)) (lf 7584194661) (lf 102263507337262)) (node (node (lf 1319057) (lf 846754801915494414) (lf 1319057) (lf 1319057)) (node (lf 6107553867) (lf 882793494874718240) (lf 6107553867) (lf 6107553867)) (lf 16443416757) (lf 139647037456504))) (node (node (node (lf 565253) (lf 1144030862041055278) (lf 565253) (lf 565253)) (node (lf 131953275011216) (lf 7305586271203111387150) (lf 131953275011216) (lf 131953275011216)) (lf 122610110881943) (lf 3522861)) (node (node (lf 5435957263) (lf 954863184614424630) (lf 5435957263) (lf 5435957263)) (node (lf 101717040758936) (lf 738671709728833556) (lf 101717040758936) (lf 101717040758936)) (lf 1876069) (lf 3457381)) (node (node (lf 14563877013) (lf 981896877006602316) (lf 14563877013) (lf 14563877013)) (node (lf 11806195463340117327904) (lf 891795196571336726) (lf 11806195463340117327904) (lf 11806195463340117327904)) (lf 7584210991) (lf 1080962875676033076)) (node (node (lf 8412526040113757855876) (lf 936852083230507068) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 112713566560397) (lf 828752497564123172) (lf 112713566560397) (lf 112713566560397)) (lf 66528440295481) (lf 9371765739143089799212))) (node (node (node (lf 204817) (lf 7527109350565335220276) (lf 204817) (lf 204817)) (node (lf 33538930286629) (lf 6789122473134578204686) (lf 33538930286629) (lf 33538930286629)) (lf 14564368585) (lf 3473723)) (node (node (lf 14027202705) (lf 963872580610670650) (lf 14027202705) (lf 14027202705)) (node (lf 4094124085) (lf 5903651740395191353366) (lf 4094124085) (lf 4094124085)) (lf 1071983720075411622) (lf 3457387)) (node (node (lf 12684845205) (lf 125352379449422) (lf 12684845205) (lf 12684845205)) (node (lf 8412634141899923931268) (lf 792718203792261146) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 132507124990160) (lf 102263507845178)) (node (node (lf 7046766631) (lf 666609716838957068) (lf 7046766631) (lf 7046766631)) (node (lf 12396716465226405969936) (lf 828759094633889840) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 140204243271902) (lf 94566053691436))) (node (node (node (lf 1384601) (lf 7896161325630509187124) (lf 1384601) (lf 1384601)) (node (lf 34638307581975) (lf 8191147080333092323342) (lf 34638307581975) (lf 34638307581975)) (lf 1826911) (lf 3457357)) (node (node (lf 46732801122323) (lf 8412697184591615311930) (lf 46732801122323) (lf 46732801122323)) (node (lf 8523341883) (lf 720658409925640214) (lf 8523341883) (lf 8523341883)) (lf 909387) (lf 3408255)) (node (node (lf 4228128791) (lf 9371972927815693402198) (lf 4228128791) (lf 4228128791)) (node (lf 5973286983) (lf 792721502327144480) (lf 5973286983) (lf 5973286983)) (lf 2007251) (lf 116557293224020)) (node (node (lf 11611234467) (lf 7231862344203410636812) (lf 11611234467) (lf 11611234467)) (node (lf 14698569923) (lf 7674728341350577111096) (lf 14698569923) (lf 14698569923)) (lf 3211529) (lf 9371927868729675431980)))) (node (node (node (node (lf 1335431) (lf 981886979388424238) (lf 1335431) (lf 1335431)) (node (lf 91277957943849737030778894) (lf 5903624714399380570126) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1098997070630109332) (lf 999906875724759108) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3195173)) (node (node (lf 13758472331) (lf 1080962874669400116) (lf 13758472331) (lf 13758472331)) (node (lf 9076653869361651826838) (lf 6789077440436839301140) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14899937488) (lf 3342681)) (node (node (lf 5972893719) (lf 8412670172889455689804) (lf 5972893719) (lf 5972893719)) (node (lf 4228259873) (lf 828744800982728726) (lf 4228259873) (lf 4228259873)) (lf 7315693613) (lf 126452897726510)) (node (node (lf 11208532131) (lf 846764697520144416) (lf 11208532131) (lf 11208532131)) (node (lf 13758980235) (lf 999887084515459104) (lf 13758980235) (lf 13758980235)) (lf 8121147447) (lf 1080958476085477420))) (node (node (node (lf 1613957) (lf 1026940568519524398) (lf 1613957) (lf 1613957)) (node (lf 3691421747) (lf 8191029986742780477454) (lf 3691421747) (lf 3691421747)) (lf 9076798002144061571222) (lf 3522863)) (node (node (lf 3288604689) (lf 8855464076158700388406) (lf 3288604689) (lf 3288604689)) (node (lf 94905178124558541550665754) (lf 792714905257377812) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 107598678076771388835266596) (lf 3424615)) (node (node (lf 1269787) (lf 9371972922318135263308) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 999881587628425238) (lf 14161584323) (lf 14161584323)) (lf 8523735087) (lf 1144013269854748679)) (node (node (lf 88859811120685952419553286) (lf 103361073143868) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1062963875027697804) (lf 882795693092667428) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 66527500640313) (lf 7896044227642150830124))) (node (node (node (lf 598041) (lf 837768494790950964) (lf 598041) (lf 598041)) (node (lf 93091568025198314593337380) (lf 7674566188674247294990) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 104576584825608357357961290) (lf 3473729)) (node (node (lf 1812111379) (lf 1080966172667134010) (lf 1812111379) (lf 1812111379)) (node (lf 103916399665325) (lf 7305604289999667413014) (lf 103916399665325) (lf 103916399665325)) (lf 66528037642343) (lf 3359091)) (node (node (lf 12684894349) (lf 139646433427534) (lf 12684894349) (lf 12684894349)) (node (lf 1630279) (lf 855768598575562778) (lf 1630279) (lf 1630279)) (lf 132506990543024) (lf 112159112495180)) (node (node (lf 3825606697) (lf 7010438364923710062604) (lf 3825606697) (lf 3825606697)) (node (lf 16174948553) (lf 882802290162434096) (lf 16174948553) (lf 16174948553)) (lf 1040505) (lf 8412670155297269645356))) (node (node (node (lf 1138699) (lf 954862085102796852) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407757334) (lf 828740402936217614) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 69825364451407) (lf 3211601)) (node (node (lf 10182981059645284720644) (lf 9371927876426256826426) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 8523341871) (lf 738672808435154966) (lf 8523341871) (lf 8523341871)) (lf 614443) (lf 94567060062252)) (node (node (lf 1812127759) (lf 9371972930014716657754) (lf 1812127759) (lf 1812127759)) (node (lf 7047028805) (lf 7305739403486046912544) (lf 7047028805) (lf 7047028805)) (lf 1728691) (lf 1035947770123173978)) (node (node (lf 837764100167843978) (lf 792710506405560332) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 51133264076869) (lf 7969885253729721565240) (lf 51133264076869) (lf 51133264076869)) (lf 3326217) (lf 9371972904725949218860)))) (node (node (node (node (lf 1597579) (lf 1144016568389681198) (lf 1597579) (lf 1597579)) (node (lf 62125695672361) (lf 5682272792713718054926) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775720983) (lf 972886378143219782) (lf 52232775720983) (lf 52232775720983)) (lf 3211559)) (node (node (lf 5301985295) (lf 9371783759039157452854) (lf 5301985295) (lf 5301985295)) (node (lf 8120639543) (lf 6789122476433113088020) (lf 8120639543) (lf 8120639543)) (lf 14497218720) (lf 3473755)) (node (node (lf 3825475609) (lf 9371900864724097204300) (lf 3825475609) (lf 3825475609)) (node (lf 4094107681) (lf 7231979443291280621590) (lf 4094107681) (lf 4094107681)) (lf 16175177901) (lf 139647037456430)) (node (node (lf 55528894341157) (lf 1022431476434206768) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679437) (lf 6936768495413189017636) (lf 1679437) (lf 1679437)) (lf 7986667575) (lf 7527082324569524437036))) (node (node (node (lf 581639) (lf 125352379449390) (lf 581639) (lf 581639)) (node (lf 12550840499) (lf 7010456380421731205134) (lf 12550840499) (lf 12550840499)) (lf 1777753) (lf 3522869)) (node (node (lf 10805715087) (lf 918836583800078394) (lf 10805715087) (lf 10805715087)) (node (lf 105016045559963) (lf 7969822183543728963604) (lf 105016045559963) (lf 105016045559963)) (lf 1892455) (lf 3178857)) (node (node (lf 14698111123) (lf 1026937269984591950) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 7305631313796454940698) (lf 1613893) (lf 1613893)) (lf 17114718439) (lf 1144014369970962486)) (node (node (lf 1035920284480454790) (lf 6051171644292049518604) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535523106831) (lf 792724800862027814) (lf 44535523106831) (lf 44535523106831)) (lf 1999084) (lf 9371783753541599313964))) (node (node (node (lf 1384583) (lf 7896125296833490157620) (lf 1384583) (lf 1384583)) (node (lf 134702591025301) (lf 720654012684435470) (lf 134702591025301) (lf 134702591025301)) (lf 104576584825607806998102042) (lf 3227973)) (node (node (lf 12013707411) (lf 8486457139288823463994) (lf 12013707411) (lf 12013707411)) (node (lf 1548475) (lf 693636812966674454) (lf 1548475) (lf 1548475)) (lf 66527500738633) (lf 3506547)) (node (node (lf 103364831690892) (lf 981901275053113428) (lf 103364831690892) (lf 103364831690892)) (node (lf 98531217821735768159698950) (lf 8191093047033168429088) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 974931) (lf 1144026463994478599)) (node (node (lf 11879653543) (lf 6493974566855176880140) (lf 11879653543) (lf 11879653543)) (node (lf 6107603027) (lf 8191291214212866113584) (lf 6107603027) (lf 6107603027)) (lf 3195139) (lf 8043744281021662281772))) (node (node (node (lf 1812062219) (lf 963869284357554228) (lf 1812062219) (lf 1812062219)) (node (lf 105015777091735) (lf 7231979438893234110478) (lf 105015777091735) (lf 105015777091735)) (lf 6376054863) (lf 3375445)) (node (node (lf 5838921751) (lf 9371972912422530613306) (lf 5838921751) (lf 5838921751)) (node (lf 4228341807) (lf 7305658333195195957270) (lf 4228341807) (lf 4228341807)) (lf 1941707) (lf 1026915281966759980)) (node (node (lf 6375563279) (lf 8855473108646722584676) (lf 6375563279) (lf 6375563279)) (node (lf 13490512069) (lf 7231979448788838760480) (lf 13490512069) (lf 13490512069)) (lf 8121131093) (lf 125353252028516)) (node (node (lf 90673421238059478307651620) (lf 7969822179145682452492) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 102762974726248130400632900) (lf 8191291218610912624696) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3260685) (lf 9372026947921477763116))))) (node (node (node (node (node (lf 155659) (lf 98964099989550) (lf 155659) (lf 155659)) (node (lf 130304812916909) (lf 8191237151226128269324) (lf 130304812916909) (lf 130304812916909)) (node (lf 117112149942421) (lf 999900279326097464) (lf 117112149942421) (lf 117112149942421)) (lf 3162391)) (node (node (lf 10403045515) (lf 9371927873127721943092) (lf 10403045515) (lf 10403045515)) (node (lf 100617327796375) (lf 891790798524825614) (lf 100617327796375) (lf 100617327796375)) (lf 17114587351) (lf 3424599)) (node (node (lf 7896026202252887867526) (lf 9372026955618059157562) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819316918) (lf 7674638250666331865110) (lf 12819316918) (lf 12819316918)) (lf 1663147) (lf 1144008872278605868)) (node (node (lf 10551960982613441822734) (lf 1080990362460094566) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 14564335817) (lf 855771897110446112) (lf 14564335817) (lf 14564335817)) (lf 2007269) (lf 1144046255204073477))) (node (node (node (lf 106501) (lf 8053702702) (lf 106501) (lf 106501)) (node (lf 97318323159184) (lf 6789077437138304417806) (lf 97318323159184) (lf 97318323159184)) (lf 103367511432038389123694614) (lf 3391789)) (node (node (lf 1140973581) (lf 1080963973643878454) (lf 1140973581) (lf 1140973581)) (node (lf 101717040857256) (lf 720657311219318804) (lf 101717040857256) (lf 101717040857256)) (lf 1876195) (lf 3514795)) (node (node (lf 12416393367) (lf 963882478497087564) (lf 12416393367) (lf 12416393367)) (node (lf 466993) (lf 855766399552307222) (lf 466993) (lf 466993)) (lf 7584211047) (lf 981883683739484212)) (node (node (lf 6641602578041397330052) (lf 855787289937690684) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 100344827939109294114947140) (lf 6936804524210208047140) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16577781943) (lf 9371756731943835041836))) (node (node (node (lf 204807) (lf 8043600170231632674868) (lf 204807) (lf 204807)) (node (lf 6863008549520194945170) (lf 693632414114856974) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14564384981) (lf 3359035)) (node (node (lf 14026940557) (lf 918836586618650682) (lf 14026940557) (lf 14026940557)) (node (lf 846779546229620890) (lf 882786896999645204) (lf 846779546229620890) (lf 846779546229620890)) (lf 108203214782563297027211302) (lf 3359083)) (node (node (lf 10805797005) (lf 1026940568519524430) (lf 10805797005) (lf 10805797005)) (node (lf 97926681079912863791333380) (lf 720660609754202138) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 62129454063665) (lf 981886982408585274)) (node (node (lf 2751782949) (lf 6051198665889813790732) (lf 2751782949) (lf 2751782949)) (node (lf 62127843434573) (lf 6936804530807277813808) (lf 62127843434573) (lf 62127843434573)) (lf 2089087) (lf 9371864818334892130348))) (node (node (node (lf 1253521) (lf 1080962874132250676) (lf 1253521) (lf 1253521)) (node (lf 34638441930775) (lf 7674593210272011567118) (lf 34638441930775) (lf 34638441930775)) (lf 999919527894007962) (lf 3293511)) (node (node (lf 12013756563) (lf 8486466146488078221370) (lf 12013756563) (lf 12013756563)) (node (lf 4228341815) (lf 7305631311597431685142) (lf 4228341815) (lf 4228341815)) (lf 108807751488355205353373736) (lf 3219847)) (node (node (lf 4228128795) (lf 9372026969911710318676) (lf 4228128795) (lf 4228128795)) (node (lf 1646665) (lf 7674638256163890004000) (lf 1646665) (lf 1646665)) (lf 111830139851395718072385586) (lf 139647037456462)) (node (node (lf 3154485291) (lf 720652913172807692) (lf 3154485291) (lf 3154485291)) (node (lf 14295916739) (lf 7305766438277950718008) (lf 14295916739) (lf 14295916739)) (lf 3547567) (lf 8412697176895033917484)))) (node (node (node (node (lf 1204357) (lf 1144014369366392878) (lf 1204357) (lf 1204357)) (node (lf 91277957943850287122169894) (lf 999876089399181324) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134704470204565) (lf 891820485338775620) (lf 134704470204565) (lf 134704470204565)) (lf 3359011)) (node (node (lf 9887652990688889487364) (lf 8855473082258443518004) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9076653869361651925158) (lf 999877189581914126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14967054497) (lf 3211609)) (node (node (lf 1677910037) (lf 1080976068271784012) (lf 1677910037) (lf 1677910037)) (node (lf 4228325425) (lf 7305739397988488773654) (lf 4228325425) (lf 4228325425)) (lf 7584194637) (lf 9060335662)) (node (node (lf 2617548835) (lf 846758100450377748) (lf 2617548835) (lf 2617548835)) (node (lf 6107521035) (lf 936836689597956128) (lf 6107521035) (lf 6107521035)) (lf 2023543) (lf 810742494416715820))) (node (node (node (lf 1155205) (lf 1026938369496236078) (lf 1155205) (lf 1155205)) (node (lf 131953274978448) (lf 7674521152677973508110) (lf 131953274978448) (lf 131953274978448)) (lf 119311441649815) (lf 3408175)) (node (node (lf 2214731789) (lf 8855401025763917086774) (lf 2214731789) (lf 2214731789)) (node (lf 101716906541208) (lf 6789194534027151147028) (lf 101716906541208) (lf 101716906541208)) (lf 57731139018789) (lf 3506533)) (node (node (lf 12416458905) (lf 9371927886321861476428) (lf 12416458905) (lf 12416458905)) (node (lf 4765294659) (lf 936831192845123606) (lf 4765294659) (lf 4765294659)) (lf 7449927759) (lf 98964972961844)) (node (node (lf 1368103) (lf 972880880249536572) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 855774095328395300) (lf 114912724033677) (lf 114912724033677)) (lf 8121032793) (lf 7527109346167288709164))) (node (node (node (lf 335889) (lf 837768491972378676) (lf 335889) (lf 335889)) (node (lf 33538930286613) (lf 7010483402019495477262) (lf 33538930286613) (lf 33538930286613)) (lf 14564368537) (lf 3506491)) (node (node (lf 7674638256168252850316) (lf 981886979388588090) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094124077) (lf 6493947550754970746902) (lf 4094124077) (lf 4094124077)) (lf 9076870067985174806694) (lf 3539307)) (node (node (lf 12684845197) (lf 1144039658134208590) (lf 12684845197) (lf 12684845197)) (node (lf 8412670170696942895236) (lf 7674674281662374150170) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 132507124990128) (lf 102263642062906)) (node (node (lf 3288670245) (lf 5903633720499123699724) (lf 3288670245) (lf 3288670245)) (node (lf 14027432137) (lf 8191183127821809025072) (lf 14027432137) (lf 14027432137)) (lf 140204243271870) (lf 1144008871808450604))) (node (node (node (lf 1646745) (lf 8043735278220454035508) (lf 1646745) (lf 1646745)) (node (lf 65425170161703) (lf 792711606722494478) (lf 65425170161703) (lf 65425170161703)) (lf 52232909938767) (lf 3490125)) (node (node (lf 46732801155093) (lf 8486484160886587736122) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228309039) (lf 8191075027137100775446) (lf 4228309039) (lf 4228309039)) (lf 909355) (lf 3473791)) (node (node (lf 6375612439) (lf 1080981566367072342) (lf 6375612439) (lf 6375612439)) (node (lf 7047028807) (lf 6936804522011184791584) (lf 7047028807) (lf 7047028807)) (lf 2007219) (lf 1144030862645379156)) (node (node (lf 12550774955) (lf 738667310877016076) (lf 12550774955) (lf 12550774955)) (node (lf 14698569875) (lf 7969876246530466807864) (lf 14698569875) (lf 14698569875)) (lf 3227913) (lf 8486529189186280128556)))) (node (node (node (node (lf 1597575) (lf 1026922976333217838) (lf 1597575) (lf 1597575)) (node (lf 3288719405) (lf 6789068429939049660430) (lf 3288719405) (lf 3288719405)) (node (lf 1098995421161226388) (lf 999906876395864132) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3227941)) (node (node (lf 13758505101) (lf 9372026952319524274228) (lf 13758505101) (lf 13758505101)) (node (lf 9076653868811560468630) (lf 7010438369321756573716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 122060287901856) (lf 3359067)) (node (node (lf 2214797333) (lf 8486457149184428113996) (lf 2214797333) (lf 2214797333)) (node (lf 516145) (lf 8191183113528157863958) (lf 516145) (lf 516145)) (lf 7315497005) (lf 131950455947310)) (node (node (lf 12013854883) (lf 846766896543399972) (lf 12013854883) (lf 12013854883)) (node (lf 14698504387) (lf 87967910297632) (lf 14698504387) (lf 14698504387)) (lf 8523800663) (lf 94566053429292))) (node (node (node (lf 122887) (lf 1080983764853276718) (lf 122887) (lf 122887)) (node (lf 3959857203) (lf 675618016410648590) (lf 3959857203) (lf 3959857203)) (lf 9076770979996205891734) (lf 3375413)) (node (node (lf 5436088337) (lf 8855473083357955145782) (lf 5436088337) (lf 5436088337)) (node (lf 94905178124558541550600218) (lf 7010591491709087449108) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1099008066820260036) (lf 3457383)) (node (node (lf 6107389979) (lf 1080976068808933452) (lf 6107389979) (lf 6107389979)) (node (lf 13624729795) (lf 6493974574551758274586) (lf 13624729795) (lf 13624729795)) (lf 7449731119) (lf 1144013270459334708)) (node (node (lf 100616656707747) (lf 108859906392134) (lf 100616656707747) (lf 100616656707747)) (node (lf 1062962225558880396) (lf 936838888621211684) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1040507) (lf 8412553061706957799468))) (node (node (node (lf 79791760605869320014184452) (lf 9371783757939645825076) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 93091568025196665124454420) (lf 7969714093854136991758) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 104576584825608357357961242) (lf 3547567)) (node (node (lf 1812127763) (lf 102262635085882) (lf 1812127763) (lf 1812127763)) (node (lf 12685107381) (lf 7674539171474529533974) (lf 12685107381) (lf 12685107381)) (lf 62129454243913) (lf 3391859)) (node (node (lf 846764701211852940) (lf 8855401042256591503444) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 56630687948871) (lf 936833391868379162) (lf 56630687948871) (lf 56630687948871)) (lf 958563) (lf 112158239719431)) (node (node (lf 7046832169) (lf 7231799293808627335180) (lf 7046832169) (lf 7046832169)) (node (lf 16174948497) (lf 882802290967740464) (lf 16174948497) (lf 16174948497)) (lf 1040497) (lf 8855392013067104190508))) (node (node (node (lf 1006739467) (lf 9371900851529957670964) (lf 1006739467) (lf 1006739467)) (node (lf 105015777091763) (lf 8191183109130111352846) (lf 105015777091763) (lf 105015777091763)) (lf 6376087631) (lf 3244369)) (node (node (lf 14295670933) (lf 8486529196882861523002) (lf 14295670933) (lf 14295670933)) (node (lf 1040447) (lf 8191093041535610290198) (lf 1040447) (lf 1040447)) (lf 109412288176133264657432618) (lf 918828890909671468)) (node (node (lf 4228079639) (lf 1080983765390327898) (lf 4228079639) (lf 4228079639)) (node (lf 5973352521) (lf 7674674284960909033504) (lf 5973352521) (lf 5973352521)) (lf 1108019663920054450) (lf 119855828107354)) (node (node (lf 1417261) (lf 792710507210866700) (lf 1417261) (lf 1417261)) (node (lf 51133264076821) (lf 8191246182614638837816) (lf 51133264076821) (lf 51133264076821)) (lf 3178765) (lf 8855473077860397006892)))) (node (node (node (node (lf 1335443) (lf 954875276826345518) (lf 1335443) (lf 1335443)) (node (lf 3288702993) (lf 5903633721598635327502) (lf 3288702993) (lf 3288702993)) (node (lf 48934106488855) (lf 999907975907491910) (lf 48934106488855) (lf 48934106488855)) (lf 3227943)) (node (node (lf 79174434898054) (lf 7822338321638029361206) (lf 79174434898054) (lf 79174434898054)) (node (lf 3825639465) (lf 7010483405318030360596) (lf 3825639465) (lf 3825639465)) (lf 827491) (lf 3490139)) (node (node (lf 5972959257) (lf 8043744298613848326220) (lf 5972959257) (lf 5972959257)) (node (lf 4094042145) (lf 7674701301061115166742) (lf 4094042145) (lf 4094042145)) (lf 1941733) (lf 918833288956182580)) (node (node (lf 88253503491431971867082756) (lf 124806381764656) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 51132727140421) (lf 7010555471708161441828) (lf 51132727140421) (lf 51132727140421)) (lf 17114783975) (lf 810742496161595436))) (node (node (node (lf 1171591) (lf 1144039658134208558) (lf 1171591) (lf 1171591)) (node (lf 12148170915) (lf 7231817309306648477710) (lf 12148170915) (lf 12148170915)) (lf 66526426882133) (lf 3408183)) (node (node (lf 11879456911) (lf 7822338323837052616762) (lf 11879456911) (lf 11879456911)) (node (lf 105015911276699) (lf 828743701471100948) (lf 105015911276699) (lf 105015911276699)) (lf 65427989127207) (lf 3211625)) (node (node (lf 14698111115) (lf 1080980466318344270) (lf 14698111115) (lf 14698111115)) (node (lf 55531042021443) (lf 7674566195271317061658) (lf 55531042021443) (lf 55531042021443)) (lf 1974385) (lf 918836587625283642)) (node (node (lf 8486322021408760414342) (lf 7010402336126691033100) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 52232104501263) (lf 7674674288259443916838) (lf 52232104501263) (lf 52232104501263)) (lf 16376496316) (lf 7822338316140471222316))) (node (node (node (lf 1646727) (lf 8043699249423435006004) (lf 1646727) (lf 1646727)) (node (lf 9002857885867424759972) (lf 6789140487533087719438) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 122060489244874) (lf 3293509)) (node (node (lf 14161191059) (lf 954865383637680186) (lf 14161191059) (lf 14161191059)) (node (lf 12685058221) (lf 6493974572352735019030) (lf 12685058221) (lf 12685058221)) (lf 66528037642313) (lf 3539315)) (node (node (lf 103364428988556) (lf 8855464092651374805076) (lf 103364428988556) (lf 103364428988556)) (node (lf 963880284776317062) (lf 7969741125347505913888) (lf 963880284776317062) (lf 963880284776317062)) (lf 974899) (lf 1144026464598868044)) (node (node (lf 12416524455) (lf 6789122472035066576908) (lf 12416524455) (lf 12416524455)) (node (lf 6107619411) (lf 96764003319856) (lf 6107619411) (lf 6107619411)) (lf 3227907) (lf 8412679162496524402732))) (node (node (node (lf 9597722763) (lf 9371909858729212428340) (lf 9597722763) (lf 9597722763)) (node (lf 101717107859607) (lf 7969849201842958352398) (lf 101717107859607) (lf 101717107859607)) (lf 8523604055) (lf 3424597)) (node (node (lf 84023517546404981246148614) (lf 8855473085556978401338) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8523341883) (lf 7674593214670058078230) (lf 8523341883) (lf 8523341883)) (lf 1941675) (lf 1035922481355735084)) (node (node (lf 4228046863) (lf 1035953266674679908) (lf 4228046863) (lf 4228046863)) (node (lf 14027399367) (lf 7674701306558673305632) (lf 14027399367) (lf 14027399367)) (lf 8121131061) (lf 1144039658738401380)) (node (node (lf 90673421238059478307651596) (lf 828739303424589836) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 102762974708232082422267924) (lf 936849884542795832) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3195157) (lf 1144008871808794668))))) (node (node (node (node (node (lf 548875) (lf 1144013269854748718) (lf 548875) (lf 548875)) (node (lf 8707709976289488486564) (lf 7969930265536739541004) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 134704738771141) (lf 7674701321951836094524) (lf 134704738771141) (lf 134704738771141)) (lf 3408159)) (node (node (lf 13624270987) (lf 8855464075059188760628) (lf 13624270987) (lf 13624270987)) (node (lf 105015642742935) (lf 936826794798612494) (lf 105015642742935) (lf 105015642742935)) (lf 140202699612375) (lf 3473751)) (node (node (lf 963870386017198214) (lf 1144016568390189114) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 139650796044470) (lf 8191147084731138834454) (lf 139650796044470) (lf 139650796044470)) (lf 1071986468854513834) (lf 1144008872412823596)) (node (node (lf 1318945) (lf 1144046255204139120) (lf 1318945) (lf 1318945)) (node (lf 5302231115) (lf 7674728328156437577760) (lf 5302231115) (lf 5302231115)) (lf 2007253) (lf 1144046255204073479))) (node (node (node (lf 172037) (lf 1080980466318344238) (lf 172037) (lf 172037)) (node (lf 131953275011240) (lf 7010438366023221690382) (lf 131953275011240) (lf 131953275011240)) (lf 119311441748119) (lf 3440941)) (node (node (lf 2214731791) (lf 100063611830326) (lf 2214731791) (lf 2214731791)) (node (lf 101717040857240) (lf 6493992585651732906004) (lf 101717040857240) (lf 101717040857240)) (lf 1892579) (lf 3375461)) (node (node (lf 14563877015) (lf 9371909871923351961676) (lf 14563877015) (lf 14563877015)) (node (lf 466977) (lf 7674728322658879438870) (lf 466977) (lf 466977)) (lf 8523751535) (lf 1026919680013271092)) (node (node (lf 8412526037914533249156) (lf 882808887701962812) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344827939107644646129676) (lf 7231952429390097743908) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16577650871) (lf 8412535047308448284716))) (node (node (node (lf 335879) (lf 8855256909476329340980) (lf 335879) (lf 335879)) (node (lf 1482805) (lf 8191048001141289992206) (lf 1482805) (lf 1482805)) (lf 14564384969) (lf 3391803)) (node (node (lf 11879587985) (lf 9371864826031473524794) (lf 11879587985) (lf 11879587985)) (node (lf 855786745484361882) (lf 936830092528189460) (lf 855786745484361882) (lf 855786745484361882)) (lf 1108016365720846534) (lf 3391851)) (node (node (lf 12684894363) (lf 1080983764853276750) (lf 12684894363) (lf 12684894363)) (node (lf 97926681115941660810297348) (lf 7010555466210603302938) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7583965233) (lf 1026922978682372154)) (node (node (lf 3288670247) (lf 7231790286609372577804) (lf 3288670247) (lf 3288670247)) (node (lf 12396576851988690042896) (lf 7010591507102250238000) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 115457101795695841518534718) (lf 963864884029276204))) (node (node (node (lf 1384593) (lf 98964100202548) (lf 1384593) (lf 1384593)) (node (lf 65425170178103) (lf 8191102044336818536462) (lf 65425170178103) (lf 65425170178103)) (lf 51133398294605) (lf 3342663)) (node (node (lf 14161240211) (lf 8855401027962940342330) (lf 14161240211) (lf 14161240211)) (node (lf 4228341807) (lf 7674566193072293806102) (lf 4228341807) (lf 4228341807)) (lf 893003) (lf 3416479)) (node (node (lf 6375612443) (lf 8412697199984778100822) (lf 6375612443) (lf 6375612443)) (node (lf 4899528773) (lf 792721501521838112) (lf 4899528773) (lf 4899528773)) (lf 2023669) (lf 1026937272199315540)) (node (node (lf 3959791659) (lf 6493992581253686394892) (lf 3959791659) (lf 3959791659)) (node (lf 14295916691) (lf 7674701319752812838968) (lf 14295916691) (lf 14295916691)) (lf 3383707) (lf 8855419034664868462636)))) (node (node (node (node (lf 1138823) (lf 918836583665713198) (lf 1138823) (lf 1138823)) (node (lf 91277957943850287122169870) (lf 5534689832924518449166) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1098997070630109380) (lf 8191291225207982391364) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3424547)) (node (node (lf 9887797105876965343236) (lf 1035926878395613236) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9076653869361651925142) (lf 5682272796012252938260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14966988961) (lf 3277145)) (node (node (lf 2214797335) (lf 112158239735884) (lf 2214797335) (lf 2214797335)) (node (lf 4228325409) (lf 7674674279463350894614) (lf 4228325409) (lf 4228325409)) (lf 7584194605) (lf 117656804573230)) (node (node (lf 2885984291) (lf 846759199962005526) (lf 2885984291) (lf 2885984291)) (node (lf 13758980291) (lf 936836690403262496) (lf 13758980291) (lf 13758980291)) (lf 8121147495) (lf 981879282806931500))) (node (node (node (lf 1220741) (lf 1080981565829988398) (lf 1220741) (lf 1220741)) (node (lf 1080961228892078224) (lf 7969669057857863204878) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 135804250415255) (lf 3440943)) (node (node (lf 3288473613) (lf 8855419040162426601526) (lf 3288473613) (lf 3288473613)) (node (lf 1531963) (lf 6936768486617095995412) (lf 1531963) (lf 1531963)) (lf 107598678076773038304280644) (lf 3539301)) (node (node (lf 14563942553) (lf 8855464088253328293964) (lf 14563942553) (lf 14563942553)) (node (lf 13356277955) (lf 8191327228716233981974) (lf 13356277955) (lf 13356277955)) (lf 7449927727) (lf 1144013269854748677)) (node (node (lf 56628540203047) (lf 103360737542204) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062963875027697860) (lf 7674728330355460833316) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 8121032761) (lf 837764093925867564))) (node (node (node (lf 598033) (lf 8412553066105004310580) (lf 598033) (lf 598033)) (node (lf 31339638464533) (lf 7231844330904412749838) (lf 31339638464533) (lf 31339638464533)) (lf 977398781112287384) (lf 3522875)) (node (node (lf 1204243) (lf 1026922976333381690) (lf 1204243) (lf 1204243)) (node (lf 33539064504365) (lf 7010456384819777716246) (lf 33539064504365) (lf 33539064504365)) (lf 62129454243941) (lf 3285391)) (node (node (lf 10805747853) (lf 126451891093582) (lf 10805747853) (lf 10805747853)) (node (lf 8412670172895966150788) (lf 8191183115727181119514) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1085498367919390896) (lf 1144016568994218042)) (node (node (lf 3825541157) (lf 6051207673089068548108) (lf 3825541157) (lf 3825541157)) (node (lf 16174948557) (lf 828759095439196208) (lf 16174948557) (lf 16174948557)) (lf 140204243140798) (lf 7896161321232462676012))) (node (node (node (lf 1646761) (lf 8412670159695316156468) (lf 1646761) (lf 1646761)) (node (lf 93696104730989123407855654) (lf 7010591488410552565774) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 69825364451415) (lf 3457359)) (node (node (lf 10182836929063844724740) (lf 8855419042361449857082) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 516151) (lf 720658410730946582) (lf 516151) (lf 516151)) (lf 811083) (lf 3539327)) (node (node (lf 4228128783) (lf 8855464095949909688410) (lf 4228128783) (lf 4228128783)) (node (lf 5436416069) (lf 7010591498306157215776) (lf 5436416069) (lf 5436416069)) (lf 2023635) (lf 1080981567373705302)) (node (node (lf 12550758563) (lf 7231916387398939181068) (lf 12550758563) (lf 12550758563)) (node (lf 1744981) (lf 882806688208945208) (lf 1744981) (lf 1744981)) (lf 3260681) (lf 8855464070661142249516)))) (node (node (node (node (lf 1204363) (lf 1080966172666970158) (lf 1204363) (lf 1204363)) (node (lf 7583703087) (lf 7010429358823966933006) (lf 7583703087) (lf 7583703087)) (node (lf 1098997070629994644) (lf 936857581124190278) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3309861)) (node (node (lf 13758734477) (lf 1144013269855305780) (lf 13758734477) (lf 13758734477)) (node (lf 3825655861) (lf 8191029990041315360788) (lf 3825655861) (lf 3825655861)) (lf 14899937440) (lf 3391835)) (node (node (lf 3825410069) (lf 8855392030659290234956) (lf 3825410069) (lf 3825410069)) (node (lf 516129) (lf 828744801788035094) (lf 516129) (lf 516129)) (lf 1974509) (lf 8926461998)) (node (node (lf 8338730055520019054755) (lf 846767996055027750) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698504331) (lf 999887085186564128) (lf 14698504331) (lf 14698504331)) (lf 7986798679) (lf 1144008871808188460))) (node (node (node (lf 188423) (lf 119854821228590) (lf 188423) (lf 188423)) (node (lf 3959873587) (lf 5903651735997144842254) (lf 3959873587) (lf 3959873587)) (lf 9076798002144061472918) (lf 3424565)) (node (node (lf 5436219409) (lf 1080963974181027894) (lf 5436219409) (lf 5436219409)) (node (lf 94905178115550791936065562) (lf 7231952420594004721684) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1099008066820260004) (lf 3506535)) (node (node (lf 50031738707987) (lf 9372026965513663807564) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161600707) (lf 7010483408616565243930) (lf 14161600707) (lf 14161600707)) (lf 16175194343) (lf 1080963975187660854)) (node (node (lf 127005875314855) (lf 124808529248336) (lf 127005875314855) (lf 127005875314855)) (node (lf 1062963875027648652) (lf 6789194543922755797030) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1007707) (lf 8855274919476792344620))) (node (node (node (lf 1187975) (lf 918833285265195060) (lf 1187975) (lf 1187975)) (node (lf 101716973740181) (lf 720654011879129102) (lf 101716973740181) (lf 101716973740181)) (lf 104576584825608357357895706) (lf 3178821)) (node (node (lf 10134659219) (lf 8043735281518988918842) (lf 10134659219) (lf 10134659219)) (node (lf 12685107373) (lf 693636812161368086) (lf 12685107373) (lf 12685107373)) (lf 66528037642341) (lf 3424627)) (node (node (lf 87971266199692) (lf 8412697198885266473044) (lf 87971266199692) (lf 87971266199692)) (node (lf 98530627489893313900199942) (lf 8191327230915257237530) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1007735) (lf 1144026463994478597)) (node (node (lf 7046897705) (lf 7674539165976971395084) (lf 7046897705) (lf 7046897705)) (node (lf 1080978823225868432) (lf 891809490222497840) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 991345) (lf 954857687056285740))) (node (node (node (lf 1812045835) (lf 8043744285419708792884) (lf 1812045835) (lf 1812045835)) (node (lf 101717107957911) (lf 828740403741523982) (lf 101717107957911) (lf 101717107957911)) (lf 8523604059) (lf 3260753)) (node (node (lf 7822230218758660702340) (lf 8855464078357723643962) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638576148527) (lf 738672809240461334) (lf 34638576148527) (lf 34638576148527)) (lf 1958125) (lf 954857687928700972)) (node (node (lf 6375563287) (lf 9372026973210245202010) (lf 6375563287) (lf 6375563287)) (node (lf 7047094345) (lf 828750298540867616) (lf 7047094345) (lf 7047094345)) (lf 2007157) (lf 1080989263820882020)) (node (node (lf 24741897609229) (lf 7231952416195958210572) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972254741) (lf 891813888269008952) (lf 48933972254741) (lf 48933972254741)) (lf 3195149) (lf 9371981911925203976236)))) (node (node (node (node (lf 1597587) (lf 963882476215304238) (lf 1597587) (lf 1597587)) (node (lf 7583703085) (lf 6051207674188580175886) (lf 7583703085) (lf 7583703085)) (node (lf 52232641372183) (lf 999913472794525776) (lf 52232641372183) (lf 52232641372183)) (lf 3309863)) (node (node (lf 9664848006) (lf 7896125297933001785398) (lf 9664848006) (lf 9664848006)) (node (lf 3825639449) (lf 7674566191972782178324) (lf 3825639449) (lf 3825639449)) (lf 843875) (lf 3539291)) (node (node (lf 5973155865) (lf 8412679180088710447180) (lf 5973155865) (lf 5973155865)) (node (lf 499761) (lf 7969849206241004863510) (lf 499761) (lf 499761)) (lf 1941709) (lf 918833289090400308)) (node (node (lf 88255274414891845003001860) (lf 846777891659677752) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535388872717) (lf 7231916400593078714404) (lf 44535388872717) (lf 44535388872717)) (lf 17114783959) (lf 8043591158634331406380))) (node (node (node (lf 1237127) (lf 131949449314350) (lf 1237127) (lf 1237127)) (node (lf 12550856883) (lf 7305604285601620901902) (lf 12550856883) (lf 12550856883)) (lf 12691760790363645214744) (lf 3424567)) (node (node (lf 14026940559) (lf 7896125300132025040954) (lf 14026940559) (lf 14026940559)) (node (lf 855787295844221098) (lf 828743702276407316) (lf 855787295844221098) (lf 855787295844221098)) (lf 57731273252903) (lf 3260777)) (node (node (lf 14698373275) (lf 116556286296142) (lf 14698373275) (lf 14698373275)) (node (lf 55531042054213) (lf 7969714100451206758426) (lf 55531042054213) (lf 55531042054213)) (lf 62129856913489) (lf 102263641718842)) (node (node (lf 1035927981128999046) (lf 7674485122781442850828) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 100949364644900102929465358) (lf 828753597881057318) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1999036) (lf 7896125292435443646508))) (node (node (node (lf 1187973) (lf 918833288083767348) (lf 1187973) (lf 1187973)) (node (lf 9002857885867424759956) (lf 8191093037137563779086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 122060489244826) (lf 3342661)) (node (node (lf 10403111059) (lf 9371900854828492554298) (lf 10403111059) (lf 10403111059)) (node (lf 1548469) (lf 6789122477532624715798) (lf 1548469) (lf 1548469)) (lf 108807456308923179341512744) (lf 3252619)) (node (node (lf 103364831641740) (lf 1026937271326900308) (lf 103364831641740) (lf 103364831641740)) (node (lf 1035937878814244998) (lf 6789194540624220913696) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 811091) (lf 131950321729614)) (node (node (lf 11879653541) (lf 7231844329804901122060) (lf 11879653541) (lf 11879653541)) (node (lf 6107586579) (lf 999895881279586352) (lf 6107586579) (lf 6107586579)) (lf 3416479) (lf 8855401020266358947884))) (node (node (node (lf 10403029131) (lf 8412697181293080428596) (lf 10403029131) (lf 10403029131)) (node (lf 135802102669463) (lf 855762000700489742) (lf 135802102669463) (lf 135802102669463)) (lf 8523604047) (lf 3473749)) (node (node (lf 118209782145171) (lf 1035930176930496570) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309039) (lf 8191102048734865047574) (lf 4228309039) (lf 4228309039)) (lf 1958115) (lf 1080958477495304236)) (node (node (lf 6375530511) (lf 1080989262948466788) (lf 6375530511) (lf 6375530511)) (node (lf 14564270279) (lf 7969849211738563002400) (lf 14564270279) (lf 14564270279)) (lf 7852564565) (lf 1080990363466727526)) (node (node (lf 90673421238057828838834188) (lf 828739304229896204) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 102762974726246480931749908) (lf 972878680756518968) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3277077) (lf 98961281417262))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080963973643681838) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34637904994343) (lf 8191291194421656813580) (lf 34637904994343) (lf 34637904994343)) (node (lf 119311307415701) (lf 8191291220809935880252) (lf 119311307415701) (lf 119311307415701)) (lf 3490079)) (node (node (lf 13624369291) (lf 1026919679140855860) (lf 13624369291) (lf 13624369291)) (node (lf 135801968320663) (lf 8191327224318187470862) (lf 135801968320663) (lf 135801968320663)) (lf 139652943790294) (lf 3490135)) (node (node (lf 963870385950048390) (lf 954875276826361932) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17047216314) (lf 792716004769005590) (lf 17047216314) (lf 17047216314)) (lf 1941613) (lf 98964972404782)) (node (node (lf 1319065) (lf 846753702403866636) (lf 1319065) (lf 1319065)) (node (lf 6107537483) (lf 882793494069411872) (lf 6107537483) (lf 6107537483)) (lf 2007221) (lf 1144046255808168048))) (node (node (node (lf 303109) (lf 116556286296110) (lf 303109) (lf 303109)) (node (lf 1080961228892078224) (lf 7231799294908138962958) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 135804653084887) (lf 3457325)) (node (node (lf 3288473615) (lf 8855392018564662329398) (lf 3288473615) (lf 3288473615)) (node (lf 833265998702641304) (lf 6789140490831622602772) (lf 833265998702641304) (lf 833265998702641304)) (lf 1859747) (lf 3424613)) (node (node (lf 12416393365) (lf 8855419052257054507084) (lf 12416393365) (lf 12416393365)) (node (lf 401441) (lf 8191246163922941165590) (lf 401441) (lf 401441)) (lf 7584211023) (lf 1080962875541815348)) (node (node (lf 8412526040113556504708) (lf 891816086956720188) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912724082829) (lf 7674674287159932289060) (lf 114912724082829) (lf 114912724082829)) (lf 66528440295513) (lf 8855256905078282829868))) (node (node (node (lf 204805) (lf 819754096281436212) (lf 204805) (lf 204805)) (node (lf 29140480991253) (lf 6493974567954688507918) (lf 29140480991253) (lf 29140480991253)) (lf 14564384921) (lf 3440955)) (node (node (lf 14027071633) (lf 954865381221711930) (lf 14027071633) (lf 14027071633)) (node (lf 1548349) (lf 936830093333495828) (lf 1548349) (lf 1548349)) (lf 1108016365720846502) (lf 3441003)) (node (node (lf 10403094669) (lf 119854821228622) (lf 10403094669) (lf 10403094669)) (node (lf 7822338331541218279556) (lf 7674638252865355120666) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 132507191877809) (lf 1080966174210916410)) (node (node (lf 3825541159) (lf 7674512144379207122956) (lf 3825541159) (lf 3825541159)) (node (lf 12396716465226540187664) (lf 7231952435987167510576) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 140204310257855) (lf 1026915279751987244))) (node (node (node (lf 1646737) (lf 1144013269854961716) (lf 1646737) (lf 1646737)) (node (lf 31339772698647) (lf 7674638246268285353998) (lf 31339772698647) (lf 31339772698647)) (lf 191321265045580) (lf 3375437)) (node (node (lf 1220629) (lf 9371909862027747311674) (lf 1220629) (lf 1220629)) (node (lf 516155) (lf 7969714098252183502870) (lf 516155) (lf 516155)) (lf 892971) (lf 3383707)) (node (node (lf 2214780943) (lf 8855464093750886432854) (lf 2214780943) (lf 2214780943)) (node (lf 5436416071) (lf 8191147090228696973344) (lf 5436416071) (lf 5436416071)) (lf 2007267) (lf 1080980467862077524)) (node (node (lf 3959808043) (lf 6789140486433576091660) (lf 3959808043) (lf 3959808043)) (node (lf 14698602707) (lf 855785090444673080) (lf 14698602707) (lf 14698602707)) (lf 3178761) (lf 981879284820557868)))) (node (node (node (node (lf 1204359) (lf 954865381221548078) (lf 1204359) (lf 1204359)) (node (lf 91277957943850287122137102) (lf 5682263785514463297550) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 972894631594852500) (lf 936856481612562500) (lf 972894631594852500) (lf 972894631594852500)) (lf 3178789)) (node (node (lf 81000834017446539126980612) (lf 9371981916323250487348) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076626847213796245654) (lf 5903633724897170210836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14564335777) (lf 3293529)) (node (node (lf 3825410071) (lf 7896161338824648720460) (lf 3825410071) (lf 3825410071)) (node (lf 516153) (lf 7969822184643240591382) (lf 516153) (lf 516153)) (lf 7315693645) (lf 125353251864622)) (node (node (lf 87650737709102135901454371) (lf 846761398985261082) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14698520779) (lf 972865487422292000) (lf 14698520779) (lf 14698520779)) (lf 8121147479) (lf 1026915279751725100))) (node (node (node (lf 1351813) (lf 117655797940270) (lf 1351813) (lf 1351813)) (node (lf 1466419) (lf 675618015605342222) (lf 1466419) (lf 1466419)) (lf 8191327264458147414166) (lf 3457327)) (node (node (lf 5435957261) (lf 981884782378696758) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124558541550665770) (lf 7674638249566820237332) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 107598678076773038304280612) (lf 3408231)) (node (node (lf 14564139161) (lf 1026932873280389196) (lf 14564139161) (lf 14564139161)) (node (lf 13624713411) (lf 999881586957320214) (lf 13624713411) (lf 13624713411)) (lf 8523735119) (lf 1144013270325116980)) (node (node (lf 88859811120682653817520134) (lf 999902478013808700) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 936861435992506508) (lf 7969876235535350530084) (lf 936861435992506508) (lf 936861435992506508)) (lf 8120901689) (lf 7822257251347178405932))) (node (node (node (lf 335897) (lf 8855274923874838855732) (lf 335897) (lf 335897)) (node (lf 33538661720085) (lf 7305631307199385174030) (lf 33538661720085) (lf 33538661720085)) (lf 1794139) (lf 3350935)) (node (node (lf 1543675923) (lf 1035930175722340410) (lf 1543675923) (lf 1543675923)) (node (lf 4094074925) (lf 7231817313704694988822) (lf 4094074925) (lf 4094074925)) (lf 66527500755045) (lf 3482023)) (node (node (lf 12684894357) (lf 131949449314382) (lf 12684894357) (lf 12684894357)) (node (lf 8412670172896167501956) (lf 7969849208440028119066) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 132507124760752) (lf 963882476215304197)) (node (node (lf 7046766629) (lf 6789077436038792790028) (lf 7046766629) (lf 7046766629)) (node (lf 14027432081) (lf 7674728336952530599984) (lf 14027432081) (lf 14027432081)) (lf 8523817073) (lf 8043735273822407524396))) (node (node (node (lf 7379454317793767374980) (lf 8855392017465150701620) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 93696104730989123407855638) (lf 7674674275065304383502) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6376087639) (lf 3490127)) (node (node (lf 10182981044251920580612) (lf 981886981401952314) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 516143) (lf 6789140491931134230550) (lf 516143) (lf 516143)) (lf 811051) (lf 94566925844524)) (node (node (lf 6375612431) (lf 1026940569861783642) (lf 6375612431) (lf 6375612431)) (node (lf 5973286981) (lf 7231952427191074488352) (lf 5973286981) (lf 5973286981)) (lf 2023603) (lf 117656804851798)) (node (node (lf 12550758539) (lf 7674638245168773726220) (lf 12550758539) (lf 12550758539)) (node (lf 51132995625029) (lf 882806689014251576) (lf 51132995625029) (lf 51132995625029)) (lf 3293449) (lf 1026915281094344748)))) (node (node (node (node (lf 1335435) (lf 102262634922030) (lf 1335435) (lf 1335435)) (node (lf 3288703017) (lf 8191020979543525720078) (lf 3288703017) (lf 3288703017)) (node (lf 1761367) (lf 8191327255104513048646) (lf 1761367) (lf 1761367)) (lf 3162407)) (node (node (lf 7527046280383705464964) (lf 8855274924974350483510) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 66524279136309) (lf 5903651739295679725588) (lf 66524279136309) (lf 66524279136309)) (lf 14899871904) (lf 3440987)) (node (node (lf 5972893717) (lf 954875279242330188) (lf 5972893717) (lf 5972893717)) (node (lf 4094107697) (lf 7674692293861860409366) (lf 4094107697) (lf 4094107697)) (lf 16175177933) (lf 9060679726)) (node (node (lf 55528357437477) (lf 846773493613166640) (lf 55528357437477) (lf 55528357437477)) (node (lf 981896882577490058) (lf 6789194542823244169252) (lf 981896882577490058) (lf 981896882577490058)) (lf 7986798647) (lf 6862999537914772619308))) (node (node (node (lf 319495) (lf 1080989262411497518) (lf 319495) (lf 319495)) (node (lf 12282405043) (lf 6493947546356924235790) (lf 12282405043) (lf 12282405043)) (lf 9076798001593970114710) (lf 3473717)) (node (node (lf 9731956877) (lf 9372026953419035902006) (lf 9731956877) (lf 9731956877)) (node (lf 94905178124557991190806554) (lf 7674674278363839266836) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 9003074083391570215076) (lf 3539303)) (node (node (lf 50031738707979) (lf 1144026463994839116) (lf 50031738707979) (lf 50031738707979)) (node (lf 14161633475) (lf 7231844337501482516506) (lf 14161633475) (lf 14161633475)) (lf 17114734831) (lf 100064618807350)) (node (node (lf 819747502366670982) (lf 5903597691702104670220) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 52232238784583) (lf 8191147093527231856678) (lf 52232238784583) (lf 52232238784583)) (lf 1007675) (lf 837764096744439852))) (node (node (node (lf 1253511) (lf 7822338320538517733428) (lf 1253511) (lf 1253511)) (node (lf 101716973625493) (lf 8191075022739054264334) (lf 101716973625493) (lf 101716973625493)) (lf 104576584816600607743361050) (lf 3195205)) (node (node (lf 10403094675) (lf 8412670162993851039802) (lf 10403094675) (lf 10403094675)) (node (lf 12685107373) (lf 8191048005539336503318) (lf 12685107373) (lf 12685107373)) (lf 62129454227529) (lf 3473779)) (node (node (lf 103364831690900) (lf 8855419056655101018196) (lf 103364831690900) (lf 103364831690900)) (node (lf 98531217821732469624815622) (lf 738678305993293856) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 974947) (lf 1144026464464650316)) (node (node (lf 11342766245) (lf 6051252709085342334988) (lf 11342766245) (lf 11342766245)) (node (lf 5839167571) (lf 936845485690978352) (lf 5839167571) (lf 5839167571)) (lf 3162371) (lf 9371900847131911159852))) (node (node (node (lf 2885787659) (lf 8855401024664405458996) (lf 2885787659) (lf 2885787659)) (node (lf 105015777091751) (lf 7674692289463813898254) (lf 105015777091751) (lf 105015777091751)) (lf 69825364418639) (lf 3342673)) (node (node (lf 1237015) (lf 1026922977675739194) (lf 1237015) (lf 1237015)) (node (lf 4228341815) (lf 6789149499130388987926) (lf 4228341815) (lf 4228341815)) (lf 1941731) (lf 981879285692973100)) (node (node (lf 4228079631) (lf 1144034160576233562) (lf 4228079631) (lf 4228079631)) (node (lf 7047159881) (lf 8191183119025716002848) (lf 7047159881) (lf 7047159881)) (lf 8121131109) (lf 1080989263955099748)) (node (node (lf 26941055082509) (lf 7674674273965792755724) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995510293) (lf 936849883737489464) (lf 51132995510293) (lf 51132995510293)) (lf 3244301) (lf 1080958476622889004)))) (node (node (node (node (lf 1597603) (lf 1080976068271767598) (lf 1597603) (lf 1597603)) (node (lf 132503030833321) (lf 6124994650483552600078) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511432038939215151174) (lf 114356189364304) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326247)) (node (node (lf 9597698182) (lf 8855355989767643299894) (lf 9597698182) (lf 9597698182)) (node (lf 8120639541) (lf 720657310414012436) (lf 8120639541) (lf 8120639541)) (lf 811075) (lf 3277149)) (node (node (lf 10268893333) (lf 8486466156383682871372) (lf 10268893333) (lf 10268893333)) (node (lf 499745) (lf 855766398747000854) (lf 499745) (lf 499745)) (lf 1941677) (lf 954862085975212084)) (node (node (lf 95119098552483) (lf 855785090914435128) (lf 95119098552483) (lf 95119098552483)) (node (lf 51132727140365) (lf 792723700545093668) (lf 51132727140365) (lf 51132727140365)) (lf 17114783927) (lf 8855247897879028072492))) (node (node (node (lf 1368199) (lf 819754093462863924) (lf 1368199) (lf 1368199)) (node (lf 12550824099) (lf 7674539167076483022862) (lf 12550824099) (lf 12550824099)) (lf 12691900403601495359512) (lf 3473719)) (node (node (lf 10805715085) (lf 8412634134196832010298) (lf 10805715085) (lf 10805715085)) (node (lf 855787295844221082) (lf 855765299235373076) (lf 855787295844221082) (lf 855787295844221082)) (lf 108203214782563847118798918) (lf 3309929)) (node (node (lf 981886983751221386) (lf 1026938369496236110) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 55531042086981) (lf 720660608948895770) (lf 55531042086981) (lf 55531042086981)) (lf 7584161873) (lf 954865384644313146)) (node (node (lf 1035927981061849222) (lf 639588119074684940) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100949364644899552838074382) (lf 846767996390572070) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1933500) (lf 8855355984270085161004))) (node (node (node (lf 1253509) (lf 9371864822732938641460) (lf 1253509) (lf 1253509)) (node (lf 1499191) (lf 738668411193950222) (lf 1499191) (lf 1499191)) (lf 122060489179290) (lf 3162439)) (node (node (lf 12013723795) (lf 8043744288718243676218) (lf 12013723795) (lf 12013723795)) (node (lf 1548461) (lf 7010483406417541988374) (lf 1548461) (lf 1548461)) (lf 108807751456828358694338600) (lf 3449251)) (node (node (lf 2214813719) (lf 9371972926716181774420) (lf 2214813719) (lf 2214813719)) (node (lf 1035945575462789254) (lf 6936768493214165762080) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 811059) (lf 131950455947342)) (node (node (lf 12416524453) (lf 7674566187574735667212) (lf 12416524453) (lf 12416524453)) (node (lf 14430150867) (lf 7674692312553558081592) (lf 14430150867) (lf 14430150867)) (lf 3482023) (lf 963864886311043116))) (node (node (node (lf 11476770955) (lf 8855419039062914973748) (lf 11476770955) (lf 11476770955)) (node (lf 105015642841255) (lf 8191210130727875624974) (lf 105015642841255) (lf 105015642841255)) (lf 14967070935) (lf 3490133)) (node (node (lf 819738705199775878) (lf 9371981919621785370682) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8523341871) (lf 6789194535126662774806) (lf 8523341871) (lf 8523341871)) (lf 1958091) (lf 1080958477629521964)) (node (node (lf 10551960982613844508686) (lf 9372026978707803340900) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 14027399365) (lf 855771896305139744) (lf 14027399365) (lf 14027399365)) (lf 7852564533) (lf 131950321795184)) (node (node (lf 103915728511147) (lf 8191210129628363997196) (lf 103915728511147) (lf 103915728511147)) (node (lf 119311307530437) (lf 8191327247407931654200) (lf 119311307530437) (lf 119311307530437)) (lf 3293461) (lf 981883680853491758))))))
set_option maxRecDepth 524288 in
private def p16884 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x30860208c48899700f463841b9807e06e20dfc03f037d0d86020836086bb01041ae435b80820d6a1afc04106bd129e0208c20837b00fc0de4195894e065204fc03b013d132625284ca820300f40804103807a040a083c03d020d041601e8104813b00ec04e409b8076026a04bc02b012d03d601680f481ff00f407f44c7894a1322262c4a5098d12de25284c4834700bc0d141a9805e06a20d3c02f034d0d260188348868f00c41a3434d80620d321a5c03106950d3e018834e8947128c25b4085807602120d2c02f0349175e2eb800698af315c64bcc970a7e2d8c5338161168d325e5a48b6902c229aa62bcc3d0a821514542816116a52dae08b8c5696bf325c5b5832316bd325e1928327178532560ae815700fa025a042c0bd01090cce199835c810b021404d4b3f8a2206640fc4b37864a2d920d2c05900220692570c03d007e0a4a526ca4d15c205c459b4643967e2ba40b88a54898312742968597035a13022f2c5e50c85318e631820a992718dc313c6cf0c4d30b60f38c2c83ff07fc2824c91860231aa336c6cf0cd932260cc8c88991f08cc12842f58b6e079c17a82ae991b0944354c6a90d9e18da645c1e50596177a644c57f0936144410981e3059e12bc0fc8c878d4e1b7c3124c5d84263172642c62f0c9131f6018802b18f930de61b856298cb14b42cb81ad18ca083a626cc4d00a531f61e683b498d714dc2e54c678a6a131a62ec1e30415316e36786a88bd71b742f580528ce70f1c3398052908f048c03746038dc2180a095c12b108d1b4e37286d30ac5315e01483f518ae03bc62cc68b0bf71b8c2fd4c5786de1102626c5f50bd118f636f863c985315fc36ac6df0daa158a25fc595083e316c25f46718ce217d637185f4911b04b4423c0c500dd200e063806e8ce717ac36e86728c271b7430946c787a601ba358c12f00dd1a0e1e685488cdf0acc2ac8458882b0a4c14580dd02460402207c40f0ad21052326c335065a10322acc64d0ca61a7222ac59b0a72172a17fc4fb08aa214417f85591101162e36f868285ff115442882ff112a120463e452587c2116a291c6a30cdd115628f87a103ca146c443849b0a3a217428a88910b6e141c27a84550a4a22542e4858b0b36167c44688470a4630a4440838709e61b1c36f86b118d606b44014c298a4a225427a8455184717242b684f908b51b16064806e8a4b145462644558a3e1e840f2851b110e126c28e885d0a2a22442db850708d2115444086c5112a149423f887910ca0bec2c9838518521712362c6c508ab147c3d081e50a36221c24d851d10ba145444885b70a0e0e1c22a846510e231dc1638c2309e61b2c2ee86c98ca6193222ac51d10ba0e1c234851f0f42079428d88870936145444885b70a0e308c27986c90d9e1a6409984549847149c43246c589022202359c63f0cd31b3c35945df8b6e0b8c62b45dd85ce309a2acc51b110e147c3d085151122147442e8865071216d462c82d918ee319c438866918ba18c2261c49d098514c605d809a88a70d4c25f443585b216fa17fc2ff10050cde0f082aa85ff0b642f684350bda04c429885b318b2308c17f85dd0d2a1b142298337184a0f6443842ff984617b409882ff0a6216cc62c86e90b8a156422986990bbe1b2419b85be984716fc28e885d08ca31dc43845ed8b7e16f427d856b05850cde283851d0a3e146c42e87a1110e0e1c0f1849b09e509061f08460847f07b41618571047e090419b41ef8bda014a0f6c50303da07bc6114c8387b610822f2c5e50c4131f616c8c7c99031b242794c7f8a6e172263ec5bf0b7a13d428a8565112217242e9889498f716f463cc56908b51a4e373869298ef16142de4c7585b230ca638c0dd020d0f962c2841084530f8c1f28020844b08a4032822498b3316443c847910c931662348c5911020f9c6388c7389fe116a638cc53112a167423485c8886b04f4440442f886a15b42174c6f8b3a1722361c5e50d8613ca34dc1d9044517862f0869a98db1b9434a4337872a0e4c0104087810e0cdc072802098d713342604c698d9e19a2633cc3310ba0e141e1850d0b7a15ac2c282c310e204f419f888108ca0e8a318c3d908ca114225ac4a30b06146c25a45e38bc618c218bc31704d931962608c638c5a318636f86b098bf079c10542a5854a13ca261c35309853176367869898b71acc367868498b311cc4324c57846a0aba62ac12501fd314e23e886498a316142dc46678d261b9c3334c4f8a8a14fc5ee4c4d8ba62242317c6cf0c5d312e06a80f4836f00fc0db45ed8d9a17b2624c32d06b90ea601880810752025a06dc3e708b9036606d80d90ae5311e11c82bc988b03fc2d28100988700b4093806e9713310c5c4836d1719310e1ba8371170931060f58504987f00fc0ed806e987b15042a28b8c987712942cd85728c231b8c30841bb83ae00fc0c881ba8cbf1b8432f417f85f202640bf4c398a36160c2dd4c378daa1b7c3234c2b8dce190a33cc49b0afe144461544b38d260f6419f85e50cf20fe2160c4a309650afe15f82c10ad6170627d85c0986b0e3c2304c338a3a16fa618c133056d30be37486458dca1912616c233055d30ae0cc84b0985313cc37482a58dca1b12151c2a500d20a8a613c5b502660aca612c5850b8115c623085710585308e23083e907d60082610c33306c1) (q (ReplayFast.packedGroup 6 0xefa60bc099070a0844609c5e309e51b0604c86c0971f0e244684b7181f2108621d842096b7047c07f46b38d6609b2540c389070e242a4a9c0990a660832459c0f9190522c61ed83d912a50ef61c480990a660ef2456c235056122ae09281048ac718e42b141bd83b606f22c4c58901e61042453c4f108b1228e1ef841084bb08e412e489f85aa2dc244bc12101fd1e9e1eb87a6908b147c16f85ba85670b2c0f282b2857f0b6415f46dd83d6311a231c38f08b508be231822f0d9e1b72292c52509f23142198c331068d1b3e2cd85390b911a1e2c086d48c9b316c256457586a212da117c22f0db908fe09e823e845f12041174335865a0d6a117c8a308d222b45ad88ab045e22d42c7857507b616d42c385850d0e160c42288a70d2e22c421d86cf09361b541198896845f22d42318b5b090e14e42cd88ab115a11a465688b1045e0cd45ee889f083e229c2de84b706f60de424c814f081d107e2bb83db08761b3219ac5390b360df425b422f916a22c42bb849b1156163c1ed88a30b6a11a420f880706b60cd461d822f0daa1a5c655864d114d107e45588b50b1e11a421c85b90a3622c424d8577100e0d441ad841f066a1a0461d822f0da5201e29c859b096d1ad609982b08d0f32ac640460387be1032231c6870d6a180c03588a3100e11e423e88ab116e0f9c2228c6f0b3a13fc23148079166228c35a8603182622ac1a988b51146019c403809d01322a041be8b8e9827304c45a4687915a22cc4518473116a305c34388aa982f228c45a84731827180c22288a30d6a019c403809d01322e3e54385ab1515118e21886e508c50d061a0864f00a51a1e1a9852b0b2a1274291868708a51e9e21d841e8d9f30cc61c889f11621b3619f87a68c071b3435a88b30c0622ac36788b30d9a1ad430188ab116a22cc451835f06a6306c2d584cf182e22c40978ca08dcf026454046038c062e3c37388b6971f30646374603916a180c45a8c6f0b3a13d42e68c51171e229c6198c39113e22c41a784cf067e304a5c7c2a305a60c0a5b8c1eb05851ad64598b5b11561b742ca8469093a120445688a30a560d4c2918453116a1a1e26786d71161148e1c483db0d5e1ad463685230d0e11641df817108452d6e24186dc813f020c04f44bd96b612f45c74b0b899e1b7e28786de8f4f11943d386308dc31ba436ccc6d0c611b3636c86cd0dc2228a366c6cd0db222d403188a318ca201a36cc6cd116a228c657835f0c0622cc45583530a56163423484810db222b42d585ad07b60e2420f8bf10d0a04b4092866d16e22c2c0b383be995f120c301c5d1116d03ee07d86030bb5319604e809918c932b628d85b899570e241ec863108b2227c0998897186532a60418530994f020c04d4ca588b6328e27c85b89943326c226489785b2225a64fc4ad193b0fe433f86aa8dc311cc23c847d115a22ac45b8c6f09fe1b8264dc51b18a132062c288a698cb29cc2d68a8a986302f404e4c2d8cda1a625eec51d0b711b3636686dd0b3a2f7423485c9183313fc45184730dc222b25eec6cd0dba201c45986d711622f7445a84cf0906228c04c86d115152fd60ee81a897bb1b3436e86d7116222cc24188b5099e300c1918bdc8daf146c36b49b387b211461c484508f4f0fe433d86968dcf11f445146e581ba03fa371c47f0dc30f9c22d46df867e12b236ec8b70ba222d236dc1e7056d1b6645588b309020d7c45188ad06a60f6c5fa85af097d1b4605d809c8d9b22d445988070a5a1b44283851b0a3a147c458889f0f4e133c0f188ab116612741af88a306a6114c1c289b30d991b4645a88b30da2133c45886d78b0616e2368c35f114622cc4558353116a3144453844d08763062367c47911451b3615286ae8d97175c2ed4631870e18c2337c5b70cdd12fe24e84be882b2b8420a46c1893a3192229c59508a51af62db8c308d4716dc616412b83c204aa318c5b50c610ace2db82b2895b126c25640ed804a03b20cec0270339066e013819a868700a41a1434180520d021a2c0290689023e011808e8117008c045408d8046023207dc03501f506be01b81ae81e3009407841b1806e06c2077c02501dd0d5e01c835686ab00e41aa435980720d62311c6e50c4517c637385f08bdf1b9c2f745f98d9a17e233ac6cd0d7919663668674800f1b7400346538dba196230dc6dd0c35190632986408c73194c31c46298ca618a2304c6530c111a1e35186868cff1a8c33f466b8d4619aa303c6a30c0d1a9e3678c80831f1b7c0c746358dbe18d233dc6df0cf5197636f86a68c9f193c32e46bf8c9e1b02348c64f0d2119de32786768ccb193c33246a18d421afa30ec6a10c39185635086148bb31b8c2ec46578dc6195a2ebc6e10bad185e37086168ac71b6c2b1460d8db2158a305c6d70ac517c6368856289e71b2c279418f8c1a063a2f7c60b031d014e2f880528bd317bc02945e78bd2014a2edc5e700a5001e2ed80068bb317640034c998dda171263ec47505f604cc15885610b660acc278855b09d6171437486958dca1a5422c42af8b6e0aba15bc5b7056d0ac62db82b0856b16dc15a45c58b66171222cc5b508b111462da845088af16d422b44af893612ba258c49b09610cce020833298ab00f462a4531807614c2633c4a518cd31c628b8c7c988b00f46224c4b83ae06da624c02d1895) (ReplayFast.packedGroup 6 0x118269ec33f1a7935ce04a82249ae314cc3534d6f9002084c3cf467185de254a1e2c671078935b609e80da81db03440764d59826635622acc13316ee156465a4d6b8b6e08d46458599186d14f619f857d09360e1c232850b18b631a435386df0a7a0e8a675cceb196118361fc867f0c19323e28982c90af2066419f8c8f0d5212c2658c465196135a60f282c903f2324c6474d678592323a6b2c9f7073627d26b1c4ed0da926864d08c369ac30adc5bb41a1847606826a8c5390b36131215bc5b70d2e1a7436a86c909de0ada5cac381068d2dde2328d50956b04cc337452386a6148c229463f96ee2ad431f41e9972a29640be8aec834307a40d04d4587b204cc23283871a8a309a210c58f08410f2e1e5834a9abf007409f49fb97ee0e744fd4ce788ca339a6aec0c10445356e2d08c66972301a4031822296ef18fc1f983f717d52ae652a8ae902fa2e42539ca7316ed2ad655a83f115712dde5bb8add02fa2922539ca73162605bc5114aa1951e2a840be8a108dbb0b4436e4d5987b211cc6abc38908b1355623986309aa718ec1374ce78afa0cfc6738d5187b20e1c22b4ce799de12c21d6c4f5069b13fc1d6432f865e0d325ffc1e105512fc61c0834a8b8317041614b0f825203d255dc125020110765ff8b0f083a2fc231fcbfd15760fd45f6420b84da082c317863e98c714b410a8c62915b14cc10981e318250fae11a813307b60fa661b88ac82730e4c09c845d08be0fac1ca802087270fa41c9845a913f010440341a18342065211cc239113d304e1c48c1312a5318e0d68c6319cd34362db8d0c9a9f0b240cc8c171a0e323a6a6c2c90a1235242f28c169a970b3c10981e3167d0af665085010579130626784c09a9306640f28cf688c70f9c2314c7b8b7e13e463d4cf199e207ea363c3d10d8d339e26684c0982f08cc1668ce6895f15fc324864718b618d425785ad04a109562998c16824f049c12a452388e6148a5b8c59916e133760868cdc9973166465c46cd8afa1b326a3c5151a41200e01e88029a2f045468b408f8152023a077c11301dd063e250818e8bdf12842f74d43824a350a640c2dd1901334608f8cd099cb142467244538a56114a648c59f19210dee28e8c2486670dec1994c4b8322312a610c379184129ce0b3816b14e50af618082bc9a8b192c2f08456991f15ec6474c59822e31621dec4730779348616f85be896f348425b46b183c21ac26a1c42d0205102e1c1844c8807100c20585729a8301b403382229a7f02f46534cc181a2045c66048038242200a69ec38507450d761bd835c9a77145462845558aae15542794d3998b612c269bc3e7090a116a25fc353099e12fa68ec36d06560edc68e4cd38216334a68fc68d087d03962fa8d1e81c703940714d35873e34ce03980a301190d561db83549a6300a41b681ee9a5f0df40374d2d8cca014a695c5ab087d34a606e81529a4f005404d46a386ae1a8c1a24d25825e0aa2691c417020934861968379068d347e03a808c86ab0d9c1aa435b86fa0d6a68ec41d06a9334606a81008017002c007806e80130024006806e84b30e84046425581ea095412c85728103044c668407f80fe02042824d1b8852346267ec1d719f9333e0128cce811f01cc1ce808e9a33049465746a38cae198216dc2c905ca1a8a148c2db05210e9e06183a70102025a68bc0d1049a03b268ac0d1022e0fcc62cc0ef18b210f2689c0dd18a934460e1818b03390cd61bc83349a1f01ec04d4b6b81a22daa686c6a70c920ad2685c06500c60aaa684c06b00da0aaa683cc2b0c65341609782aa993f143c19f8c9e936b0dfc1a444ad895625721f7c6d507de12b24cdc9b50a8a266a681c1d9037104ee2b385b8827304ec09c80209a030494215810299ff0df42264c49823e312267ec191034533ee2c28bdc99cb15dc6724ced8172329a2b1c33f19d9077e0ef81a885a714541698c808aa306642b1454f8aa213d42a746838a2e1a0a229c49d08a533e6090810081b711fc06d446388fe118a67bc21d03f1323e14f8c8e857b08f415e4cf587460f042a44cf38a6e31ba678c6c30c41158e66482310ac533be62d869899db12b41d18ceb8cd61aaa674c4810b9108de11b857299cf07941574ce589aa12b2070c0e101be15ca671c01719c302e404d43b5824a10ac08043af876a13e41d74cdf804602bc2ed4cdd8156008c01a80cf199f333c2f3489985e20b941758898996701a46594cd999b203ba66dc4f509fe0ec266cc64f0c01335e036822a99ab167c2e642918a3e3202144c2910ade0a221ffc3ff080a15ca663c6690c1502de05b8cc681c7038c2b94cd3819e03ba309c6130bee022a668c0d101dd333e2fd80ee8c1f06bc30b860e8bff18542ff4ccd84ce062c0d74ccb80f602dc04d4cc984620a541284cc780f6025a662c57d0afe15dc4384cc3986e1a8a660c3f301dd138e2f486a109c508360f3820c997f04840824cbd81720272525c171149532ee0e781ee99730f5c5b842c5847a0c041628ca0996f143c60d4cb584660b241584cb380c608aa658c387074932be06e8100995b0a54118826e99570bbc0f1895283d707ac16a82bc8bbb079c2ee4ca18b3e0c042e542c58a020b12641c1990afe12ba2adc55b0b8932062c385ba98cb0be40f386bc988f06641284c1b867e12c260cc3890a66))) (q (q (ReplayFast.packedGroup 6 0x24ac3e185b507b20b3c2a84c1b8c16214c63a885e83db07b4161445187b611ac2284b7185ba31da559c0cf199d26861c386a6933f12d467e84c492e315f460d488f8b26370a36fc57d196d16ee2be86de8ae3144464142c385b204f4161856b0b7615c2305c26d0ba2223c28a8c51190221cc171845b0dae182c3eb49698a22320c0cc8c8c92cb157468646e18a2e152a36ac2df0a3e3092305cd4f12bd177e24085df0b7231e42b284ff19d1177e24084f51845146e27a8c6e8983120c63742ad8c1a1b841ec84651872182c2ea897e84ab079c12a426f88fe125a136c4c108b6369413686d7055a097c1378d530a2a367c2df8565058e31fc635846905c2146c4b2426f89020c0c2b2856d194909b62e8888f0a2a320414c825f054609b42bc82ad0dae116c2df8c35058e25c418282f7133e268413783d712d21f84647887a84df0bdc2e88591046a16dc6c586d50c76191c13785df01f207943f049a197ce0fb437180db065e05245f083f7156525c64418971191e1fa2447c5d11b4a0fa436b845b0baa223a306c5d512e9182e2bc860a89832dc430685790b22367c2b284c118fd18361ec826d0af2164411a85b704be369436b845b054630d423289a10c17126c306833f0a1e182a4d0c5d10b2208d42db87f1053226846454c358ba2217c4988d850f852dc613685790ba2164411a82ad04be0bdc0998db91ac21b845b885d512411b862ea893488b7147c69043e98baa224a136c26d07d20fb46e986e084db30d461986d705be0fa41368245055a097c22d8d5385ee17546da46e19866351c65c81510dc130d61f485790b220ab412f8bdd0aca13041814b0994da2db40b38b0887d3147461986d70b720b7c2b485d507d209b417b85d1111e32e40a58c3512e2353c3f443e984be0ab4182826d048a0a8c1ec82970af2164411a85b718660b1c17b8133133e0fa265cc3cd19b61a0a447c5d112fe36143fc488b8a82265a370c3cd09321b8422683cd1722153a43ac38f0a3a31e2276c6970d3a1b5436484ef05690fbe1c0844c84db09b46c885790b2208d4156825f08b62dc41f7887518660a6417183d701f20b1c6c58d52898311a427643ef84be0ab41368b711b2215e42c88db9111509b66c8825f054613042bc85d10b2208d42db82ad060a30cc36b82f7053217544cf82df1112224c3d18511191619243238c5b0c7a1b541f7826d07ae133c0d5888f10f5146e17b85790b2232e222dc38f0902146c22d4b718906167418144c19ab613041eb85790b2208d4156825f18662f741638565060611a417b8d9d16e1356e6c884c107ae15e42e88c330dae0b7c4448d6b0f4513066c884c11117174443d85790b222f742b285d510ee14dc63f8ce908d213b443a44c19ab630cc36b82c705be167411a8dd309061b3c2e682e109821abc32282af05ea3722260c5d5110a2004260888a9ab70ab412f82a305320b8c1828be68a3715b4181c3030b9901ae0358dd68947146c251488f9ab6223a6ecc5e5055d16ee27c85ba9baf018c1ea4dd596fa059c53d42f5846a0bd26e9c48319e5259628a8c810dae16e46a3856518fe120c43a87d91a9e25926e8c1e7055d36d64b687e51b6a21fa6e7c2c904a10cb619683489b9b104420984490691372e27f83b29b6b15dc11a82970332305c1668db50c8d37260f2878a98430e0420946e18a2e0f341c0834d869a1a0a2e2c6e10b8913a61ef84430b1111b636486ed0c9617841ed846d0b8a13a422c45a188621684610464d88861252305c60b0b5619326e3c52f08e217126e2c45d08be15a46514dc38a5e11dc2e24dc19b7e04bc24a4dbf892a102c24b460d89360cfc3064dbd81220e441d84dbb8b4210c2459c11f02051b6604c8c188d0322cc23786d90d0131e663c85b89167164421d846f116536ce0078db287df126c1f74db988de13b26dbc56908c313e42304db58c6a09426d9c05701e9310e0f08c429b63159463542c18a2a160c1604b0b826230d235ec579161513b617b82350b6e0f640998db108b213c42768c370d7936c617b823502660ada6d7cc87167d341e11981e503320ad468382529b370b646cd44af84660b3460b8199095d36b628a8c809b57161c2de4da98a2a16fa6d3cc2b0d4936962c382dd0b79368e09985b718ca0adc3238d6308b135c61c48d7080fb055c0ae807d027d368609e8238890b0c0c2424d9f8a2a16e265cc23519720f5c6cecd8b0d0135e63228d790549366e2de85690ad6366a338c62f0ce134de69b84ff1b19366e09e82c30a061182655cc2b182d12de1098caa858314d425b82c08ab30b9c2ac4cf58a1e0cfc1c385370a2a31fc23486310d3231a467a49b388e226ca6c5c5b70c8a362a2d1c5a318cd36666a7851103320c4c6b44d978c8e32d26cac569086d12162ce84850b99335e0338cd69ad7126c6b54d9385ca353a6c8c51d19010ca60af83289b1f07946c441ed827a07b26c6c48518dd362e6bc86d296ff29f458f816716fd36261c4813305ce11cc3374d8786fe0d3a0f5c23d060207aa6c2c2e31a9d360e1c0834e9a8b079416582e71a8935861ec8d60894700c401784a29b0308945e146cd87b21b32210c3d7084135fe1e68517071e0ec26bec49d0a560e243534d7b82460cda1e5c3cb076535e6277855f055d07ee04481fa9aef0dd42f54d758ad2) (ReplayFast.packedGroup 6 0x8c05785e88ac70db41ba8c0a895f009401189c08947257c1078828879715fc16681e50ac625a418584788787009c65d4391805600f442341f780320e441e58dbc80c305b40bd8ada80bf15fc623405d835a130a017c3c30ead00b628a85370a9500ae251805f005e01846d2845b05560174015870f0e2a1c1c377829f0a220b3c0cc8ba3172e0b6418984af0e1100ae22d805d00c2017c6d282ab094600b401587790e4a1be414f821303ee2aac5e485d507ee1dd469d8764805736942ff872b00561754393402b9b4a00ac39785df0e46367c69d8c710aca1c7c3a2871a8bff116c02e806100be369415585ff0e021bcc2ea86fc8de7116c01587030bbe1bdc6cf8d3b18e2159437a86f30e8b119467a45ff805e084c1678199041e32245cc8b9705b216b43a4402b8ba2128c2ff8da508b6017438a872b0ef21c041098199005517fe2e885d303da31c43a840318a2217fa015c02f00622e7401589e507422e7a3a1c39f179d1cfe1fb8b9e89ef00d427b473d8ba607b20fbc02b005e00c45d289f503ee2f1a39dc33f03322ec207dc03501f51b9e24d8c288d5f05e40b88aea8ce3295c0ba8a1a882715942b684128c9b2cd45258ade8c8b073c1b88cdc8c2b0a7c31f45ff89361b0c2f2c621167d173e2be8c9e8ac715c41668dae8a4b0cfc33c44a38b06128a280c7610ba21d8a1e2cd3307720f1205ec0bd07a90cb61bc832c852f17fc68b418b989210042048572809b143c2b1404b83160134025861d0c2a1a840d78d11052e137a001c5f50bf6000c04640e581ca179a27dc53f133513de0858ab289e3048465744eb9a460d5a274c0370392179a263c80b05ee2062236c97f08da224a253c8a1123224dc13688c488f315c46d38c1680bb018402e8222827713dc09d446d83321fe2235c1e504660c841868dd9167d03be119857f03ca066459f8c9304a1000e00180ee87cb0f7c22183e488bb13ec280854a862f2d5c5b281f713c1076e39e81db08ba10dc23583170e8511ae0ed845d086e2f74221873f08e611aa21bc5650ad210da235c73b08721b3436b874488bb076c02b805b0e821134235852508ba1d0a235c47708d61d342ef874288bf367c1ea41db88be1d0c240847f0e9a11b43a58d3b03b511b602b805b0899117e39e84690e96117424185d10e9911763a58057008200fc02d84390e820f6c22686d718a21d1427a84bf098e0e920edc5cf0e8d06de0ed81b6886f00f4020843686c31d7c3ae8020862f328c37142f581aa2d6a171c0411a5d08d6299823505c616640d684c30d5e1adc32285e30c820bd418b8c5e85af048c657420f85b617946a541ed83da0d844808da511221a6431382d908b630e441e87f71a9625f20f6c36112020b5c4b081ed12e6083c23a863118ea24ca1b0cda51122083c17981ed12e60b5c4b083d908ea04cc65a86490c961b242f0845909e213941b042d7841e07b44b9845d11220fa4480813305f613a44b5859308da0acc16b445d841e0fa448082fb0daa1fdc0f28c170c921b241b0850718a10d86376883d041e0bec0f689730b6a22b44a742d78daa1fda107c83d06c224044a7853305ad060613883210301082610784eb04110d864c281ed12e60b9c41e894f08e605fc0c2831b07b20f6c4b0896b0906193218dc2e708e605fc1c481e70266362422c831b0ce21a6216bc83d0dae25f463a893306c20b5c3fb43618a1e07b44b98387093616d40f184f30c52352c6d2889085af147c16b85be83db0d844c2845d129e11fc4b587810efe07b448082fb1b4a224447e845b0fed11761b089850a4a1b5c6e2887512c225f409889330a1e116c09e8da50fee2404448819905f623ac65a436186c2253c27f848119d234dc367856d0b3e25ac4c184a708ba22d41a984cb08f203e4593436189020e4c371845f12d61b3c4a7898306c20d4c41e894f013e11e437345cd8906173247fc3db1aad130e2ca84c291fb305c617888e8d0f0f6434348fb83ce254c6428c268aab15546e348ad9b8e155c6b844c38a56130a3d3ca5302f62b9a25fc52b097d156e2db855a8db70bbc45644cf899e114a302c3db026611622adc47302660e242ad86490d3231942b0845882ff04cc1c4817f0c0a31b432284590ac21b6a375c58f0f4d07e60fe80ad03f11a9e31886cd0d3216ac62d85ba8aeb14d42ba41f589e207d22adc1e71ae10ade15b845887fb0f6419f846507f90abe2d9852f070a1a9c32486eb0ab60aba479c33f19d61b7a291c5950a451d5e3ab8d5491d7369c4b848e381920f5246cc0951971230629b8ce88eb715a42b2848118e633a23abcc2d0779164649d893d09aa24e21d2c6d711e61d6c3ab88d90b2223ec47e85d111fe177c29b8dd311d6238c20f8683118107d60fa83a4919f18c467786de8eb71d6c47f847d119d1d6e2ef875b11d524ae062822c8eb711cc46747579a7623ec2c8c5d511f90fa616c8c768587030411642ad8b760cfc675423f855a08fc30582d910a50ab611f860b0baa08c4163857905320b6416f89030f721b5c47c8969099e066447f8cc90a6a18dc3418c5b0dbe231211fc23f0b7e14541f4423f847e08c43058591055a16fc27d8515058615462ea8902855b0ab42df85150c190ab61cc85b50b7e1454156423f8af2182c2c88c1b186630e446287570eb624c411f845b0936)) (q (ReplayFast.packedGroup 6 0x13da257c4af1539136e01280270046270a15dc0191abd09fe15d85728487354461d8193832609fc12144d394b2134c57644d7965605a460444d382f62e0a134c3670ac5099e26b84db09a625ea131c829150909861308be51636099c5e0426184c62c341308afa84c7098c1348bba8c9b1ecc3264983803604fa4b8c10d02322c3249dc035127525ae51d8167159d24060b78a188f4b00d44b5464d8c9a1e9451a817b159109ce13982a28683044c4804005805217ac2fb83a104b200141a04645961a2adc5fd8be9174e19144fb44f7971213dc572496b807200dc57c493b806e00cc50f44e9807e076403740038166009458a89cf15ee2c44274839f000507360e68abd039e2a9a0e6c1cd03aa2aa2257c96b153e12bc5088a8f13822a6449d8aa292d702a40598a10808b01141ba8971049a0f0e58a816714e901164b5804513060f0c58a81cf15dd0f0e66985fd02ce29d41e18a5a930707340ea897195ea059c52f496b804a13dc4b5824d1622288c4e78d35006631324b5c4f7004a273450e8af1073e00cc00185e68fb70f0449c87db19a617f42fc897112d62dd44ed8d35149125c65c98a591a6a278a3edc3c112721f6c50d42018402089245ac971116925f608a811302162b721b6c36d068902ee01d80ba92e7002404b497192e205840af8a0c92e32a3c0b88a108f671e943d9816d02d22862051c0a3015e299a4b5c37503aa13da4b4c17116052586533853f14d5257e4f9853f13dd253e4a780ab016627ba4a7c9d9015e2d8a49cc94f12c2257a499c93912651bf637e8a5092c302bc05489b692bf277c0518a50929f02ac05980a513791f6e019802513962bb45748add1a6a04543ed46fd8dfa2dea49dcd3506ea00d408781d5189924e60b3816b14d124ce510816f1609240608c810d152123f65b1853f16d120f6558853f155d1fbe41e87ef141923ee5238adb02fa2d9a030c06102ce2c021f5c59907d523ce10e82150f1923ae10a879291bb2a4454c8167142522d65078a9702ce2a32456ca3f114f059c56948a1806628a2448c015012d22365a18aed02e2296243ac16f02ce2cc2423c16f02ce2a5241ec16702da2a4a414c16702da2c8a378c21d042a1bc23f8c0dd02051fbe0b48a148fdb151450447eb8a8a2b1a3edc7db0bed1f8e3f187eb03a607145de47eb8fc62ed40e48bcc8fc7071c0ea81d117711f6e0ea8d768faf2f2c5fc854318051f4626a84788f8f0e1c55a47b3959a2cd40b38a388f4b1e940bb816302e6286a3d2c64d02c2057c51246af8ce21abc0af8165146119c63d286af0ce11e9651a8ac902fa2d023c7c115199d1b4e0a785bc8d8304cc3498c2b114e309a357c1610d5d1ade51b8b3302ce2b2a354c199167e321c36f463d97562f9c1268abe81ef03dc321815f02ce290a304cb850742277a271cc5109f2090205dc0bb00dd0a2601e803f051112ce2be84b316ed13261ed83d90f9912ae2be85811111128e02f86a90cf1108e21185450a822d4a211cb470a7e2d221dfc8730fae128c46e435195ae059c522427189560dc4271418183021fc42e887ee84130f6c18d41818412120c24087db03021f8a104c7ef04e21ecc10487a504da1f442ea86d284131fbc2cf8c7f041109c613887a505fb0c0466a42718f8e1e3c17587ef05321b3c3f581ad0b1a0bf43f68cf30fb6130c07c82710d6d0bf626886c0841317543f641818f8e1e3c04c853307b60e2423984230d321a5c34e862f0cda18f430483bf06a20d4c3f5859b0a7213240d588290f4a0bf407c859903020822414c539063632843d9442387b61f1c1c4847308b204c409987b3058a1f1c239878f01321e9407c859908460d441a988070fd51b4e69d87ec8c7704ec2b942ed85da08c42da83db01f21b4c31d8cac879708cc1e5480b826217b2401c33f193a1b7a3fbc2330dcd1e0661084108eff3314443858112b91de628a85370a910eae1d583468793151405a83c88eeb0f04248473d804a044c05885da8ac3174439e42b18ac20ac23b2cc510ec713d42e447098a2a15222d1c5350a2a141203fc07f012d06d60da85a288d7076463343118afe066423580ef0e120c4465586328ebb16d44d0475781860f523a8c37f07a901ae03584928d830bb410a86c085c7094c64981fc805700ac1714139805604e2363c02b0d8d1d2601588028d6300ac358474380563252043c02b010d1cbe015888c825700ac0954229805608a2395c02b187d0086015802080df00ac03747278e4e1cac5eb839d17a11cae1d087428e4f27c44f7839b13d9190640e82130f7909c632082708e4b14e40dc46c580560e0c36246878b6a1a1a001c0ab000511ae165846a8e1f0be447d417f85f205fa273c50f1a7907d627381f48a57144438740ef859a03ba27dc3c109f50ff62be83fc8a4714ac29142ad8a1e0ab2391c50f11e51c1e16687068e3f143c67345cd8b3a173212ec58704b9096e2c3825a8acf159c2b485650812049a1f5c5b707d51c6e2da8c128e2b0be46d146db8b6a1b6a387c2c91a911c261198dce8e0f15fc68347038a1a33da29ec5b50a791a161758c6288470f6c2118c190cda1a12380c161145d1bf60b6817b15c91be62b2856908651bde4f08b8b073a2e1a37ac9d3073e2c92379c63119de16ea377c4291155039601180e48bff0cac1b283448bd3) (ReplayFast.packedGroup 6 0x27e1c180bc8033028c04f80190a7635ca04fc09f024a028c0568cfb081502b60518003013e049427d810101be22ac2cf85c9075a0e041ff844c8147006429d80a307061d5a051c003092e027c455859f0006172400c84f502a216fa04fc53b013e00646b980a2813f028c04f80030a76018424b40a38006006404f8ccb0105027e00c853b013e028c033845b0585028e00c815118ed027e00c848f0286000c04accbd013d00660018019012a04944558abb0b3e037c2e480a3089a0e040ac40a389fa0ffc0ac4095812a14ec3f88cfb0031025600c80950006125c1e78155194e020a04ac019000602542e4856517b9020e041854110ea07a2030c38311c5006e24b844911c5006629d801b0706006400183d500c605740aa86d70b0a1d9416c856d0e4a373200dc003092e006629d80190fe232f424780030036056c68c80610fae0c744c1401b891e000c36780190fda028c45687eb00ce04b4226838106c633fc0a2842301a2027c67c8cbf0036335413c81b90fc613dc0568999061a05e43c783f7181902b629f8545189e05e4535401998ee14ec00c82df0449006600181450276123c36b8c510b0a13d441485c90ada104c3c083490032062404d809e814702b4051409f884601840728998812b123c66d4083926623ea030c53f0a8a313c583817d14d50016642820c80070014001812900c2035c07a81491b5501860028003029231da00bc39f07362772001c0031996005a022c19312f9005e00280030902005c0a585c70912122c022806700c201f629d87f080c313ec47e80610b0e038c03e83011a4a0972030cd05012901160028003029631da00bc0051a36122c24480170a7603dc13487f100c1005e2258489091600140018d1b029603dc134806116e20cdc00b853f0611000e002809f09120014001848b0dae05741d78481008a0ae415d8cfb17e1011600183af19b6172c2cf8045025e0fbc5b882a2808b001468d848b01ee098c29f8017864a0f0a001c0050496120415d80170dae000c01d8ca70106018c11485851b99000e0028d1b0a761224240848b04960aec36b815d05be0d6c49c88070006019c0318b95045a099c47e87ed040226640b3869f1605000e15d835b114224e46d2815d05be005c0d383ed08961124628834904ce032c19b8d03068212bc00181cd0baa0c9417f80450c89000e25783411272136c0f783250bfa23743228cd30005032e49c80cb11fa1fb400481c10fd608041938cdd1605092e245800502ba0ae416a809f049509a62a2854109ad092e0028d1b091614ec24480f7049608940304263862a0c945f2424b8a8a1504131406181ee01844b042438b8e09fa07bc4d30a7e1bf204ac31f16bd0016002848b0912092c66881290a7603dc0338063089a0e041d780951996089c38040f799a204a429d83ed0892101c1d78ccb012a024c12180f70e0225ac13984e9044e24ec0e081e104d2119a139c53f111909a64a7853f12e1092e1258ccb0912122c002853b012a33ec03382c318ad092e245815484930ebc28e86d707620e341a5419384962aac1248aa482b313d46e54005800a064c031848b02ae05640948da508b6224407a42438c86090c0b088a6848728fc0af8a2a838f071c5df40e581ca25a2100c53f0a8a2f4c5ea83c514d5064e0028c7681cb15040b88b2a81b30f6c38a40058a760804094800501b2335c22640d9800a14ec36a8224800b0804668848b091200140318da5161e349c38040058916122447e8423115a13ec36b820119a20fb4203840908021c043ed815f1996171c3f6826901b215cc6d282d9032609cc12187e30f660d7c13387a501ca001437a47ed92be15043f6469f8a822caa233c0b31a620e6c34f84668fb71f6c47e47eb907a15043f547db8fb6150445948ad915a266a4b5ca4d12d605840af8a268403122c29d89a1040205521e2c39d07892686244848b02aa332c4d088fd084605844cc49a18912122c2a28c968e0326f438048ad8a8a2682380c6430e0222b24dec5450d6d2666533854115091c064cc8700934314fc5ed499b97ae150460f45639766158c562499982c2057c2a28a2a8d6f1adc380c70102c2057c5104701948e05c456d464395ca29440b88b3a81ef268407b87010c8513ee4cd84fb0a8226624dbc315064a2f1247ecc3d11f92616574817b14a922ce4c28b5102be2c8a43ac875136e28ca127c0d51165092e4be824f04962e5a450c035114126de0b58a8a80cf01b44db406380ce018c22649b780d211324d0c0f715a91fc666b8cb308991c961c982ba840704943f8419183221c920ffc20303fd0a9e09782a690530494414498582c605a456c498397b2299c0be8b0290530404455859f01c10d061a0882886bf0df41af48eb852a2292005c21d11d500260058009027d25f65cc8bc3049a2ab24b4cb4712d2299a4bdc21d042a1e2a3ebcb17180e05f453b430d8fae29bc0bc8b4a86130c345f2830917bd158e1268bf689ef00e401b803314c1005e00b8982863300940148023138909a62b184f684cf099c1348c1506ca303a186c30d063230124a7c10d02322c52450c039114120a64be8a8f021e2a623edc7db02c6057c58047db968a05a456547b392e2043408c8aff0a862c522b1c0b1129d13de4a780b5015a277a257c939095e1f6c5c68b7303aa)))) (q (q (q (ReplayFast.packedGroup 6 0x31520d3c95307121a54315400585ca00140d34211985604cc17382b10d8107ae33384e6838b0b242db81e5043a00c20c1c5d302b3056407d85c308bd056615d8da502b2174442e415985e603dc2e885d302b2116c0c18647182e1f020c1c5930dae245c133892e82b334ec0f640f781ee09a449240fb85b236a207bc9090bbe246c1c480f7117a116c3de80fb113a16d440e864102b214cc0f182d310b2082c1678031123e24742cd843e82b324842ea892281f703dc45e85df123616d40f58c91060232843de892108aa148440e8909096e143448f81e30712178c24e84f281ef177c48d874f02b2097c40e890901f603da0acc1591b4a21620acc92305ce09b436a8c9b1a761ef448e87d1124103ee164885905960a443de40f788e60e2429980990bba079c17c81330e1e03dc324864b0cde02c4317866d0c0e0f741088159077a060c0e28367021a03ea21fc535133d096e24e859504b6114a1e2c4d10a450eb644c843e86270f1415c830f06262d7215cc3c516da0c8c5b042418b0a211469d844319362dc42de85b905b213e415c82410bbe04c41d6846708920b9c2b0844b1a9a175417f43ad85ee07b42b0889308da0eb215cc5850b7216f416c82c716e233ec64d88451a76110c15c44498baa174c4c042b98a0e13d415c844908c217542b0898088c31184233c5d50ac22412230c5d505ce0bfc6a685610ff5112622482f703da0b9c2308561112511862e88d4f0ff10bde2b089028573000c0f6844909360bdc117859f0b9617241708469057223b43da88150db6234215cc5b7057211844938945062a20cc43f87e5070a14cc018446195020ae40998c270cde19241ed86270fba21dc6a5882c889325b447a818112ce04cc23782e703ca0f6c337838712590bde001849b0aee112443b887f05ee213a224c5770936000c2308d850006170c22482ed0fb9118647682ed11c90f3e1e7822e88bf158449a444b800609fa224c7e500061fa221fc2f3098d106620d841917e50a2e2b5828a87ff14641ff4363893615fc1764193859a064a18ac8f306c60c52219c5d5122d10c62e888ee882722944a681ad1045103623e890c879311ec1e4416d96aa16bc5a6413b827605b20f4c13b03d108de09d823680ff04ec03f418b8276062a201c13b0805049e09d812681c304ec07043ff827631021f7c13b0a090fae33a8d1e848704ec12143e1916a0fd44b5424984922a821e7c29903d90f2623e8940878b0c9c4db42ed8b320bb206bc38301ad0bde17b83ea878715f440141cd860e07321d8c0c907061ac204ac0950ff5027e04f882105ca23121d7cdb11b3d0eb617381c2875735d42dc438d8aca15b423085b886cb169414743518cee0f220ebc1ed0ba2075a0e3c1d5038d0cb6219832d0819002e00581ec868315942b4843086630cc41a88870837f0d040df88ea86c7084c3f2435f86e610fa1adc97b1add0d4614c884086930f842084341837e2192198c295053e22a2195c1990a2207f2105c5970a5a082a144c05900ae0aac144431f849a272218ec5d1122d0a4e2b0860d12ed0a36149828d1a121caa18ac8f310650b5616a884305322202105c1ad05d608c414a820a85ab0a7c16a430d91da175447743098baa241216ac881052a22ba161c5d312ed0aee2e888c2857307940f3879084ff17543fd42298b260ba4114888e84f3175444a422984521ba2139c471032509b6487826d113909c62db82330b02330a134c5d11245099e1eb822084c716640d682eb0d66130a114c3d704510976119857b0b6e13b212dc3d7198d08a62c0822884970c8c59b41ff89f213fc2a4416d83fe088a0b1c16302da2df20bbc37f066105b60b18b3d02ee294a0b4c1690f4d058e0b18b4f02c229ea0b1c16302da2902124c847142d08ee53f8b2102ce2e020e6c1cd130a2dfa055ca5d15e6059c5ac40a5815602944df42378b0e08da0b4c16902da28b2114c2330592362a110c5b70fed087e16482cb0f45083607a87428403009c01981cf04e107de1f884ac83d3030c03f41c3838632d20ebc1ed1206182c45b412f825e0cda0e6c1cd02d2059c53e41cd963e05b451741c38c8e18d46b341bf85320a7c41f41bd843e088403741b989f213fc2a641a785ca37420c9c52f0a26079460b82af0d92155c64c41918a3616e205ecab9017a2cbc0b38a8883130cac1b2835682ff05fc5278ae302e22ce20bfc17f147a059c568417f82c2057c514417982f219c41a8816b1201028e05183ae812302440fb401b837a006a0bcc1310d5d05be2da8d7c82bb1194259415988e61b62080c1c3199903de239817e81cb0dfc1d540e3894a168a06fc1d70321035e5ee845e819714cc38d40bd82d605bc51740ad8aca3652051c6d7070209246c1407d80fa3074505839d1821027e17882e9101902563dc860b0f51005e00b86f6810735941cf83a117d101f603e8a030736281a03ec39f0742303200bc0170c11006e62581bf0476096a00cc5090a1a0602001c00300fa0062001c53b000600640518cfb0035006600c81290106000c6df80190252020c001840b0282334404a409d8b7a16fc2b287628107000c00c809d19a2332c041809d029a006204ec01919a2101c001809f075e123c1e7809d0105027e29d80030032028c66880ad013e020a056c003092e028e00c84090da5) (ReplayFast.packedGroup 6 0x6e1408486802710cc48a80871036016c4898dd3121e004c45d801b113608d4483401b9ba6243c2cf89071182082402c4013810e24546e9890f00b6244c40d852d1922226c0d682eb00261eec62e862d18c20174483401380b6244c40d8915010e324444d81ad1ba6243c29b83ff00de215c2c382d10dba08e46d0801b099601640d0846f002603e41218afc80df021c48a8dd3121e206c02d891304620a54131890680b7245402d806f010f0c7448c406f9ba6060c48c859b00de0b04488406f830624642cd806f10ae245c44d849b121e15ec46082ed00b101be0c189190b36245c487858f10ae206c64888bb0b6e08cc16d86470dce0f6c460805880b736b448a405980b22562002c385013214cc0f385b70426144c25b80050c56157c152405980b20b7c3e782dd10d6016c46a82e71a9e1b5c4aa405992b2175402c405b81f6255c2ea895880b336a44ab4057824a0102001c003076101560018c42808b000c0de404180061b1201ec003027100ee00186c68043000c35840138006021a008c0030e5d003e001812a801b000c010400980de000e00480110ba21dbc001800d0a2a0152006c05b0006010401e85b902761be2004c00900061234008800d079a1582004c009007600f40bc8003091e0044007847700b6015c02c8da50556004c0228721053e1da2022c00300ae369402c82ab001237142478011001e11dc2978593082e01143b982f30ac2174c2e283cd02b1011601d803d087605b45968171150d003e0228010801b016c004800300ae003c0068da508b603d404b815480b734ec2b08010807f05241a44009801200fa02ac05500b614741ea403f800600fc02a805b092a05146d48c3307a90026008800305e6002409e8da508b6016402b848d0b860154183822305560ae2022c5d10ec1002602b805500b2016c0048003091a015c02a800f05b2369422d8c7518ee083201fc055048204ec06b4013808200f415840118022016402b8da5055601140018055007e00f402d83d519f62f7463a85650ad60a3c09d8013091a0c0a09dc05700b612241bd4013913e116c022805b000601541ea8cfb17ba00fc2b2805900ae3694155803d0ad60a3c09f86d700260d2c00780f518660b1c63a822d0bbe04ea09fc7690baa1d9a09dc05900ae016c02a8009055600fc01d803d0c7e0b540df817f07c21adc1ec826d064212f2022c5df00060154006801300b20f3429b85151b520e5c1f7813b08b900460018057001e004c02c805b00221dac6d286d708b61ccc07a834b0ef606943828199027e01143c482ab0816185209fc70500aa01643c3822d043a2e7439f8aa4808b015c01f803d00b2367c3c482ab0ad60d9411f40118f1234ec2ea87868007098400180110ba617543c440118ac21e1a001c2610022000c0bd84910902120c022889f027e068c09981910e81068e2ea8772832304cc0c8413f800605ec248800d008a003c240813f00b20154211845b044d06461d283c50e9505ee022817b0e8e06440f64003808a000c0f681db02f6064636b8da508b61ddc3948d4f0dfd000e0018483086e0642008c0130022003400783610baa1d82022c2a1113e01143be8713035a227c3be8041007e00ec3af809914c2298c1a983b70eda120c532404580aa0164115828900ae0aa402b80550022004c02c805b05b210d463a8da518ee147c1a381a31b661bc44b980450e4e1c72150c2890e6a175439b42898b3e0c041a0417b85de1c5c17087130e16227c3888041007600f426885cd0e1a0d4c541817b165109861dc83e505e2015c01f803d00b20a2412f851519020a84130829905fd0a26178851519021de41ef82890e6d0bc63bc841d05e2174438b441d85de1c621f2c057007e00f402c87790a2a320415584350b7215942b5828f06090f7e64086d70ba210d43bd873308b61d346a7870487731de4280437b886e11321a0c23d15c108fe11f873885ff010401d8be3077229b2158c2b1162505fe020803b007a05fa14cc299052a0aba04bc0c3012d0abe17f8c5110e20d0442885bf08b60b1c3d081e5055e22041ec8d8910c90abe17f85b9055e1d6c44a42af98a61b5c443837b10ba143c1a0885105f6126c17f85bf08b60b1c3d081e5055e21921bdc37b0682214417d8c3317ba116c16385690f4231f41598b0b11010dee36b888706f6220422d87a10a220d0442881e505fe16fc1638c530d921bb417d849b10ca223c157887908c621721bdc64b0bc20d0442882ff18a221c46ac886486830bfc21a42f7885e0d041ef85a10c050afe2ce87648503326c17b82410b0a0b6415f837b0b8215bc14042f78b0a2f74241841d05ee161412086031936367c0f6848307ca0f7c2c486d30c16126411787510b4a0324685863b05020c4a17bc5851b3e0bda20ec48308d2138c1ef85d50482174c4a8890512ee24dc1c285270daa1624099850b0ff622540f28233059a0b9c4b287c6865b16146cf85608503228c196828105e90cb61ef832c81c3038421688aa8833037444b436781aa040c6a183668277151c09d440184ae33f21eec12919a20bd406a8c49188a109411b43bd880218ea1b3c425024d0b4e17a80d519a209f413a8567084a18ea158c41908390a46182831284db1bec3b88d8f074909a61f9843c84cf208c47f882e81b311bc06c40e181c2)) (q (ReplayFast.packedGroup 6 0x2644086898d0226262c06a8119133a046c4d580510212127c24e849b049e0d9c680841707da101c4d386a31349010e08e80430832263408581411315010e08e8043133a0454087898b05ea2632021c98f0092262c085898d022e26ac08e80430b0e0382021c98f0092262c085898d022e26ac06880470086013c250849f0222261c05f808d0d72185c2eb8079131204e409e8994811b04744d88051009e127424d808c822304744c780491316045c4d589b101a2011c0218051009e128424f849d093601d42ec86bb011b137409f82a68093047402480470086128424f814d135a261c03a82f5131a044406989ab0bae17cc046839f02b3123c4d4413f83c2222a093c4a10936056208ec049009e128424e825f027e26ac08b8111023a262c4c6899d0282035413a827b04fa263c4ca81af0c3217d40934159848a095c0ac4127829a26b44c38075011a09641cc839f134a26a42018177024d04fe12f80470086013c250849f093a04fc4c6810b131605c44ca81af0c3205040b74171827e2634087899d0216262c13b89a3028205cc4c7416f931e034c2ec807502db05344c3415d8282263a0acc19d132504fe12f80470086013c250849f093a05644c4813f019a037406a898f131601e408a85d9133a186413d81af132904fe12f8051009e0424250849f093a33e41da8c45082e10944d3823706ae198c30e81af027d0566028804f0212127c24e80b91a4e33e41da8c45082e10944d3823706ae198c30e813d027f265413d8283133a062c08a898a827b128424e81af04be026c00a8c54827309ec67181b6826f1fbc54d413588ca07ac4d940f985f6064a077c2f9071211cc099855b0aba154c2ab855f056d03a636b888881c71b5c4c0408b8dae23e200fc04d00ee007c1e685170699007e2548077009a04e404580e901260ce41d483cd1866054424c8bf1003e0b1c28b8435011202441ec849b0b6a038c43387a310a60e2428881e5100a14cc1098cf081c730cc163849b01de1fec3dc81f10f2a038c17282710b1a1fd2077c6790d5a18a46a5832b03ca0172075c5110db503a60268cb900ed022e02688d900ef01dc026808b18ea0c22045cc75120501de22d8139009a01dc045821d04fd022e026813908b601dc13c804d0272116c03b827f009a04e422d80771a9a0c3c0774077895212ac1cc88930ff211b43c287830a22001c6b481ec800f0f2c10781e5059208cc1ec849b0b6a085c10d808b0946017c19e833b0c6e18cc0748627185617c4075832b19160ad40ac80f9026a17dc30d8077000d022e10d821707961444185829d182e03a4324833d1a71013622d804c80ef05b42f7404d809a01dc2bf84a9093616d404583bf07b204f43ac87550f862314288819904660b340f2813f026e2cfc0fc81fd03a603a407c808d01d617dc12987070c3618dc319813518b630ac2f884b1182e0cec00385ef04d6081c0b64137859a08cc0cc83d90afe189431a822104a216a449b40e983ca0b3411981990a220f642bf85eb0bb617dc30b815901d205740fe86250c42197431a82211856094415a8c17026e0994107816d0962063c19d85d682db12ec0d8415d81f202320acc1e5059a08cc0cc85110afe1c1c1718137011904fe26c893681f30b3403a838b01f104f6254808b077e0f6403b83870a1e0cfc232813d0332149446783c30d5611a421c866b0eea0e8a09ec08b0f7201dc2548559077d022e045804d05b236a449b84d51269022e22780d7009a01dc04582d91016126c5bb871f02ba1a5c33d83fd048e1a1c2d387fa811701dc0cc85250e3e1c8c3558131011219fc1fe80e705b2056a026c04d0116175449b413b88de1812026c04d0271022e0458139895203b622780af81ae116c1df408b809a01dc49a85151a8e10d43e183cb1189013603b846507b215fc37985cf070e01341e0843908d2124203bc4a910be1cc43968873070e119425583d9027611a403b82ad0b76173c02680af0d4a1aac21c837307821a4c33f8b7707fa04f403a80ed0bfa19642fc81ef011607040f98197035204e46aa83c6827307cc0e0853b0432124c4958ba080ef217c433887300ee1a645bb867d07fa12a4255813d01da1804348833f07b211941fc837708a234aa03bc8730a1e119419f838718b631a436f83a31962073c057813f00ee07d43098138827f21cc19f850f18d20e1c23283a30782126c3ae853d0a421c24449413d87b2119419f83fd022e0fe209dc50f10e6119419f83870e5a1cc431886f30d9a233c34c8697039e0ddc634867b074632c41fe80af022e179c02986110d7e04e429e867302de1a9c2704139831a07d40cd412b8aa2241207dc1e504660cfc29286a909461a941858caa81f30f640f282330e0e0ad4324864b18b6178433c83f708ad03d60d9819481af369406b80f501f615844b140f581ae116c16c8da9057a21bc3e98825044a0a8c19882cf04262f0a06bc45b012f025c36b85d512b9025e02c8da5012d02661d08bee812f1424254849b0a7616d42ea87d5104e21c404b852903c6322431086c30712164204bc8271a9621c2043c5790af615dc436406f9b4a0aba02ec81700de017469d880e80bb017440c88170baa205429b808710221b5c4098d9f0aca1d14341880c810f01742ef881880df175440a405d8ba2205a02dc46b0445) (ReplayFast.packedGroup 6 0x33b44c7401d8012262c1b98d1513590026011804300121a2400e835e80470094011816d131500ae0a18986803b16ac4d8401193520dcc008898b004a010c0158691000600ca008c9a906e600044c6815f02ce263c4c48ca9135a265c0a3898700460e7c1a8802a8007000c4d28001131a105c20d8335134d000e00189ab0936127c00e81088007000c4d4804f000600e44d44003893e126c00e8003131600441b6402982be263a001c01d0052127c24d89b106e20d0c0258991008226740248001131a00d4021849d0936000c4cb81d30162014c35f854109b901060258991093e126c00e89b106e20d0c0948001131a12740ea8321132e011c4d483830192010427481dd132a264c2d6810109be1afc30f404b8936127c00e89b106e20d0c0a6804a809f123c4c8404b935a0e844c340499352011e1cd89ac807300044c6815f02ce009e4c78d3f13110076013801c806f059c4c4401d803a26443278029005700044c680350086057c0b3898f131232a44cb80b100a6074c4d8401d8caa00a400e802b13560fd4004898a8057009c32985f70c9e19540148001131a00d402184a1093e123c4d4802b0142031405c80bf00a6265c4c4898700a207440e5808f00e626544ce899303e6175c20080cf131500ae24789a9025a009c32a865f005200044c6802b134e347424589ae8057193c32d8001131a00d4021849d09360df401581c100a602d44cb84e9004207744d88995133a012c4c9402786e226c200ec64f0c0200044c6801d19a6262a00ec65500520026000898d006a128424f814d0282261c4c7807501a6175a000c04701e6011c0048419131e034400089a50086127465f8417003a19840c489a7085626ac1fa8cd9021d00760048001134a195c08789ab009e00461fb89ac8013264402380091356344c377898f02ca26ba004c04705ea262c00089a500860dbc1fa80490cae193c3458601087a020420b8088800300244d48001132e127424d80110cea26c40e983750a861372008c9b10d1a011c0088cbf082e0bd44c580250002265c00489a9016a010c0e98039135616ac1af40118002265c19389908013011c00489ab0022264420c8c5501c20bd400e840501ca056a008c0091356011c0c28d1318aa038417a801d080a03940a9400986fe00044cb802713220044004812306422672004c04705ea002437280c302a500460e0806900ca009c4c8837f0002265c02384a1093e1b9407f82f5131e0054066898b002200944ce872b136226541bb803701361cf44c480790bad009e1bf8001132e011c02184a1093e04843a48419018e07044c7889705ea0054066898b004a00444ce872b136226541bb80370136262405380790d9500464d8898b131e01c435d85fb198226b2000c00100f626740238011049e262c01389ab00ae080c0e081dd131e02a44c940898996263a013c00100f626740238011049e262c4d683f3008616bc19a89a706d2009c2204011800201ec4ce837f011200444d540898192049402b84e9038207744d88995011a264a03dc1e102210046000837f0022262c20b802702260156021803384d226b2013c68f0d42042a008c4170192010c08f8055001213a44ce89b1038207744ca8993011a26ac2d8837707d601c2000c115133a00440138033082e26444d489ab06e602cc02382f51356010c4c589ad004a0fcc1348c590d161a3400085fb03de0a6c078403380222644019898900f603740b0898e80f7011c08340338066261c03d85308067011c1278011020e022469440278022264408a899d13520e044d881250166011c02184a1093e07541ba80271326077400480bb018226244c380330046337c03980390bae0334081402783aa011c01380390406093c4c7898b01530a5c0864011822a267402380a913560e0400880d51362071c0ee8995132622ac046c027093a126c04680390096198a054c0c5024204544ce89a900860dcc08b84e9001226540e081dd006e26c44c98071004e1afc35080530bd202a44c38d0f1311045e1b98121008e127c24e83791362269c03886b90cbe13aa08ac04702462ffa079c2f51315011e079899500a2011a088c37f01920e42023c04713560444089c3771361044612f84a1093a03cc4ca81af0936187c35f8047135626c42d584de821f0dbc024410d8942126c126819c821701c44d8410986de0d141f889ac80e3127424d85b103aa0ddc26f4049893e126c1fa8344808f011c038899504f60122038c051008f042403880471a32055a084c07104be128424e80f3132a06bc30f8665008e127c20b8429085626bc4d3835506b226a41dd8989199634fc0a9407184be128424e80f3132a06bc30f8665093e01c420b8429085626bc4d3835502b101c612f84a1093a03cc4ca81af0c3200dc023898b004a127c278898f01a21764038807919c22622079c27b050a267418789a281ab076400840398856269c01c8043011a0dac696408d893e127420b842b134e0dac1ab4051839226c2027c49f09360db40ac4047808e0b4c024c99d03aa26c2023c0d504be128424e849b008e31241f68407134a01244ca81af0c32195c2ff83b5134d012614182870315011e07983dc8087128424e804f00862644089811b023204344c589ab133a2634023825f04ea09ec13e818b132a183c09340478086))) (q (q (ReplayFast.packedGroup 6 0x361c1e8847f1b52366c6cf845b1b4a004401b4035860e1932008c6d1172213a418382f30022041401a833080c711fc01f81831a76014422d86d700ee1264033854f00c6088a03bcda91a7614546d28187028a053c0a8848b075613fc19781b900ae0cdc03ac06100e6158c03a839d158609345d84075863e27aa039c07307360e7c4e2824d13d101ce03983a1175a0934560407393aa28144e38a010b5e2daa037cdc5028a31ea035c5610051018604189fb17d901466d285d1055d00fe0288560805301ac03b82c71b8a036c01483991b4a1b5c22d8d9b007e0efc255806f075613fc197807500ae018424d80730f461ee43f087fb05ce0f5c2c782710f2901ce19f839900e61b7c355867f00f601e448280fb055d01ee47380fb10f501e61eb843b175e0fec031848b01ce01fc0aa4073833201cc429407580c2000403c406f80d601dc163838d01b600a46d286d708b6366c01f83bf095613d4283851500c2126c03c806f0f461ee43e587e104660b9c2db80750fea13143ca81ab04a901d6266825a80df087403a806f10a501e63fc890301f6224a03bc5bd1b6e16fa035c02908b636946cd86d7007e04c40358da900c204ac10f807680d700a422d8da51b361b5c01f83bf058e01ac09880770f72214c29286ad0c52352c02e40778dae0efc19f80750f4602543fd82e7038632d43248c5b19ca1af423687f50a2a14d40da85490a962e4401d407581f601ce4338005100901be35481e300b901ae014845b1b361b5c030c1810dae23e44a58005107500a622d8da51b361b5c01488f9111224c41738c330a3a0e3c07183ab0262052c0e18cb9000211b2014c45b1b4a366c36b803f077e00a442f8c330a3a0e3c1d5814b19720004449403f848231dc2c2803f09c500a60308d9b005224dc04f8d4f118900a66cd8c330a3a0e3c1d5814b19720ecc19c86790d5a18e40358905005207b2035c1990baa359c48140619b36116c3e187b90a3a118c1c782e70ff61f841d5858f07ae04c41108d9680bf083c41a4023869e350401140458aee15ec442403d995e017a017c8e905ce00bc60b86490c5e20c425b8942805f116c0c0401983ca0e242d98c171af21b2437485548017163c1ed8d63027500262c7857b04660362000c5d50ba6002422d86d7003200043fd85df0fce002c3db82d918ea31dc3e08793005e025a005c0ef0f25000622d86d70032369415780090a760874167800b0bbe00f40008045093613bc2ae8d8911ed01161c485270db6205c0e2883880030abc167845b05b20af400082a3044a1b6c5e18299101100f615782cf043a116c29d896f005223bc16c82bd05460b546c0400b9b4a0abc2e9800901c6002c1618d9b120a00a61738d4c8017038c6d282af0a4e0e2400f81c518ee0b644824009805200242ef894680130024237847508d2254400588d312820afc411893d03ce011409982e705960acc6a28649121a189c5ee8d910e06160c15781991291002e367853b08b60bf400587c9129a229441181e3041601ba004c00911a600f4022c45b0f9100f616582110c42011416582110c4224f46a2890d1b221b5c01e40459936369401ec2af0a562522004c0090a76174c22d8da50dae0abc01e80e307d201da01ec53b09061f244a48941043a06641b188a506023284162823d0b3e1054411822501be0bbc5cd4009801200a4367894c8013002417e80298ba62542004c4b90a762294209882308b6085411287c9176e078c0dd8685096a2522001c06b00c211fc2318d6d0dc600f424280db072613e428184ff010a01cc001807500521114223848f00e60c1405e81d700760eb4019823b008a00241d084a70ba21032022c1e9029601140cf820480d709bc06d86e309f201e2030c06b0dc613fc06d8d6d0a76118c6c6807500f601842478da505460a4203dc6e309f211fc24b8079828a16fa03ac47f07260f9c6dd842f06ba1242035c53b08fe118c06d84191a2601ac37240738832344c24a40718b1e036202fccd102a9015e5fa854a80ab060400f87e880a7257423c87d480a314741c78da91afe052c1d5404f92ea007c4bf404d881e0f8c4da404b961e10241de40499542211c506816b0491011e34e86c918fa0aea020c5d1125d00e622d80391b52367c69d8dad0dae0b1c16c85650086120c0204043809a24c2020c0f700260f64234844f090e31ac17080410f821eac3cc858f02660972020c01307b2010442a8d8f1091010607b80130d3a1b2434b858b0d3219a460b88c3117222fc26786eb0aea0e9201cc6990c5e116c48587bf096e207a01bc307062500d6326803302920fdc09b4033963229e40b38b788057375458e4029972a0d1c1bf8490804f197431a85710b5a017a012c5d10fa9008e6c3854e800b0b2c002401d810e1dfa008c565051500264ff89bb02fa2742001c44305ed00060018001131a00e44c8848d135e05f40ba8026800700440048003132232a419389968023000c4c88001006e2632004c00313220004014898c8007000c4d58009131e122c000898d02ea26ba004c009000226344d7817d19da2622004c003091626aa001c001131a00444c88003019e034c0ae898a800700444c8802313520dcc000898d006a128424f80030012262c00e898f004a262402a86890bae01cc0154025935200444c88003003a) (ReplayFast.packedGroup 6 0x8cc009800b071212dc09d882a801716d44a4800b127d004e119820f004e099a007c00f07b20f6c434400f83ca309c324862702661f1c3378d8909ca1ff442a8213001307ec65c40078006000428a84351ba634ec6d2845b0992001c3cd879706361e2a003c0030dae116c0008d9f0aca0ebc1708da9058e34ec28a84351ba6132400387c90f260c6c3db40079ba613240c08c7f08d214dc00387b10f5e1eb421d841f097e1eac1d28cb90126016c370400784661ad426486470c9608842f0858f0f9a35643e240018002000c36b8da508b6177c0f68045001213d429c8c51086a003c2da80070f6a06043cf87910fa61fcc11982db09360f642c68c36800f000c2ef845b1b4a1b5c00081ed001213d421a800f0b7e0b1c62885390a42001c00a835b0026213a00ac01511ea256c4bc823305b612742c686870c8d005610981e30b6a083c5c78030801f1f944b6887f11da364c41940098002000c6d2845b0bbe002416c8ca105460f3c112800f062a21fc5e182cf0fc9003e00185df00120b6463b84c10dae000463a809d08d217b409880d7194208bc0f685c3150222c422c80390d021a9c4b340098006130400081ed1b4a116c2ef800f0fca1ed43cf879100121f72007c003098200040f686d71b4a177c00381e3001e0c3447a821305de126c28880cb11a1003e1658213008a003c43f80138e1e218a007c233041e25b40388966800f00040f686d71b4a200441b8d9900b9000e0128da50006113c36b8033003e17446d2801b000e12640098d050dae00940078d8305b20b1c22d801f00060abc1798019002e005200ccda50036004c22d80250006113c36b802b1aba153a00bc017064a0182009c01b000e126436b8025001e360c16c82c708b6007c6d2800300da0194009814b00460abc1798015002e0c94193806100421c9a00ac8c3003224ba009c0251b4a000c22786d70026367c01540139b4a006c0038497004a12640338429084e019400782d908b615ac009804b002a026c01a40138ad6126424b80670852109c034806502aa02dc009400f8036001c24b849905b200946d286d70a3a2f7404880a30296024c0078067013610a424c806700d215ac2b2801380260c1c189828d0545004e09781d906ca0c14326400f8036009400384990146024c22d8223003600946d28003089e1b5c2a7802a800f00946d28003089e1b5c0a88007197200aa003c151004a007c00d80030dae003c2488d83000e11d403e400782a2053c36b80250036003c2488d8306320b64163845b1b4a007400f80030026010401182af11861f043a9819903ca11d410880070bc9008e2e8801e801f0b641638025003e000c0078013008e17444618d591219003e245814f02a2051416c845b004a007c00d8da500061b5c01780230ba20abc1798029006e003c2a7403780c20c8c3938bf500e60c1c31e402980da34240d48074804b0cb400fcda50006113c36b8025006e000c6d280250dae116c2278055003e23e40f28889059e03b41ec8d891295009622d8da50dae31dc69d82d9000207b448182e70051006e0018da50036161436b844f004a00de16c80339b5200aa012c45b003616141e08da500061b5c01983cd1b520b1c01d85d1055e00dc174803d00321744012893d01f61f22012c2e908e204d40c98024807b24bc0c08273129100ee6d28033079a006c2c28003089e1b5c00f8043015e022c2ac80e8806f230c47b88d3026a236a00cc7c1121a144429780188067006c2c28da50006113c36b802a80371b5c6d2801b1b3e000c017c44f00571584000804e80372f7436b824100360134208401b8b7a053c0a48241092a000c227801a8053224c3fc897f1a9e240a001c00300520b646d482928053369422d80030dae004401484310dae000c22d8da5002200ac157805f0fcd00ae001845b1b4a1b5c00885d10053220c3f488f11b3225da006c00d12510046017887c801b0abc3f3896f01f623ba001c6d71b4a00a422d805100d6145469d8d9f1b5200446e2839318f2052427f805703fe34fc0378495000634646e0804914e6093405585d10791000e1ca85030ad6000c223803b036a0ccc05680fd01ea0032008c06b1b521454014845b00c600440a583a707550046031848d09121b5c01f8d3b1b0e11fc0c18d9b00a2116c6d28011006e17441798307186200ac0198123007900ce0ef803300ee01e40b383a107e2014c4eb407987420fc402989b880ef0e841f889cd00a7236c0fb8052805730c40b182d702d200aa01bc01100c6123436b803f1a76361c23f818300a2116c2e88da503be366c2348077006e1b446bd81cc80ef236c3db873b11ed00de01b80250f9208a43ef4037862e03e418889488023018c24684890dae00fc69d8d8708fe060c6cd845b1b4a004401b807716ea0c9c5e440778dae369422d85151a7611fc6cd803f0306018c6c38489091a004401b805100f21744179807700f6015c0d484ff00d20eac1838d3f007a2c2203bc2f300ee01fc1f8805311b501fe5b78327178d00de29d8bf50da200dc03c807b00fe16ac179807680ff02644fe407b974a0e844f3407997d60e844fc407783ee0c1c5f0403796ea30045fe8a7117da2ea405285ab02360802008c063091a11fc6cd845b0022092c3688b91007a0732008c063091a0f4c36b803f1a76)) (q (ReplayFast.packedGroup 3 0x216c3118008801b353c341800c8017000c2ef80011a76001c02c8d9f0aca31fc2348515086a374c36b845b11de23a446588df07ae10ec25f83a50ef200b463383d30d35001e00580070002000c6cf856518fe11a41d782e11b520b1c28a84351a761b5c00785371ba601740f1821300260f6c00a88f7119a235c14f84b7034e18b4317858b0ca20ca421040158936144436d88d3118e1a0c20f88b880272384464849b01d5003e00580070002145421a86d71b4a212c426849b0a221b6c02e400b800e00040018d9f0aca31fc23483af05c236a41638dd31a761b5c6d281e5003a04cc61386490c8e192c31785e1001e) (ReplayFast.packedGroup 2 0x6177c22d8da50dae000469d8da91ba60ebc16382e1000e0164005800503021f643f3879d09360f5c2c782710f19001600581e50006177c0008d3b000e01641d782e10a6e36a41638515086a1b5c6d2845b0022144400688610ffe084c25b80050c56)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16884 : (runProg 6 (evenMask 217) (s16884,get4 s16884 0) p16884).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h87 h96 h103 h110 h112 h116 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s16884 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5204 u87 87),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1116,Z6857,Z1116,Z1116⟩,⟨Z2166,(R (R Z7728 u110 110) u116 116),Z2166,Z2166⟩,Z3420⟩,⟨⟨(R u65 Z208 65),(R Z5394 u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1379,Z7019,Z1379,Z1379⟩,(R u112 Z2430 112),Z3718⟩,⟨⟨(R Z541 u79 79),(R Z5581 u124 124),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1592,Z7229,Z1592,Z1592⟩,(R u117 Z2745 117),(R Z4178 u124 124)⟩,⟨⟨(R u15 Z730 15),(R Z5861 u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u68 Z1859 68),Z7458,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z2956 57),(R Z4712 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5257 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1224,Z6905,Z1224,Z1224⟩,Z2212,Z3527⟩,⟨⟨Z334,Z5453,Z334,Z334⟩,⟨(R Z1441 u96 96),Z7079,(R Z1441 u96 96),(R Z1441 u96 96)⟩,(R u57 (R u53 Z2525 53) 57),Z3756⟩,⟨⟨(R u68 Z577 68),Z5676,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1623 32),Z7262,(R u32 Z1623 32),(R u32 Z1623 32)⟩,Z2806,Z4276⟩,⟨⟨Z895,(R Z6517 u110 110),Z895,Z895⟩,⟨Z1942,(R Z7510 u116 116),Z1942,Z1942⟩,(R u121 Z3039 121),(R Z5085 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5317,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1280 121),Z6927,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2268 u48 48),Z3579⟩,⟨⟨(R u68 Z372 68),Z5527,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1497 u125 125),Z7146,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2635,Z3800⟩,⟨⟨(R u78 Z679 78),(R (R Z5722 u103 103) u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1734,Z7304,Z1734,Z1734⟩,(R u64 Z2877 64),Z4388⟩,⟨⟨Z970,Z6733,Z970,Z970⟩,⟨Z2030,Z7599,Z2030,Z2030⟩,(R u126 (R (R Z3209 u110 110) u125 125) 126),(R Z5135 u124 124)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5365 u103 103),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1346,Z6964,Z1346,Z1346⟩,(R (R Z2346 u110 110) u125 125),Z3644⟩,⟨⟨(R u65 Z428 65),Z5553,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,Z7194,Z1553,Z1553⟩,Z2691,Z3866⟩,⟨⟨(R u15 Z707 15),(R Z5783 u124 124),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1817 u103 103),Z7425,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u57 Z2928 57),(R (R Z4544 u103 103) u124 124)⟩,⟨⟨(R u68 Z1013 68),(R Z6789 u110 110),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u121 Z2115 121),Z7697,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3337,Z5164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5219 u87 87) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1150,(R Z6872 u116 116),Z1150,Z1150⟩,⟨Z2178,(R Z7785 u116 116),Z2178,Z2178⟩,Z3467⟩,⟨⟨Z228,Z5407,Z228,Z228⟩,⟨Z1388,(R Z7031 u110 110),Z1388,Z1388⟩,(R u112 Z2485 112),Z3725⟩,⟨⟨Z546,(R Z5654 u103 103),Z546,Z546⟩,⟨(R u32 Z1609 32),Z7239,(R u32 Z1609 32),(R u32 Z1609 32)⟩,(R u53 Z2754 53),(R Z4198 u87 87)⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z6061,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u53 Z1885 53),(R Z7466 u116 116),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z2982 121),(R Z4728 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5276 u87 87),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1232 u87 87) u96 96),Z6910,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,Z2222,Z3534⟩,⟨⟨(R u4 Z341 4),(R Z5470 u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z7093 u116 116),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,Z2560,Z3780⟩,⟨⟨(R u68 Z587 68),(R Z5684 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1627 32),(R Z7276 u116 116),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u53 Z2810 53),Z4300⟩,⟨⟨Z916,Z6545,Z916,Z916⟩,⟨Z1957,(R Z7518 u110 110),Z1957,Z1957⟩,Z3061,Z5101⟩⟩,⟨⟨⟨(R u4 Z152 4),Z5328,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1299,Z6935,Z1299,Z1299⟩,(R u112 Z2279 112),Z3594⟩,⟨⟨(R u68 Z379 68),(R Z5533 u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1501 32),Z7173,(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R Z2662 u116 116),Z3806⟩,⟨⟨(R u78 Z684 78),(R (R Z5740 u103 103) u124 124),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1761,(R Z7341 u116 116),Z1761,Z1761⟩,(R (R Z2906 u116 116) u128 128),(R Z4410 u124 124)⟩,⟨⟨(R u4 Z980 4),(R Z6744 u110 110),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2056 u48 48),(R Z7639 u110 110),(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R (R Z3258 u125 125) u128 128),(R (R Z5145 u103 103) u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5373,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1358,Z6979,Z1358,Z1358⟩,Z2401,Z3675⟩,⟨⟨Z450,Z5560,Z450,Z450⟩,⟨(R u32 Z1557 32),(R Z7198 u110 110),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u53 Z2728 53),Z3882⟩,⟨⟨(R u15 Z711 15),Z5806,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u4 Z1827 4),(R Z7432 u116 116),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u121 Z2933 121),(R Z4580 u124 124)⟩,⟨⟨(R u117 Z1056 117),Z6798,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2126 121),Z7706,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3352,Z5171⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5227 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1155,Z6886,Z1155,Z1155⟩,⟨(R Z2185 u110 110),(R Z7812 u110 110),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3489⟩,⟨⟨(R u78 Z263 78),(R Z5412 u124 124),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1392,Z7042,Z1392,Z1392⟩,(R (R u112 (R Z2501 u110 110) 112) u128 128),Z3732⟩,⟨⟨(R u4 Z555 4),Z5666,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1614 32),(R Z7244 u110 110),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u53 Z2760 53),(R Z4236 u87 87)⟩,⟨⟨(R u65 Z840 65),Z6309,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1907 117),(R Z7483 u110 110),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z3003 57),(R Z5069 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5286 u87 87),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u57 Z1239 57),Z6914,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2238,Z3543⟩,⟨⟨(R u4 Z351 4),Z5495,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1470,(R Z7116 u116 116),Z1470,Z1470⟩,Z2585,Z3787⟩,⟨⟨Z599,Z5697,Z599,Z599⟩,⟨(R u65 Z1694 65),(R Z7290 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2821 53),Z4311⟩,⟨⟨Z942,(R Z6561 u116 116),Z942,Z942⟩,⟨(R Z1974 u110 110),(R Z7542 u110 110),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3072,Z5106⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5337 u124 124),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1310,Z6940,Z1310,Z1310⟩,Z2316,Z3617⟩,⟨⟨(R u1 Z392 1),(R Z5538 u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1531,Z7181,Z1531,Z1531⟩,Z2671,Z3833⟩,⟨⟨(R u78 Z692 78),(R (R Z5751 u103 103) u124 124),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1765,(R Z7368 u116 116),Z1765,Z1765⟩,(R (R Z2911 u116 116) u128 128),(R Z4502 u124 124)⟩,⟨⟨(R u4 Z987 4),Z6755,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u112 Z2073 112),(R Z7663 u110 110),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u64 (R u32 Z3271 32) 64),Z5151⟩⟩,⟨⟨⟨Z175,(R Z5379 u124 124),Z175,Z175⟩,⟨Z1366,(R Z6988 u110 110),Z1366,Z1366⟩,Z2415,Z3690⟩,⟨⟨(R Z466 u14 14),Z5565,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u32 Z1562 32),(R Z7211 u110 110),(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u53 Z2735 53),(R Z4124 u87 87)⟩,⟨⟨(R u15 Z716 15),Z5827,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1834 4),Z7437,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u121 Z2944 121),Z4632⟩,⟨⟨(R Z1070 u87 87),(R Z6825 u110 110),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2147,Z7713,Z2147,Z2147⟩,Z3359,Z5182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5234 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1195,Z6901,Z1195,Z1195⟩,⟨Z2196,(R Z7825 u116 116),Z2196,Z2196⟩,Z3500⟩,⟨⟨(R u15 Z301 15),Z5430,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u32 Z1401 32),Z7071,(R u32 Z1401 32),(R u32 Z1401 32)⟩,(R (R u112 (R Z2506 u110 110) 112) u128 128),Z3738⟩,⟨⟨(R u4 Z563 4),Z5671,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1618 32),Z7257,(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R u117 Z2783 117),(R Z4252 u87 87)⟩,⟨⟨Z882,Z6470,Z882,Z882⟩,⟨Z1924,Z7502,Z1924,Z1924⟩,(R u57 Z3015 57),Z5076⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5300 u87 87) u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u121 Z1268 121),Z6923,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2242,Z3570⟩,⟨⟨(R u68 Z365 68),(R Z5521 u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1476,Z7123,Z1476,Z1476⟩,Z2613,Z3793⟩,⟨⟨(R u78 Z632 78),(R Z5711 u103 103),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1712,Z7300,Z1712,Z1712⟩,(R u117 Z2843 117),Z4368⟩,⟨⟨(R Z966 u87 87),Z6717,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1984,(R Z7576 u116 116),Z1984,Z1984⟩,(R (R u126 (R (R Z3205 u110 110) u125 125) 126) u128 128),Z5114⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5354,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1330,(R Z6944 u116 116),Z1330,Z1330⟩,Z2321,Z3635⟩,⟨⟨(R u65 Z421 65),Z5546,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z7186 u116 116),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,Z2680,Z3840⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5765 u124 124),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1791,Z7408,Z1791,Z1791⟩,(R u57 Z2921 57),Z4511⟩,⟨⟨(R u68 Z1002 68),Z6781,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u57 Z2089 57),Z7675,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3319,Z5157⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5387 u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1373,Z7001,Z1373,Z1373⟩,(R u15 Z2419 15),Z3707⟩,⟨⟨(R u15 Z512 15),Z5576,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u15 Z1567 15),Z7220,(R u15 Z1567 15),(R u15 Z1567 15)⟩,(R u117 Z2740 117),Z4166⟩,⟨⟨(R u15 Z720 15),Z5853,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u68 Z1848 68),Z7453,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z2949 57),(R Z4682 u124 124)⟩,⟨⟨Z1098,Z6834,Z1098,Z1098⟩,⟨Z2157,Z7720,Z2157,Z2157⟩,Z3376,Z5189⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5205 u87 87) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1117,Z6860,Z1117,Z1117⟩,⟨Z2171,(R Z7730 u116 116),Z2171,Z2171⟩,Z3422⟩,⟨⟨(R u65 Z212 65),Z5396,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1381,(R Z7020 u116 116),Z1381,Z1381⟩,(R u112 Z2433 112),Z3719⟩,⟨⟨Z543,Z5583,Z543,Z543⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z7232,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,(R u117 Z2751 117),Z4186⟩,⟨⟨(R u15 Z731 15),(R Z5863 u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u68 Z1862 68),(R Z7459 u116 116),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u126 (R u121 Z2977 121) 126),Z4717⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5265 u87 87) u103 103) u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z1229 u87 87) u96 96),Z6906,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,Z2215,Z3528⟩,⟨⟨(R u4 Z335 4),(R Z5460 u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z7080 u116 116),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,(R u121 (R u117 Z2538 117) 121),Z3763⟩,⟨⟨(R u68 Z580 68),(R Z5677 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u64 (R u32 Z1624 32) 64),(R Z7263 u116 116),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,(R u53 Z2807 53),Z4282⟩,⟨⟨Z911,Z6533,Z911,Z911⟩,⟨Z1945,Z7512,Z1945,Z1945⟩,(R u121 Z3040 121),Z5087⟩⟩,⟨⟨⟨(R u4 Z145 4),Z5319,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1282,(R Z6928 u110 110),Z1282,Z1282⟩,(R u112 Z2269 112),Z3589⟩,⟨⟨(R u68 Z373 68),(R Z5529 u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1498 u125 125),(R Z7148 u110 110),(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2639,Z3801⟩,⟨⟨(R u78 Z680 78),(R Z5726 u103 103),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1735,(R Z7305 u116 116),Z1735,Z1735⟩,Z2878,Z4392⟩,⟨⟨(R u4 Z973 4),Z6734,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2033,Z7633,Z2033,Z2033⟩,Z3211,Z5137⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5369 u103 103),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1347,Z6965,Z1347,Z1347⟩,(R Z2347 u125 125),Z3649⟩,⟨⟨(R u65 Z430 65),Z5554,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1554 32),Z7195,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2692,Z3868⟩,⟨⟨(R u15 Z708 15),Z5785,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1818,Z7428,Z1818,Z1818⟩,(R u57 Z2929 57),(R Z4552 u103 103)⟩,⟨⟨(R u53 Z1027 53),(R Z6791 u116 116),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 Z2117 121),Z7698,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3339,Z5166⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5221 u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1151,(R Z6878 u110 110),Z1151,Z1151⟩,⟨Z2182,(R Z7801 u116 116),Z2182,Z2182⟩,Z3477⟩,⟨⟨(R Z249 u14 14),Z5408,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1389,(R Z7034 u116 116),Z1389,Z1389⟩,(R u112 Z2487 112),Z3726⟩,⟨⟨(R u4 Z548 4),(R Z5659 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1611 32),Z7241,(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u53 Z2756 53),(R (R Z4212 u87 87) u103 103)⟩,⟨⟨(R u1 Z814 1),Z6129,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1891 53),(R Z7475 u110 110),(R u53 Z1891 53),(R u53 Z1891 53)⟩,Z2999,(R Z5057 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5279 u87 87),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1233 u87 87) u96 96),Z6911,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,Z2224,Z3538⟩,⟨⟨(R u4 Z345 4),Z5477,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1446 u96 96) u124 124),Z7107,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,Z2576,Z3782⟩,⟨⟨(R u68 Z589 68),Z5686,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u1 Z1663 1),(R Z7281 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2818 53),(R Z4302 u124 124)⟩,⟨⟨Z917,Z6549,Z917,Z917⟩,⟨Z1963,(R Z7535 u110 110),Z1963,Z1963⟩,(R u64 Z3069 64),Z5103⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5329 u103 103),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1300,Z6937,Z1300,Z1300⟩,(R u112 Z2281 112),Z3595⟩,⟨⟨Z384,(R Z5534 u103 103),Z384,Z384⟩,⟨(R u32 Z1502 32),Z7176,(R u32 Z1502 32),(R u32 Z1502 32)⟩,Z2665,Z3809⟩,⟨⟨(R u78 Z686 78),(R Z5742 u103 103),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1762,Z7347,Z1762,Z1762⟩,(R (R Z2907 u116 116) u128 128),(R Z4412 u124 124)⟩,⟨⟨(R u4 Z982 4),Z6749,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u112 Z2067 112),Z7640,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z3259 u125 125) u128 128),(R Z5147 u103 103)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5374,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1359,(R Z6980 u116 116),Z1359,Z1359⟩,Z2412,Z3677⟩,⟨⟨Z456,Z5561,Z456,Z456⟩,⟨(R u32 Z1558 32),Z7199,(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R u53 Z2729 53),Z3884⟩,⟨⟨(R u15 Z712 15),(R Z5811 u124 124),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u4 Z1828 4),Z7434,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u121 Z2934 121),Z4588⟩,⟨⟨(R u117 Z1058 117),(R Z6802 u110 110),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2128 121),Z7707,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3353,Z5178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5229 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u32 Z1184 32),Z6890,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2187 u110 110),(R Z7815 u116 116),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3491⟩,⟨⟨(R u78 Z269 78),Z5414,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1393,Z7044,Z1393,Z1393⟩,(R u112 (R Z2502 u110 110) 112),Z3733⟩,⟨⟨(R u4 Z557 4),Z5667,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u64 (R u32 Z1615 32) 64),Z7245,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,(R u53 Z2763 53),(R Z4240 u87 87)⟩,⟨⟨(R u65 Z851 65),Z6361,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1914 117),(R (R Z7484 u110 110) u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z3011 57),(R (R Z5070 u87 87) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5288 u87 87),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u57 Z1242 57),(R Z6915 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2239,Z3563⟩,⟨⟨(R u4 Z352 4),Z5499,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1471,Z7119,Z1471,Z1471⟩,(R Z2607 u116 116),Z3789⟩,⟨⟨(R u15 Z615 15),(R Z5702 u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u65 Z1698 65),Z7295,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2822 53),Z4312⟩,⟨⟨Z945,(R Z6647 u116 116),Z945,Z945⟩,⟨(R Z1975 u110 110),(R Z7553 u110 110),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 (R u53 Z3116 53) 57),Z5109⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5339,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1313,Z6941,Z1313,Z1313⟩,Z2318,Z3620⟩,⟨⟨(R u1 Z398 1),(R (R Z5539 u103 103) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1533 126),Z7182,(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2672,Z3835⟩,⟨⟨(R u78 Z699 78),Z5757,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1782,(R Z7386 u116 116),Z1782,Z1782⟩,(R u57 Z2916 57),(R Z4503 u124 124)⟩,⟨⟨(R u4 Z989 4),Z6756,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u112 Z2076 112),(R Z7665 u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u64 (R u32 Z3273 32) 64),Z5153⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5381,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1368,Z6989,Z1368,Z1368⟩,(R u15 Z2416 15),Z3691⟩,⟨⟨(R u78 Z485 78),Z5572,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z7212,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,(R u53 Z2736 53),Z4142⟩,⟨⟨(R u15 Z717 15),(R Z5832 u124 124),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1836 4),Z7438,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R (R u121 Z2945 121) u125 125),(R Z4640 u124 124)⟩,⟨⟨Z1076,(R Z6827 u116 116),Z1076,Z1076⟩,⟨Z2149,Z7715,Z2149,Z2149⟩,Z3372,Z5183⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5248 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z1196 32),Z6902,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2198,(R Z7830 u116 116),Z2198,Z2198⟩,Z3501⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z5444,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u32 Z1405 32),Z7073,(R u32 Z1405 32),(R u32 Z1405 32)⟩,(R u57 (R u53 Z2512 53) 57),Z3739⟩,⟨⟨(R u4 Z564 4),Z5672,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1620 32),Z7259,(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R u126 (R u117 Z2784 117) 126),Z4266⟩,⟨⟨Z885,(R Z6486 u116 116),Z885,Z885⟩,⟨Z1935,Z7503,Z1935,Z1935⟩,(R u121 Z3036 121),(R Z5077 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5302 u87 87),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u121 Z1270 121),Z6924,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2245,Z3574⟩,⟨⟨(R u68 Z366 68),Z5522,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1485,(R Z7124 u110 110),Z1485,Z1485⟩,Z2622,Z3794⟩,⟨⟨(R u78 Z634 78),(R Z5713 u103 103),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1720,Z7301,Z1720,Z1720⟩,Z2859,Z4376⟩,⟨⟨Z967,Z6722,Z967,Z967⟩,⟨Z1995,Z7582,Z1995,Z1995⟩,(R (R u126 (R Z3206 u125 125) 126) u128 128),Z5128⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5355,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1336,Z6948,Z1336,Z1336⟩,(R (R Z2342 u110 110) u125 125),Z3639⟩,⟨⟨(R u65 Z422 65),(R Z5548 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1544 126),Z7190,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2683,Z3841⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5775,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1813 u103 103),Z7418,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u57 Z2922 57),Z4512⟩,⟨⟨(R u68 Z1004 68),Z6782,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u57 Z2095 57),(R (R Z7683 u110 110) u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3321,Z5159⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5389,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1375,Z7004,Z1375,Z1375⟩,(R u15 Z2420 15),Z3710⟩,⟨⟨Z517,Z5577,Z517,Z517⟩,⟨(R u15 Z1569 15),Z7221,(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R u117 Z2741 117),Z4172⟩,⟨⟨(R u15 Z722 15),(R Z5854 u124 124),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u68 Z1851 68),Z7455,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z2950 57),Z4692⟩,⟨⟨Z1100,(R Z6835 u110 110),Z1100,Z1100⟩,⟨Z2160,(R Z7721 u116 116),Z2160,Z2160⟩,Z3413,(R Z5191 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5207 u87 87),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1124,Z6869,Z1124,Z1124⟩,⟨Z2176,Z7735,Z2176,Z2176⟩,Z3462⟩,⟨⟨(R u65 Z214 65),Z5404,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1384,(R Z7025 u116 116),Z1384,Z1384⟩,Z2439,Z3721⟩,⟨⟨(R Z544 u79 79),(R Z5585 u124 124),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1602 u79 79) u96 96),Z7235,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R (R u117 Z2752 117) u125 125),Z4188⟩,⟨⟨Z758,(R Z5870 u124 124),Z758,Z758⟩,⟨(R u53 Z1874 53),Z7462,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u126 (R u121 Z2978 121) 126),Z4719⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5273 u87 87),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z1230 u87 87) u96 96),Z6908,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,Z2219,Z3530⟩,⟨⟨(R u4 Z339 4),(R (R Z5461 u103 103) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1443 u96 96) u124 124),Z7083,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,(R u121 (R u117 Z2544 117) 121),Z3775⟩,⟨⟨(R u68 Z581 68),Z5679,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u64 (R u32 Z1625 32) 64),Z7266,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,(R u53 Z2808 53),Z4290⟩,⟨⟨Z914,Z6537,Z914,Z914⟩,⟨Z1949,Z7514,Z1949,Z1949⟩,(R u121 Z3041 121),Z5096⟩⟩,⟨⟨⟨(R u4 Z146 4),Z5323,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1288,Z6929,Z1288,Z1288⟩,(R u112 Z2273 112),Z3591⟩,⟨⟨(R u68 Z377 68),Z5531,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1499 u125 125),(R Z7159 u110 110),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R Z2660 u116 116),Z3803⟩,⟨⟨(R u78 Z681 78),(R Z5728 u103 103),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1736,Z7334,Z1736,Z1736⟩,(R u64 Z2879 64),Z4400⟩,⟨⟨(R u4 Z976 4),Z6740,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2052 u48 48),Z7634,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3237,(R Z5139 u103 103)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5370 u103 103) u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1348,Z6968,Z1348,Z1348⟩,Z2353,Z3651⟩,⟨⟨(R u65 Z431 65),Z5555,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1555 32),Z7196,(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u53 Z2724 53),Z3875⟩,⟨⟨(R u15 Z709 15),Z5790,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u4 Z1822 4),(R Z7430 u110 110),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u121 Z2930 121),Z4566⟩,⟨⟨(R u53 Z1032 53),Z6794,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 Z2119 121),Z7699,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3341,Z5168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5223 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1153,Z6884,Z1153,Z1153⟩,⟨(R Z2183 u110 110),Z7805,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3481⟩,⟨⟨(R Z250 u14 14),(R Z5409 u124 124),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1390,Z7037,Z1390,Z1390⟩,(R u112 Z2489 112),Z3729⟩,⟨⟨(R u4 Z551 4),(R (R Z5660 u103 103) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1612 32),Z7242,(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u53 Z2757 53),(R Z4220 u87 87)⟩,⟨⟨(R u1 Z817 1),Z6193,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1903 117),(R Z7477 u116 116),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z3001 57),(R Z5065 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5281 u87 87),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1234 u96 96),Z6912,(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2225,Z3539⟩,⟨⟨(R u4 Z346 4),Z5484,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1447,Z7108,Z1447,Z1447⟩,Z2581,Z3783⟩,⟨⟨(R u68 Z590 68),Z5694,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1689 65),Z7284,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2819 53),Z4309⟩,⟨⟨Z935,(R Z6553 u110 110),Z935,Z935⟩,⟨(R Z1971 u110 110),Z7540,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u64 Z3070 64),(R Z5104 u103 103)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z5334,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1302,Z6938,Z1302,Z1302⟩,(R Z2292 u124 124),Z3596⟩,⟨⟨Z387,(R Z5536 u103 103),Z387,Z387⟩,⟨Z1505,Z7179,Z1505,Z1505⟩,Z2667,Z3823⟩,⟨⟨(R u78 Z689 78),(R (R Z5744 u103 103) u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1763,Z7350,Z1763,Z1763⟩,(R Z2909 u128 128),Z4420⟩,⟨⟨(R u4 Z984 4),Z6750,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u112 Z2070 112),(R Z7641 u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R (R Z3260 u125 125) u128 128),Z5148⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5376,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1363,Z6983,Z1363,Z1363⟩,Z2413,Z3684⟩,⟨⟨(R Z461 u14 14),Z5562,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R Z7200 u116 116),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,(R u53 Z2731 53),Z3886⟩,⟨⟨(R u15 Z713 15),Z5824,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u4 Z1831 4),Z7435,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u121 Z2937 121),Z4608⟩,⟨⟨(R u117 Z1067 117),Z6821,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2136,(R Z7708 u110 110),Z2136,Z2136⟩,Z3355,Z5179⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5231 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1191 32),Z6892,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2188 u110 110),(R Z7821 u116 116),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3495⟩,⟨⟨(R u78 Z274 78),(R Z5416 u124 124),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u32 Z1395 32),Z7050,(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R (R u112 (R Z2503 u110 110) 112) u128 128),Z3735⟩,⟨⟨(R u4 Z560 4),Z5668,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z7246 u116 116),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,(R u126 (R u117 Z2781 117) 126),(R (R Z4242 u87 87) u124 124)⟩,⟨⟨Z859,Z6409,Z859,Z859⟩,⟨(R u117 Z1917 117),(R Z7486 u116 116),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z3013 57),(R Z5072 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5289 u87 87) u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u57 Z1248 57),Z6917,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2240,Z3566⟩,⟨⟨(R u4 Z353 4),(R Z5503 u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1472,Z7120,Z1472,Z1472⟩,(R Z2608 u116 116),Z3791⟩,⟨⟨Z618,Z5704,Z618,Z618⟩,⟨(R u65 Z1700 65),Z7298,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2833 117),Z4356⟩,⟨⟨Z952,(R Z6666 u116 116),Z952,Z952⟩,⟨(R Z1976 u110 110),Z7567,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u57 (R u53 Z3122 53) 57),Z5111⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5352 u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1317,(R Z6942 u110 110),Z1317,Z1317⟩,Z2319,Z3632⟩,⟨⟨(R u65 Z415 65),Z5543,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u78 Z1534 78),(R Z7184 u110 110),(R u78 Z1534 78),(R u78 Z1534 78)⟩,Z2677,Z3837⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5762,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1787,Z7389,Z1787,Z1787⟩,(R u57 Z2919 57),Z4509⟩,⟨⟨(R u4 Z990 4),Z6773,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2079 u103 103),(R Z7671 u116 116),(R Z2079 u103 103),(R Z2079 u103 103)⟩,(R u64 (R u32 Z3282 32) 64),(R Z5154 u124 124)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5382,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1370,(R Z6990 u116 116),Z1370,Z1370⟩,(R u15 Z2417 15),Z3692⟩,⟨⟨Z490,Z5573,Z490,Z490⟩,⟨Z1564,(R Z7213 u116 116),Z1564,Z1564⟩,(R u117 Z2737 117),Z4150⟩,⟨⟨(R u15 Z718 15),Z5834,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u4 Z1837 4),(R Z7440 u110 110),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2946,Z4678⟩,⟨⟨Z1082,Z6831,Z1082,Z1082⟩,⟨Z2151,(R Z7716 u116 116),Z2151,Z2151⟩,Z3373,Z5186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5249 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1197 32),Z6903,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2207,(R Z7837 u110 110),Z2207,Z2207⟩,Z3505⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z5445,(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R u32 Z1406 32),Z7076,(R u32 Z1406 32),(R u32 Z1406 32)⟩,(R u57 (R u53 Z2518 53) 57),Z3741⟩,⟨⟨(R u4 Z566 4),Z5674,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u64 (R u32 Z1621 32) 64),Z7260,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,(R u126 (R u117 Z2787 117) 126),Z4268⟩,⟨⟨Z888,Z6493,Z888,Z888⟩,⟨Z1937,Z7504,Z1937,Z1937⟩,(R u121 Z3037 121),Z5080⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5307 u87 87) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u121 Z1274 121),Z6925,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2264 u48 48),Z3575⟩,⟨⟨(R u68 Z367 68),Z5523,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1495 u125 125),(R Z7126 u116 116),(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2623,Z3797⟩,⟨⟨(R u78 Z635 78),(R (R Z5714 u103 103) u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1726,Z7302,Z1726,Z1726⟩,Z2865,(R Z4380 u103 103)⟩,⟨⟨(R Z968 u87 87),Z6725,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z2001,(R Z7586 u116 116),Z2001,Z2001⟩,(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128),Z5129⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5360 u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1337,Z6956,Z1337,Z1337⟩,(R (R Z2344 u110 110) u125 125),Z3641⟩,⟨⟨(R u65 Z424 65),Z5550,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z7191,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,Z2689,Z3854⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5776 u124 124),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1814 u103 103),Z7423,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u57 Z2926 57),(R Z4538 u103 103)⟩,⟨⟨(R u68 Z1008 68),Z6785,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u57 Z2102 57),(R Z7685 u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3331,Z5161⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5391,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1377,(R Z7005 u110 110),Z1377,Z1377⟩,(R u15 Z2421 15),Z3712⟩,⟨⟨Z535,(R Z5578 u124 124),Z535,Z535⟩,⟨(R u15 Z1570 15),Z7224,(R u15 Z1570 15),(R u15 Z1570 15)⟩,(R u117 Z2742 117),Z4174⟩,⟨⟨(R u15 Z723 15),(R Z5857 u124 124),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u68 Z1853 68),Z7456,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z2954 57),Z4696⟩,⟨⟨Z1101,(R Z6837 u116 116),Z1101,Z1101⟩,⟨Z2161,(R Z7723 u110 110),Z2161,Z2161⟩,Z3417,(R (R Z5197 u87 87) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5218 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1134,Z6871,Z1134,Z1134⟩,⟨Z2177,Z7756,Z2177,Z2177⟩,Z3465⟩,⟨⟨(R u65 Z219 65),(R Z5405 u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1387,Z7028,Z1387,Z1387⟩,(R (R Z2453 u79 79) u103 103),Z3722⟩,⟨⟨(R Z545 u79 79),(R Z5653 u103 103),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R Z7236 u116 116),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,Z2753,(R Z4190 u87 87)⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z5989,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u53 Z1879 53),(R Z7464 u110 110),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u126 (R u121 Z2979 121) 126),Z4720⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5274 u87 87) u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1231 u87 87),Z6909,(R Z1231 u87 87),(R Z1231 u87 87)⟩,Z2221,Z3531⟩,⟨⟨(R u4 Z340 4),Z5469,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1444 u124 124),Z7084,(R Z1444 u124 124),(R Z1444 u124 124)⟩,(R u121 (R u117 Z2551 117) 121),Z3778⟩,⟨⟨(R u68 Z586 68),Z5683,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u64 (R u32 Z1626 32) 64),Z7275,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,(R u53 Z2809 53),Z4298⟩,⟨⟨Z915,Z6541,Z915,Z915⟩,⟨Z1954,Z7516,Z1954,Z1954⟩,Z3060,Z5098⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z5324 u124 124),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1296,Z6934,Z1296,Z1296⟩,(R u112 Z2275 112),Z3593⟩,⟨⟨(R u68 Z378 68),(R Z5532 u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1500,(R Z7161 u116 116),Z1500,Z1500⟩,(R Z2661 u116 116),Z3805⟩,⟨⟨(R u78 Z683 78),(R (R Z5729 u103 103) u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1760,Z7337,Z1760,Z1760⟩,Z2895,Z4408⟩,⟨⟨(R u4 Z978 4),Z6742,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2055 u48 48),Z7635,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3256,(R Z5142 u103 103)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5372 u103 103),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1349,Z6976,Z1349,Z1349⟩,(R (R (R Z2374 u14 14) u48 48) u62 62),Z3671⟩,⟨⟨Z440,Z5558,Z440,Z440⟩,⟨(R u32 (R u15 Z1556 15) 32),Z7197,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,(R u53 Z2725 53),Z3881⟩,⟨⟨(R u15 Z710 15),Z5803,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1825 4),Z7431,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u121 Z2932 121),Z4576⟩,⟨⟨(R u53 Z1038 53),Z6795,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 Z2121 121),(R Z7701 u110 110),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3351,(R Z5169 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5225 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1154,Z6885,Z1154,Z1154⟩,⟨(R Z2184 u110 110),(R Z7806 u116 116),(R Z2184 u110 110),(R Z2184 u110 110)⟩,Z3488⟩,⟨⟨Z251,Z5411,Z251,Z251⟩,⟨Z1391,Z7038,Z1391,Z1391⟩,(R u112 Z2498 112),Z3730⟩,⟨⟨(R u4 Z554 4),Z5663,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u64 (R u32 Z1613 32) 64),Z7243,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,(R u53 Z2759 53),(R Z4230 u87 87)⟩,⟨⟨Z833,Z6253,Z833,Z833⟩,⟨(R u117 Z1905 117),(R Z7481 u116 116),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z3002 57),(R Z5067 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5282 u87 87) u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1235,(R Z6913 u110 110),Z1235,Z1235⟩,Z2237,Z3540⟩,⟨⟨(R u4 Z347 4),(R Z5485 u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1469,Z7112,Z1469,Z1469⟩,Z2582,Z3786⟩,⟨⟨(R u68 Z592 68),(R Z5695 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1692 65),(R Z7287 u110 110),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2820 53),Z4310⟩,⟨⟨Z941,Z6557,Z941,Z941⟩,⟨(R Z1972 u110 110),Z7541,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u64 Z3071 64),Z5105⟩⟩,⟨⟨⟨(R u4 Z155 4),Z5336,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1305,Z6939,Z1305,Z1305⟩,Z2295,Z3613⟩,⟨⟨(R u1 Z389 1),(R Z5537 u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1511 32),Z7180,(R u32 Z1511 32),(R u32 Z1511 32)⟩,Z2668,Z3830⟩,⟨⟨(R u78 Z690 78),(R (R Z5747 u103 103) u124 124),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1764,Z7365,Z1764,Z1764⟩,(R (R Z2910 u116 116) u128 128),Z4477⟩,⟨⟨(R u4 Z986 4),Z6753,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u112 Z2071 112),Z7661,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u64 Z3269 64),Z5149⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5378,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1364,Z6986,Z1364,Z1364⟩,(R u15 Z2414 15),Z3686⟩,⟨⟨(R Z462 u14 14),(R Z5563 u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z7204,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,(R u53 Z2732 53),(R Z4122 u87 87)⟩,⟨⟨(R u15 Z714 15),(R Z5825 u124 124),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u4 Z1833 4),Z7436,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u121 Z2938 121),(R Z4612 u124 124)⟩,⟨⟨(R u117 Z1069 117),Z6823,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2141,(R Z7710 u116 116),Z2141,Z2141⟩,Z3357,(R Z5180 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5232 u87 87) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1193 32),Z6898,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2189,Z7824,Z2189,Z2189⟩,Z3498⟩,⟨⟨Z277,Z5427,Z277,Z277⟩,⟨Z1398,Z7053,Z1398,Z1398⟩,(R (R u112 (R Z2504 u110 110) 112) u128 128),Z3737⟩,⟨⟨(R u4 Z561 4),(R Z5669 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1617 32),Z7251,(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u117 Z2782 117),(R (R Z4244 u87 87) u124 124)⟩,⟨⟨Z877,Z6453,Z877,Z877⟩,⟨(R Z1919 u103 103),Z7501,(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R u57 Z3014 57),Z5074⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5299 u87 87),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u121 Z1265 121),Z6920,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2241,Z3568⟩,⟨⟨(R u68 Z361 68),Z5505,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1473,Z7122,Z1473,Z1473⟩,Z2611,Z3792⟩,⟨⟨Z619,(R Z5706 u124 124),Z619,Z619⟩,⟨(R u65 Z1703 65),Z7299,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2834 117),(R Z4360 u124 124)⟩,⟨⟨(R Z964 u87 87),Z6716,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1982,Z7575,Z1982,Z1982⟩,(R u57 (R u53 Z3123 53) 57),(R Z5112 u124 124)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5353,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1328,Z6943,Z1328,Z1328⟩,Z2320,Z3633⟩,⟨⟨(R u65 Z418 65),Z5545,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1535 126),Z7185,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2678,Z3839⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5764,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1789,(R Z7407 u110 110),Z1789,Z1789⟩,(R u57 Z2920 57),Z4510⟩,⟨⟨(R u68 Z999 68),Z6779,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u57 Z2086 57),(R Z7674 u110 110),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3317,Z5156⟩⟩,⟨⟨⟨(R u1 Z181 1),Z5386,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1372,Z6995,Z1372,Z1372⟩,Z2418,Z3696⟩,⟨⟨Z493,(R Z5574 u124 124),Z493,Z493⟩,⟨(R u15 Z1565 15),Z7216,(R u15 Z1565 15),(R u15 Z1565 15)⟩,(R u117 Z2738 117),Z4158⟩,⟨⟨(R u15 Z719 15),(R Z5836 u124 124),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1838 4),Z7441,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z2948 57),Z4680⟩,⟨⟨Z1088,Z6833,Z1088,Z1088⟩,⟨Z2154,(R Z7719 u110 110),Z2154,Z2154⟩,Z3375,(R Z5187 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5254 u87 87),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1221,Z6904,Z1221,Z1221⟩,⟨Z2210,(R (R Z7838 u110 110) u116 116),Z2210,Z2210⟩,Z3506⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z5450,(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R u32 Z1407 32),(R Z7078 u110 110),(R u32 Z1407 32),(R u32 Z1407 32)⟩,(R u57 (R u53 Z2524 53) 57),Z3746⟩,⟨⟨(R u68 Z574 68),Z5675,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u64 (R u32 Z1622 32) 64),(R Z7261 u110 110),(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,(R u126 (R u117 Z2788 117) 126),Z4274⟩,⟨⟨Z891,Z6497,Z891,Z891⟩,⟨Z1939,(R Z7508 u110 110),Z1939,Z1939⟩,(R u121 Z3038 121),Z5084⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5316 u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 Z1279 121),Z6926,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2267 u48 48),Z3577⟩,⟨⟨(R u68 Z371 68),Z5526,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1496 u125 125),(R Z7141 u110 110),(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2634,Z3799⟩,⟨⟨(R Z651 u79 79),(R Z5719 u103 103),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1729,(R Z7303 u110 110),Z1729,Z1729⟩,(R u64 Z2876 64),Z4384⟩,⟨⟨(R Z969 u87 87),(R Z6727 u110 110),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2003,(R Z7595 u116 116),Z2003,Z2003⟩,(R (R u126 (R (R Z3208 u110 110) u125 125) 126) u128 128),Z5134⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5362,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1341,(R Z6957 u116 116),Z1341,Z1341⟩,(R (R Z2345 u110 110) u125 125),Z3642⟩,⟨⟨(R u65 Z427 65),Z5551,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z7193,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,Z2690,Z3861⟩,⟨⟨(R u15 Z706 15),Z5778,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1816 u103 103),Z7424,(R Z1816 u103 103),(R Z1816 u103 103)⟩,(R u57 Z2927 57),(R Z4540 u103 103)⟩,⟨⟨(R u68 Z1010 68),Z6787,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u121 Z2112 121),Z7691,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3335,(R Z5162 u124 124)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5393,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1378,Z7006,Z1378,Z1378⟩,(R u112 Z2428 112),Z3713⟩,⟨⟨(R Z540 u79 79),Z5580,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u15 Z1573 15),Z7227,(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R u117 Z2744 117),Z4176⟩,⟨⟨(R u15 Z729 15),Z5859,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u68 Z1857 68),(R Z7457 u110 110),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z2955 57),(R Z4710 u124 124)⟩,⟨⟨Z1104,Z6853,Z1104,Z1104⟩,⟨Z2164,Z7724,Z2164,Z2164⟩,Z3418,(R Z5200 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16884 ok16884)
