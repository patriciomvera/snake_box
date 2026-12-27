import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s25028 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3391869) (lf 155659) (lf 155659)) (node (lf 90673421238059478307651620) (lf 8855401038958056620110) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793800333) (lf 8559982882616152113166) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927727) (lf 990900775847329862) (lf 7449927727) (lf 7449927727))) (node (node (lf 113261375774858) (lf 138552156323916) (lf 113261375774858) (lf 113261375774858)) (node (lf 12550856883) (lf 1022424877082640398) (lf 12550856883) (lf 12550856883)) (node (lf 1777753) (lf 8117396136133673811988) (lf 1777753) (lf 1777753)) (lf 1135043461982748852)) (node (node (lf 12416393367) (lf 7600977388355065577518) (lf 12416393367) (lf 12416393367)) (node (lf 1116994424628641944) (lf 124805307940896) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 6376054863) (lf 990874387702579222) (lf 6376054863) (lf 6376054863)) (lf 1729451534196801632)) (node (node (lf 125906229502117) (lf 119860458373196) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 124809334456400) (lf 1613893) (lf 1613893)) (node (lf 136905372803301) (lf 6936804525309719674918) (lf 136905372803301) (lf 136905372803301)) (lf 3547567))) (node (node (node (lf 598041) (lf 112161729380396) (lf 598041) (lf 598041)) (node (lf 8707709976289488486540) (lf 8265123247394833252438) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644899552838074382) (lf 7231916388498450808846) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7584194641)) (node (node (lf 11879456909) (lf 136354072559706) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447589) (lf 1130507970007253012) (lf 103916265447589) (lf 103916265447589)) (node (lf 1794139) (lf 8560280123490093989908) (lf 1794139) (lf 1794139)) (lf 136905641238713)) (node (node (lf 981886983751221386) (lf 102266661453876) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227824150620029098) (lf 1022413883576811558) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510288929) (lf 828746999200677914) (lf 6510288929) (lf 6510288929)) (lf 3162383)) (node (node (lf 127005875298467) (lf 123159664394326) (lf 127005875298467) (lf 127005875298467)) (node (lf 118211393151171) (lf 6493920523659648335884) (lf 118211393151171) (lf 118211393151171)) (node (lf 909387) (lf 8117450194722365145136) (lf 909387) (lf 909387)) (lf 3424597))) (node (node (node (lf 10403029131) (lf 125356405981236) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155279) (lf 9298276031209849946212) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728595) (lf 882783598598979598) (lf 1728595) (lf 1728595)) (lf 974899)) (node (node (lf 1220629) (lf 136355548954736) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 124804636737558) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332555817037) (lf 7010483406417541988374) (lf 53332555817037) (lf 53332555817037)) (lf 2056379)) (node (node (lf 6375563279) (lf 7600896327959819272246) (lf 6375563279) (lf 6375563279)) (node (lf 138551150198964) (lf 124806918438968) (lf 138551150198964) (lf 138551150198964)) (node (lf 1876069) (lf 990876586725834778) (lf 1876069) (lf 1876069)) (lf 3277089)) (node (node (lf 7046832169) (lf 138553498501216) (lf 7046832169) (lf 7046832169)) (node (lf 5973352521) (lf 792710506539778060) (lf 5973352521) (lf 5973352521)) (node (lf 1859755) (lf 8560136028093227171896) (lf 1859755) (lf 1859755)) (lf 3318163))) (node (node (node (lf 94567664820362) (lf 1671244) (lf 94567664820362) (lf 94567664820362)) (node (lf 132503030849681) (lf 1130512367516958732) (lf 132503030849681) (lf 132503030849681)) (node (lf 52232775721031) (lf 5903651739295679725588) (lf 52232775721031) (lf 52232775721031)) (lf 2007157)) (node (node (lf 963870386017198226) (lf 138550008840236) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1515577) (lf 137999044821018) (lf 1515577) (lf 1515577)) (node (lf 53332690034775) (lf 828744801116946454) (lf 53332690034775) (lf 53332690034775)) (lf 17114808558)) (node (node (lf 123156108083344) (lf 9298122883533751631926) (lf 123156108083344) (lf 123156108083344)) (node (lf 140200551866551) (lf 1130512371275055172) (lf 140200551866551) (lf 140200551866551)) (node (lf 131407277777095) (lf 87967239110688) (lf 131407277777095) (lf 131407277777095)) (lf 3424565)) (node (node (lf 11745468587) (lf 139654889193596) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 6493929531958414721038) (lf 13758980235) (lf 13758980235)) (node (lf 16175177957) (lf 8117540273311982485564) (lf 16175177957) (lf 16175177957)) (lf 3506539)))) (node (node (node (node (lf 1161964990027153418) (lf 3506557) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 103915460059301) (lf 8265123242996786741326) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062962225558880396) (lf 7010483402019495477262) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194343) (lf 990910671452045392) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288473615) (lf 123159127523406) (lf 3288473615) (lf 3288473615)) (node (lf 12550824083) (lf 137998239399950) (lf 12550824083) (lf 12550824083)) (node (lf 123709622509769) (lf 846758099175309332) (lf 123709622509769) (lf 123709622509769)) (lf 8523800663)) (node (node (lf 14563877013) (lf 8043708253324154880046) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550665754) (lf 1022413883442593828) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510338141) (lf 7231844337501482516506) (lf 6510338141) (lf 6510338141)) (lf 3514795)) (node (node (lf 1026919682631049378) (lf 131955086458956) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 112163609419970) (lf 16845094992) (lf 112163609419970) (lf 112163609419970)) (node (lf 136905372803241) (lf 855775194974240806) (lf 136905372803241) (lf 136905372803241)) (lf 3457357))) (node (node (node (lf 1646737) (lf 126455380754476) (lf 1646737) (lf 1646737)) (node (lf 34637904994347) (lf 9371972927815693402198) (lf 34637904994347) (lf 34637904994347)) (node (lf 130855776895118) (lf 792711606051405838) (lf 130855776895118) (lf 130855776895118)) (lf 7583965233)) (node (node (lf 1543675923) (lf 126458870415456) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 1022435872601735188) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584816600607743361050) (lf 6936669408524805292054) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 136905574121656)) (node (node (lf 4228128795) (lf 126455917625396) (lf 4228128795) (lf 4228128795)) (node (lf 9224227823600260169882) (lf 1022424878693253158) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709823844512) (lf 846761397710192666) (lf 123709823844512) (lf 123709823844512)) (lf 3277077)) (node (node (lf 1035927981128999074) (lf 136353804124246) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1035941177416278210) (lf 675616915288408076) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 614443) (lf 891809489551409200) (lf 614443) (lf 614443)) (lf 3473751))) (node (node (node (lf 11476787339) (lf 138550545711156) (lf 11476787339) (lf 11476787339)) (node (lf 8781442908838841073806) (lf 1130481581190922252) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698602707) (lf 972855590743834638) (lf 14698602707) (lf 14698602707)) (lf 111830139851395718072385586)) (node (node (lf 98966248267922) (lf 139654889193596) (lf 98966248267922) (lf 98966248267922)) (node (lf 101717107957927) (lf 124804636852246) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321741) (lf 720658410059857942) (lf 6510321741) (lf 6510321741)) (lf 139104664395965)) (node (node (lf 6375858199) (lf 117659958689846) (lf 6375858199) (lf 6375858199)) (node (lf 1564735) (lf 1130507972691607612) (lf 1564735) (lf 1564735)) (node (lf 107598678076771388835266596) (lf 792721500716531744) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260709)) (node (node (lf 12416524455) (lf 136354743648356) (lf 12416524455) (lf 12416524455)) (node (lf 14564270279) (lf 882782499087351820) (lf 14564270279) (lf 14564270279)) (node (lf 9224444023323630321834) (lf 8117450199120411656248) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3424613))) (node (node (node (lf 1171471) (lf 1835104) (lf 1171471) (lf 1171471)) (node (lf 1080961229026328744) (lf 124803965763596) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 103367511432038939215151174) (lf 7969687075554907602964) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8389566565)) (node (node (lf 1677910037) (lf 9297978763947629002798) (lf 1677910037) (lf 1677910037)) (node (lf 11511308765289750265880) (lf 1022413883174158368) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332690001999) (lf 7969840199041750106134) (lf 53332690001999) (lf 53332690001999)) (lf 140204511707326)) (node (node (lf 12013838499) (lf 9372080996614564446262) (lf 12013838499) (lf 12013838499)) (node (lf 1144019321196298414) (lf 1022438074846249028) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1071983720075411622) (lf 990879885260718112) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3178809)) (node (node (lf 11745452195) (lf 9371873843126332932172) (lf 11745452195) (lf 11745452195)) (node (lf 14698504387) (lf 7231799294908138962958) (lf 14698504387) (lf 14698504387)) (node (lf 16980484325) (lf 891817186132803646) (lf 16980484325) (lf 16980484325)) (lf 3359091)))) (node (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (node (lf 103915728511117) (lf 9298167932724164952142) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535523139655) (lf 720654012013346830) (lf 44535523139655) (lf 44535523139655)) (node (lf 17114718439) (lf 127550328914000) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957261) (lf 138552290541646) (lf 5435957261) (lf 5435957261)) (node (lf 33538930286629) (lf 137998239514638) (lf 33538930286629) (lf 33538930286629)) (node (lf 136903762043033) (lf 8560136008302017871892) (lf 136903762043033) (lf 136903762043033)) (lf 7986667575)) (node (node (lf 1269787) (lf 9371873826633658515502) (lf 1269787) (lf 1269787)) (node (lf 105016045559987) (lf 1022421580024102948) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510338081) (lf 8560036932408750424090) (lf 6510338081) (lf 6510338081)) (lf 3211529)) (node (node (lf 56628003266595) (lf 117661569302606) (lf 56628003266595) (lf 56628003266595)) (node (lf 125358017413317) (lf 1044959922616074328) (lf 125358017413317) (lf 125358017413317)) (node (lf 9150634525732254580904) (lf 846773493277622320) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3457359))) (node (node (node (lf 109962438312080) (lf 100067235512366) (lf 109962438312080) (lf 109962438312080)) (node (lf 34637770711055) (lf 9298167939321234718810) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192783) (lf 846754800640425998) (lf 62128917192783) (lf 62128917192783)) (lf 132507124990184)) (node (node (lf 12013707411) (lf 131956697071716) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 1022405086409916438) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510733373595) (lf 693636811356061718) (lf 121510733373595) (lf 121510733373595)) (lf 2056315)) (node (node (lf 6375612439) (lf 139650057355316) (lf 6375612439) (lf 6375612439)) (node (lf 68723570860077) (lf 1022418282294476848) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709823844512) (lf 855768597904474138) (lf 123709823844512) (lf 123709823844512)) (lf 3293463)) (node (node (lf 2751782949) (lf 131956025983066) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 6493974566855176880140) (lf 1646665) (lf 1646665)) (node (lf 2056429) (lf 96763332132912) (lf 2056429) (lf 2056429)) (lf 3277145))) (node (node (node (lf 7453250302387237781643) (lf 131953610063926) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688749) (lf 1022405085738827788) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569875) (lf 972855591146553358) (lf 14698569875) (lf 14698569875)) (lf 2007219)) (node (node (lf 5838675991) (lf 112161729380396) (lf 5838675991) (lf 5838675991)) (node (lf 101717107859607) (lf 1130491477735243802) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218715) (lf 7010555464011580047382) (lf 139103322218715) (lf 139103322218715)) (lf 1139548161054572732)) (node (node (lf 10551960982613844508686) (lf 131953610063926) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 4228341807) (lf 1022435875286089788) (lf 4228341807) (lf 4228341807)) (node (lf 134706081079461) (lf 828750298675085344) (lf 134706081079461) (lf 134706081079461)) (lf 3440941)) (node (node (lf 15637749925) (lf 136354877866086) (lf 15637749925) (lf 15637749925)) (node (lf 15638143177) (lf 990868890144440332) (lf 15638143177) (lf 15638143177)) (node (lf 7584194637) (lf 7231979464182001549372) (lf 7584194637) (lf 7584194637)) (lf 3424615))) (node (node (node (lf 96216999387275) (lf 2031736) (lf 96216999387275) (lf 96216999387275)) (node (lf 1466419) (lf 1022401787338113038) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 747678907372978196) (lf 119311441748119) (lf 119311441748119)) (lf 7852564533)) (node (node (lf 2214797333) (lf 119858445107246) (lf 2214797333) (lf 2214797333)) (node (lf 136901614297269) (lf 1130507970812559392) (lf 136901614297269) (lf 136901614297269)) (node (lf 8523620447) (lf 882787995705966614) (lf 8523620447) (lf 8523620447)) (lf 8523817073)) (node (node (lf 1351717) (lf 126456320278586) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 138001997496390) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498697) (lf 7010609514903689986084) (lf 57731273498697) (lf 57731273498697)) (lf 3309881)) (node (node (lf 12550758539) (lf 8855473095452583051340) (lf 12550758539) (lf 12550758539)) (node (lf 51132727140421) (lf 8559964868217642598414) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980484269) (lf 8560280146579838173246) (lf 16980484269) (lf 16980484269)) (lf 3506547)))) (node (node (node (node (lf 204817) (lf 3211649) (lf 204817) (lf 204817)) (node (lf 130304812884109) (lf 9371972923417646891086) (lf 130304812884109) (lf 130304812884109)) (node (lf 52232238784527) (lf 747675608838094862) (lf 52232238784527) (lf 52232238784527)) (lf 17114718383)) (node (node (lf 9731956877) (lf 139652339056726) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337380) (lf 1022408384810631188) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1008925627905540248) (lf 891794096388620308) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 8121032761)) (node (node (lf 102264984453258) (lf 9371981913024715604014) (lf 102264984453258) (lf 102264984453258)) (node (lf 103916399648923) (lf 124805576261668) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555735073) (lf 8117360110635189665818) (lf 53332555735073) (lf 53332555735073)) (lf 3326217)) (node (node (lf 10847144912192706764834) (lf 136353267253326) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 56630687948871) (lf 5682236762817187397644) (lf 56630687948871) (lf 56630687948871)) (node (lf 893027) (lf 855780692532379696) (lf 893027) (lf 893027)) (lf 3244369))) (node (node (node (lf 2885787659) (lf 1474612) (lf 2885787659) (lf 2885787659)) (node (lf 91277957943849737030778894) (lf 9298239996915272777818) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 101553901283135817486237712) (lf 855762000834707470) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 132507124957360)) (node (node (lf 14161207443) (lf 131956831289446) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 1022420479572934678) (lf 1499191) (lf 1499191)) (node (lf 9224362949183415074970) (lf 8559982887014198624278) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1007675)) (node (node (lf 1812127759) (lf 8412643138097551884340) (lf 1812127759) (lf 1812127759)) (node (lf 139100906021037) (lf 1044959919931719728) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876195) (lf 990876586591518746) (lf 1876195) (lf 1876195)) (lf 3490079)) (node (node (lf 3288670245) (lf 125359358771296) (lf 3288670245) (lf 3288670245)) (node (lf 7047028807) (lf 7305703363693911605260) (lf 7047028807) (lf 7047028807)) (node (lf 2056431) (lf 1044931877553291312) (lf 2056431) (lf 2056431)) (lf 3440987))) (node (node (node (lf 9887797121270329483274) (lf 125356808634426) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11216124826914660876304) (lf 1022420478901846028) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5973254165) (lf 5903633724897170210836) (lf 5973254165) (lf 5973254165)) (lf 1859795)) (node (node (lf 118207768879251) (lf 125355869110316) (lf 118207768879251) (lf 118207768879251)) (node (lf 855785096552530070) (lf 1022425977399590938) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 123160135155916) (lf 8117360108436166410262) (lf 123160135155916) (lf 123160135155916)) (lf 8523800687)) (node (node (lf 123156108083344) (lf 9298077847537477845046) (lf 123156108083344) (lf 123156108083344)) (node (lf 69823216672815) (lf 138001460625470) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731273252903) (lf 855771896439357472) (lf 57731273252903) (lf 57731273252903)) (lf 3522863)) (node (node (lf 8560118009301034123428) (lf 138554572243056) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107553867) (lf 666610815545278478) (lf 6107553867) (lf 6107553867)) (node (lf 7315693613) (lf 882808887366418492) (lf 7315693613) (lf 7315693613)) (lf 3309929))) (node (node (node (lf 95667176464522) (lf 119860458373196) (lf 95667176464522) (lf 95667176464522)) (node (lf 12282405043) (lf 1022408384407977998) (lf 12282405043) (lf 12282405043)) (node (lf 118761685926038) (lf 8560081965106489327636) (lf 118761685926038) (lf 118761685926038)) (lf 16712114357)) (node (node (lf 5972959257) (lf 131953073193006) (lf 5972959257) (lf 5972959257)) (node (lf 136901614280857) (lf 124805307826208) (lf 136901614280857) (lf 136901614280857)) (node (lf 69825364451407) (lf 990874387568263190) (lf 69825364451407) (lf 69825364451407)) (lf 8389599329)) (node (node (lf 125905692565667) (lf 139650460008506) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624729795) (lf 138001997611078) (lf 13624729795) (lf 13624729795)) (node (lf 132506789404901) (lf 8117423166527531106340) (lf 132506789404901) (lf 132506789404901)) (lf 3473723)) (node (node (lf 33538393350181) (lf 9298239989218691383372) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114947140) (lf 7231817309306648477710) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584211023) (lf 1044942872669454404) (lf 7584211023) (lf 7584211023)) (lf 3449251))))) (node (node (node (node (node (lf 548875) (lf 3416479) (lf 548875) (lf 548875)) (node (lf 97318390292645) (lf 9150548944137946316878) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629901) (lf 6493974567954688507918) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735119) (lf 108857960038470) (lf 8523735119) (lf 8523735119))) (node (node (lf 1187857) (lf 139651667968076) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 1130511268139532302) (lf 12282388643) (lf 12282388643)) (node (lf 6510288983) (lf 8560117993903508357140) (lf 6510288983) (lf 6510288983)) (lf 8523817079)) (node (node (lf 14563877015) (lf 8265060175009817395246) (lf 14563877015) (lf 14563877015)) (node (lf 1116994424494424216) (lf 137999447474208) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 8523604055) (lf 1044917583902130198) (lf 8523604055) (lf 8523604055)) (lf 1729450434685173856)) (node (node (lf 810742502202319010) (lf 123158993305676) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 6778626117) (lf 138003473989712) (lf 6778626117) (lf 6778626117)) (node (lf 136904835899593) (lf 7010609516003201613862) (lf 136904835899593) (lf 136904835899593)) (lf 3162439))) (node (node (node (lf 1188989886728962064) (lf 113261241024556) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 8707709974640019669132) (lf 9298140915524447191126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130855776895174) (lf 7305703364793423233038) (lf 130855776895174) (lf 130855776895174)) (lf 7584161873)) (node (node (lf 11879587985) (lf 138553095848026) (lf 11879587985) (lf 11879587985)) (node (lf 103916265447573) (lf 1022424877485293588) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232909840411) (lf 5903651740395191353366) (lf 52232909840411) (lf 52232909840411)) (lf 136905641107641)) (node (node (lf 981886983751221386) (lf 112162266251316) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227824150620029082) (lf 1022418281623388198) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510223393) (lf 7969822186842263846938) (lf 6510223393) (lf 6510223393)) (lf 3211535)) (node (node (lf 127005875364007) (lf 125358687682646) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007486173379) (lf 666609716033650700) (lf 127007486173379) (lf 127007486173379)) (node (lf 909355) (lf 882802290296651824) (lf 909355) (lf 909355)) (lf 3473749))) (node (node (node (lf 11476770955) (lf 126455917625396) (lf 11476770955) (lf 11476770955)) (node (lf 131403519221903) (lf 9298276032309361573990) (lf 131403519221903) (lf 131403519221903)) (node (lf 712787) (lf 891790796914212878) (lf 712787) (lf 712787)) (lf 811091)) (node (node (lf 1243022086067363858) (lf 138554572243056) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 93696104730989123407855654) (lf 137998776270870) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6241869901) (lf 7231844335302459260950) (lf 6241869901) (lf 6241869901)) (lf 2072701)) (node (node (lf 6375858203) (lf 7896044233139708969014) (lf 6375858203) (lf 6375858203)) (node (lf 138551150198956) (lf 1022435875017654328) (lf 138551150198956) (lf 138551150198956)) (node (lf 57731139018789) (lf 1044919782925385754) (lf 57731139018789) (lf 57731139018789)) (lf 3293473)) (node (node (lf 7046897705) (lf 139653010145376) (lf 7046897705) (lf 7046897705)) (node (lf 7047094345) (lf 8560081960708442816524) (lf 7047094345) (lf 7047094345)) (node (lf 2056395) (lf 8117423177522647384120) (lf 2056395) (lf 2056395)) (lf 3514795))) (node (node (node (lf 112159850864778) (lf 1687630) (lf 112159850864778) (lf 112159850864778)) (node (lf 132503030833321) (lf 124803965648908) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232775720983) (lf 6493947549655459119124) (lf 52232775720983) (lf 52232775720983)) (lf 8121131109)) (node (node (lf 117659959230615) (lf 9298077842039919706156) (lf 117659959230615) (lf 117659959230615)) (node (lf 66524279136309) (lf 1044959918455324698) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332690034767) (lf 7010609507207108591638) (lf 53332690034767) (lf 53332690034767)) (lf 140204511707326)) (node (node (lf 2617548835) (lf 9150611981338590085174) (lf 2617548835) (lf 2617548835)) (node (lf 140200551866543) (lf 124807723745348) (lf 140200551866543) (lf 140200551866543)) (node (lf 128108608413863) (lf 1044923081460154400) (lf 128108608413863) (lf 128108608413863)) (lf 3424567)) (node (node (lf 11611234467) (lf 7896134317226884448332) (lf 11611234467) (lf 11611234467)) (node (lf 13893198019) (lf 6789077437138304417806) (lf 13893198019) (lf 13893198019)) (node (lf 16980517101) (lf 972880879913992252) (lf 16980517101) (lf 16980517101)) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 103915460059277) (lf 8855419053356566134862) (lf 103915460059277) (lf 103915460059277)) (node (lf 1062970472097464460) (lf 7231844330904412749838) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114734831) (lf 118753564754000) (lf 17114734831) (lf 17114734831))) (node (node (lf 5435957263) (lf 125358150811726) (lf 5435957263) (lf 5435957263)) (node (lf 6863008549520194945170) (lf 1130522263255973902) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 136904298930391) (lf 7969840197942238478356) (lf 136904298930391) (lf 136904298930391)) (lf 8523800631)) (node (node (lf 12416458905) (lf 8265069182209072152622) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550600218) (lf 1022418281489170468) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332690018385) (lf 720660608143589402) (lf 53332690018385) (lf 53332690018385)) (lf 3547567)) (node (node (lf 1026919682631073957) (lf 136353133035596) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1026932878649893058) (lf 127558583386192) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9150666052579048063176) (lf 891803991993270310) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3490125))) (node (node (node (lf 1384601) (lf 136350985551916) (lf 1384601) (lf 1384601)) (node (lf 34637904994343) (lf 9298194958719975735382) (lf 34637904994343) (lf 34637904994343)) (node (lf 130855776862350) (lf 8560081961807954444302) (lf 130855776862350) (lf 130855776862350)) (lf 111225344864161882050265136)) (node (node (lf 1812111379) (lf 131956428636256) (lf 1812111379) (lf 1812111379)) (node (lf 103915996881045) (lf 124804502634516) (lf 103915996881045) (lf 103915996881045)) (node (lf 104576584825607806998102042) (lf 7010456384819777716246) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 136905573990584)) (node (node (lf 6375612443) (lf 131953475846196) (lf 6375612443) (lf 6375612443)) (node (lf 1548349) (lf 124805710479398) (lf 1548349) (lf 1548349)) (node (lf 123709823844512) (lf 846761398649716762) (lf 123709823844512) (lf 123709823844512)) (lf 3162391)) (node (node (lf 1035927981531660455) (lf 138552827412566) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1035945575462789314) (lf 675616916227932172) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 109412288176133264657432618) (lf 8560181059691454447664) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3490135))) (node (node (node (lf 13624270987) (lf 139650057355316) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651726) (lf 1022398488668962828) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134467) (lf 990869989521752078) (lf 14430134467) (lf 14430134467)) (lf 2056437)) (node (node (lf 12080816274) (lf 95669054717996) (lf 12080816274) (lf 12080816274)) (node (lf 101717107957911) (lf 137998776385558) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389402717) (lf 8560009908611962896406) (lf 8389402717) (lf 8389402717)) (lf 139104127525053)) (node (node (lf 6375858191) (lf 119858981978166) (lf 6375858191) (lf 6375858191)) (node (lf 34638576148527) (lf 1022424880169648188) (lf 34638576148527) (lf 34638576148527)) (node (lf 130307766132933) (lf 8117360113933724549152) (lf 130307766132933) (lf 130307766132933)) (lf 3162407)) (node (node (lf 15637749927) (lf 138553766936676) (lf 15637749927) (lf 15637749927)) (node (lf 15638012103) (lf 76972122832908) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 8117540271112959230008) (lf 1941613) (lf 1941613)) (lf 3457381))) (node (node (node (lf 3154239499) (lf 1867876) (lf 3154239499) (lf 3154239499)) (node (lf 1080961229026328720) (lf 1044959917515800588) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103367511432038939215151126) (lf 693635712783958036) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1024117)) (node (node (lf 2214797335) (lf 102266258800686) (lf 2214797335) (lf 2214797335)) (node (lf 11511308765289616048152) (lf 1022418281220735008) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825498701911) (lf 846759199626461206) (lf 69825498701911) (lf 69825498701911)) (lf 8523849849)) (node (node (lf 11476983971) (lf 113262180548666) (lf 11476983971) (lf 11476983971)) (node (lf 139650796044470) (lf 124807723860036) (lf 139650796044470) (lf 139650796044470)) (node (lf 1908841) (lf 1044923081460269088) (lf 1908841) (lf 1908841)) (lf 3211577)) (node (node (lf 12550791339) (lf 8265123241897275113548) (lf 12550791339) (lf 12550791339)) (node (lf 14698504331) (lf 675618014800035854) (lf 14698504331) (lf 14698504331)) (node (lf 15906676941) (lf 972881979022901310) (lf 15906676941) (lf 15906676941)) (lf 3391859)))) (node (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (node (lf 130304812916909) (lf 9371954909019137376334) (lf 130304812916909) (lf 130304812916909)) (node (lf 52232238784583) (lf 8560009904213916385294) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040911055) (lf 8560280160873489334360) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288604689) (lf 139651802185806) (lf 3288604689) (lf 3288604689)) (node (lf 33538930286613) (lf 1044959917650018318) (lf 33538930286613) (lf 33538930286613)) (node (lf 136904298930377) (lf 8117423157731438084116) (lf 136904298930377) (lf 136904298930377)) (lf 2039929)) (node (node (lf 6107389979) (lf 9298122879135705120814) (lf 6107389979) (lf 6107389979)) (node (lf 105016045559979) (lf 1130507971080994852) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510321753) (lf 6789194537325686030362) (lf 6510321753) (lf 6510321753)) (lf 3227913)) (node (node (lf 56628540203047) (lf 123159127523406) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 1044959922884509788) (lf 1630279) (lf 1630279)) (node (lf 9150666052579047833768) (lf 8560136023695180660784) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3490127))) (node (node (node (lf 1138699) (lf 1425454) (lf 1138699) (lf 1138699)) (node (lf 91276186993368266130636814) (lf 9371954915616207143002) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62127843418185) (lf 846754801579950094) (lf 62127843418185) (lf 62127843418185)) (lf 1085498367919587504)) (node (node (lf 14161191059) (lf 136354743648356) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 1022407285433204758) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1126020867820241098) (lf 7969687076654419230742) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 1024123)) (node (node (lf 4228128783) (lf 7600977391653600460852) (lf 4228128783) (lf 4228128783)) (node (lf 68723570810925) (lf 1022424879364341808) (lf 68723570810925) (lf 68723570810925)) (node (lf 1859683) (lf 882790194729222170) (lf 1859683) (lf 1859683)) (lf 3326231)) (node (node (lf 3288670247) (lf 136354072559706) (lf 3288670247) (lf 3288670247)) (node (lf 4899528773) (lf 720652911562194956) (lf 4899528773) (lf 4899528773)) (node (lf 1941707) (lf 972874282844225584) (lf 1941707) (lf 1941707)) (lf 3342681))) (node (node (node (lf 1155085) (lf 138550679928886) (lf 1155085) (lf 1155085)) (node (lf 11215841098488869093392) (lf 1022408384273760268) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 981902380672499858) (lf 990869989656068110) (lf 981902380672499858) (lf 981902380672499858)) (lf 2056419)) (node (node (lf 5838659603) (lf 117659287601196) (lf 5838659603) (lf 5838659603)) (node (lf 105015642841239) (lf 1022407285701640218) (lf 105015642841239) (lf 105015642841239)) (node (lf 139103053766861) (lf 7231916392896497319958) (lf 139103053766861) (lf 139103053766861)) (lf 1139548160517701820)) (node (node (lf 1318945) (lf 136351656640566) (lf 1318945) (lf 1318945)) (node (lf 69823216705583) (lf 124807186989116) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074085041039229124) (lf 846764697184600096) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457325)) (node (node (lf 12416589993) (lf 138553901154406) (lf 12416589993) (lf 12416589993)) (node (lf 1663051) (lf 5682263785514463297550) (lf 1663051) (lf 1663051)) (node (lf 7584194605) (lf 855787289602146364) (lf 7584194605) (lf 7584194605)) (lf 3457383))) (node (node (node (lf 113809185431691) (lf 2064508) (lf 113809185431691) (lf 113809185431691)) (node (lf 3691421747) (lf 1130488178395004942) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 7010555462912068419604) (lf 119311441649815) (lf 119311441649815)) (lf 958517)) (node (node (lf 3825410069) (lf 123156980039726) (lf 3825410069) (lf 3825410069)) (node (lf 136901614297257) (lf 1022424878290599968) (lf 136901614297257) (lf 136901614297257)) (node (lf 52232909938767) (lf 882787996645490710) (lf 52232909938767) (lf 52232909938767)) (lf 8523817057)) (node (node (lf 55528894341157) (lf 131953878499386) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356277955) (lf 1022435875957178438) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642343) (lf 846766895268331556) (lf 66528037642343) (lf 66528037642343)) (lf 3359035)) (node (node (lf 1417261) (lf 9150621000632472748108) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 5903651735997144842254) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 891820483728162884) (lf 15906480301) (lf 15906480301)) (lf 3539315)))) (node (node (node (node (lf 335889) (lf 3277185) (lf 335889) (lf 335889)) (node (lf 6936768500368374268044) (lf 9298194954321929224270) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232104501263) (lf 8117315068041846112270) (lf 52232104501263) (lf 52232104501263)) (lf 16040714415)) (node (node (lf 10805715087) (lf 123159932829786) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447603) (lf 1022413882368851988) (lf 103916265447603) (lf 103916265447603)) (node (lf 1117015867454570648) (lf 972858889278717972) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 8120901689)) (node (node (lf 119857170497674) (lf 9298239972726016966702) (lf 119857170497674) (lf 119857170497674)) (node (lf 103916399583387) (lf 1022435873675477028) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321697) (lf 792718203121172506) (lf 6510321697) (lf 6510321697)) (lf 3195149)) (node (node (lf 127005875314855) (lf 138552290541646) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027664488512367419458) (lf 7231763265011608305676) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 893003) (lf 7305793455477668479024) (lf 893003) (lf 893003)) (lf 3260753))) (node (node (node (lf 5033271307) (lf 112162266251316) (lf 5033271307) (lf 5033271307)) (node (lf 97318524510351) (lf 9372081016405773746266) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553901350691461298487312) (lf 7305793436785970806798) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 132506990739632)) (node (node (lf 12013756563) (lf 136354877866086) (lf 12013756563) (lf 12013756563)) (node (lf 34638441930791) (lf 1130506870629826582) (lf 34638441930791) (lf 34638441930791)) (node (lf 1126020317460381850) (lf 6493974572352735019030) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2072827)) (node (node (lf 4228079639) (lf 8412724202890844700724) (lf 4228079639) (lf 4228079639)) (node (lf 139100905971885) (lf 1022420481854636088) (lf 139100905971885) (lf 139100905971885)) (node (lf 1892579) (lf 84668704227354) (lf 1892579) (lf 1892579)) (lf 3522847)) (node (node (lf 3825541157) (lf 126458870415456) (lf 3825541157) (lf 3825541157)) (node (lf 5436416069) (lf 792710505600253964) (lf 5436416069) (lf 5436416069)) (node (lf 1958091) (lf 7010609525898806263864) (lf 1958091) (lf 1958091)) (lf 3473755))) (node (node (node (lf 112709673787531) (lf 131953878499386) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318524526737) (lf 1022421578413490188) (lf 97318524526737) (lf 97318524526737)) (node (lf 6241689621) (lf 6493929535256949604372) (lf 6241689621) (lf 6241689621)) (lf 1859763)) (node (node (lf 118209782145171) (lf 126455380754476) (lf 118209782145171) (lf 118209782145171)) (node (lf 828762948696850582) (lf 124804905173018) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 138553499295962) (lf 792716004097916950) (lf 138553499295962) (lf 138553499295962)) (lf 8523800639)) (node (node (lf 15033704600) (lf 9298086854736732602422) (lf 15033704600) (lf 15033704600)) (node (lf 8523341879) (lf 138001460740158) (lf 8523341879) (lf 8523341879)) (node (lf 108203214782563847118798918) (lf 882793494203629600) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211569)) (node (node (lf 3154485291) (lf 139654083887216) (lf 3154485291) (lf 3154485291)) (node (lf 13893214411) (lf 666610816484802574) (lf 13893214411) (lf 13893214411)) (node (lf 8389501005) (lf 7969885255928744820796) (lf 8389501005) (lf 8389501005)) (lf 3359083))) (node (node (node (lf 113259362508938) (lf 123158993305676) (lf 113259362508938) (lf 113259362508938)) (node (lf 12550840499) (lf 1022413881966198798) (lf 12550840499) (lf 12550840499)) (node (lf 972895731106496662) (lf 7231952420594004721684) (lf 972895731106496662) (lf 972895731106496662)) (lf 16980549861)) (node (node (lf 5973155865) (lf 136351119769646) (lf 5973155865) (lf 5973155865)) (node (lf 833265998702641304) (lf 137999447359520) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6376087631) (lf 82469680971798) (lf 6376087631) (lf 6376087631)) (lf 8389533793)) (node (node (lf 125906229436579) (lf 9150548933142830039098) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161600707) (lf 1044959921408114758) (lf 14161600707) (lf 14161600707)) (node (lf 136904835916005) (lf 990882084283973668) (lf 136904835916005) (lf 136904835916005)) (lf 3506491)) (node (node (lf 26941055082509) (lf 9372081008709192351820) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947084) (lf 693632413309550606) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584210991) (lf 972885277960503364) (lf 7584210991) (lf 7584210991)) (lf 3187075))))) (node (node (node (node (node (lf 286739) (lf 3441021) (lf 286739) (lf 286739)) (node (lf 103915728511147) (lf 9298122896727891165262) (lf 103915728511147) (lf 103915728511147)) (node (lf 1062970472097464516) (lf 6789122473134578204686) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8523735087) (lf 972886377472131142) (lf 8523735087) (lf 8523735087))) (node (node (lf 1140973581) (lf 117661569302606) (lf 1140973581) (lf 1140973581)) (node (lf 12282388627) (lf 1130512367651176462) (lf 12282388627) (lf 12282388627)) (node (lf 8120901719) (lf 7010609506107596963860) (lf 8120901719) (lf 8120901719)) (lf 8121147447)) (node (node (lf 10805780629) (lf 8855355985369596788782) (lf 10805780629) (lf 10805780629)) (node (lf 1531963) (lf 1044959918857977888) (lf 1531963) (lf 1531963)) (node (lf 8523604047) (lf 6493974574551758274586) (lf 8523604047) (lf 8523604047)) (lf 3162371)) (node (node (lf 1026915284316102818) (lf 125358016593996) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 125907840311491) (lf 6644547664) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835899561) (lf 846767995719483430) (lf 136904835899561) (lf 136904835899561)) (lf 3342663))) (node (node (node (lf 1253521) (lf 117659287601196) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488437388) (lf 9371927891819419615318) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 113813011087502) (lf 792711605111881742) (lf 113813011087502) (lf 113813011087502)) (lf 7584161841)) (node (node (lf 792721505079378060) (lf 139652607492186) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 101716973625493) (lf 1022425976996937748) (lf 101716973625493) (lf 101716973625493)) (node (lf 104576584825608357357961290) (lf 6493947550754970746902) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 136904835801273)) (node (node (lf 2214813719) (lf 123157382692916) (lf 2214813719) (lf 2214813719)) (node (lf 9224227824150619963546) (lf 1022421580158320678) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890961569) (lf 828747000140202010) (lf 123709890961569) (lf 123709890961569)) (lf 3178773)) (node (node (lf 819750800968704162) (lf 126458199326806) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 127008023109831) (lf 5682272791614206427148) (lf 127008023109831) (lf 127008023109831)) (node (lf 811083) (lf 8560172052492199690288) (lf 811083) (lf 811083)) (lf 3490133))) (node (node (node (lf 13624254603) (lf 131953475846196) (lf 13624254603) (lf 13624254603)) (node (lf 105015105872015) (lf 9372081023002843512934) (lf 105015105872015) (lf 105015105872015)) (node (lf 745555) (lf 8117459183229922230286) (lf 745555) (lf 745555)) (lf 811059)) (node (node (lf 98966248267922) (lf 138555109113976) (lf 98966248267922) (lf 98966248267922)) (node (lf 93696104730988573316399126) (lf 1022435872735952918) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389369947) (lf 720658409120333846) (lf 8389369947) (lf 8389369947)) (lf 8389369917)) (node (node (lf 4228046863) (lf 9150422830154240180278) (lf 4228046863) (lf 4228046863)) (node (lf 1135011022429913260) (lf 124806918553656) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 107598678076773038304280644) (lf 6936768493214165762080) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178789)) (node (node (lf 11342766245) (lf 126459138850916) (lf 11342766245) (lf 11342766245)) (node (lf 7047159881) (lf 846753702068322316) (lf 7047159881) (lf 7047159881)) (node (lf 2056363) (lf 855785090578890808) (lf 2056363) (lf 2056363)) (lf 3375461))) (node (node (node (lf 112161729912970) (lf 1753174) (lf 112161729912970) (lf 112161729912970)) (node (lf 132503030833297) (lf 1022435872064864268) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106488855) (lf 6789095454835348815892) (lf 48934106488855) (lf 48934106488855)) (lf 991349)) (node (node (lf 117659959222418) (lf 98967723868206) (lf 117659959222418) (lf 117659959222418)) (node (lf 11511025036863824265240) (lf 1022407286104293408) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 69825498701915) (lf 7305757412386998288406) (lf 69825498701915) (lf 69825498701915)) (lf 17114808510)) (node (node (lf 11208532131) (lf 9150620988537844842550) (lf 11208532131) (lf 11208532131)) (node (lf 140200551833775) (lf 1022435875822960708) (lf 140200551833775) (lf 140200551833775)) (node (lf 1071984270166999238) (lf 8117540257918819696672) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3473719)) (node (node (lf 12550774955) (lf 8855365009061525962828) (lf 12550774955) (lf 12550774955)) (node (lf 14698537163) (lf 6936651389728249266190) (lf 14698537163) (lf 14698537163)) (node (lf 16175177933) (lf 8117450202418946539582) (lf 16175177933) (lf 16175177933)) (lf 3457393)))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 103915728511141) (lf 9298140911126400680014) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062970472097415308) (lf 720654011073822734) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194319) (lf 120952588042320) (lf 16175194319) (lf 16175194319))) (node (node (lf 2214731789) (lf 126457662455886) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 1022438071222370318) (lf 1482805) (lf 1482805)) (node (lf 123709622509721) (lf 8117414150532183326740) (lf 123709622509721) (lf 123709622509721)) (lf 7986798679)) (node (node (lf 14563942553) (lf 8855364992568851546158) (lf 14563942553) (lf 14563942553)) (node (lf 94905178115550791936065562) (lf 1022420480512458788) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510338137) (lf 720660609083113498) (lf 6510338137) (lf 6510338137)) (lf 3383707)) (node (node (lf 1368103) (lf 138552156323916) (lf 1368103) (lf 1368103)) (node (lf 125357748953282) (lf 1022438076188426328) (lf 125357748953282) (lf 125357748953282)) (node (lf 9150666052579048063144) (lf 91265773994022) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3408207))) (node (node (node (lf 1646745) (lf 138550008840236) (lf 1646745) (lf 1646745)) (node (lf 26941189316623) (lf 9371981935014948159574) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412365) (lf 828740402130911246) (lf 53331750412365) (lf 53331750412365)) (lf 132507192074417)) (node (node (lf 10134659219) (lf 138553498501216) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 1044959918052671508) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510733439179) (lf 7231817313704694988822) (lf 121510733439179) (lf 121510733439179)) (lf 1121530463204868280)) (node (node (lf 2214780943) (lf 136351522422836) (lf 2214780943) (lf 2214780943)) (node (lf 33539064504365) (lf 1022435873809694758) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101296800) (lf 7231979445490303877146) (lf 15101296800) (lf 15101296800)) (lf 3211543)) (node (node (lf 1035927981531652258) (lf 139652339056726) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1035945575865450695) (lf 7010456379322219577356) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1958125) (lf 972874282441506864) (lf 1958125) (lf 1958125)) (lf 3211609))) (node (node (node (lf 11476885643) (lf 102266795671606) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 1022399588180606988) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 78071634460686) (lf 14430134419) (lf 14430134419)) (lf 2007267)) (node (node (lf 12080840853) (lf 98967589650476) (lf 12080840853) (lf 12080840853)) (node (lf 105015777091751) (lf 1044959918186889238) (lf 105015777091751) (lf 105015777091751)) (node (lf 8389369933) (lf 6936723451720333836310) (lf 8389369933) (lf 8389369933)) (lf 1139548161054703836)) (node (node (lf 10551816850932691550222) (lf 123157516910646) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 4228341815) (lf 1022425979681292348) (lf 4228341815) (lf 4228341815)) (node (lf 134705812644005) (lf 792721501656055840) (lf 134705812644005) (lf 134705812644005)) (lf 3211559)) (node (node (lf 11879653541) (lf 139653278580836) (lf 11879653541) (lf 11879653541)) (node (lf 14564270277) (lf 1044912086343876620) (lf 14564270277) (lf 14564270277)) (node (lf 7584194661) (lf 972878680890736696) (lf 7584194661) (lf 7584194661)) (lf 3506533))) (node (node (node (lf 5301985295) (lf 1884262) (lf 5301985295) (lf 5301985295)) (node (lf 1080961229026295952) (lf 1022398488803180558) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 103367511432038389123694614) (lf 6789122476433113088020) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8389566517)) (node (node (lf 3825410071) (lf 113261375242286) (lf 3825410071) (lf 3825410071)) (node (lf 101717107974313) (lf 1022420480244023328) (lf 101717107974313) (lf 101717107974313)) (node (lf 69825498701903) (lf 855766397941694486) (lf 69825498701903) (lf 69825498701903)) (lf 8523849841)) (node (node (lf 12013854883) (lf 117660227125306) (lf 12013854883) (lf 12013854883)) (node (lf 139650796044462) (lf 1044959921273897028) (lf 139650796044462) (lf 139650796044462)) (node (lf 62129454243941) (lf 792723700679311396) (lf 62129454243941) (lf 62129454243941)) (lf 3227961)) (node (node (lf 11745452171) (lf 9298140910026889052236) (lf 11745452171) (lf 11745452171)) (node (lf 8043708269824413548682) (lf 8117243010447808053262) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676909) (lf 104459913527358) (lf 15906676909) (lf 15906676909)) (lf 3424627)))) (node (node (node (node (lf 1597603) (lf 3506559) (lf 1597603) (lf 1597603)) (node (lf 130304007577741) (lf 8855464089352839921742) (lf 130304007577741) (lf 130304007577741)) (node (lf 61028331806791) (lf 6936723447322287325198) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040911023) (lf 1044953867785846872) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436088337) (lf 131955757547606) (lf 5436088337) (lf 5436088337)) (node (lf 31339638464533) (lf 1022405086275698708) (lf 31339638464533) (lf 31339638464533)) (node (lf 136904298930329) (lf 855765299369590804) (lf 136904298930329) (lf 136904298930329)) (lf 8121147497)) (node (node (lf 120409073868947) (lf 8855419035764380090414) (lf 120409073868947) (lf 120409073868947)) (node (lf 105016045559963) (lf 1022424878559035428) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332555800609) (lf 792718202181648410) (lf 53332555800609) (lf 53332555800609)) (lf 3260681)) (node (node (lf 10846928735012546469922) (lf 126457662455886) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 56630687899719) (lf 127558583386206) (lf 56630687899719) (lf 56630687899719)) (node (lf 9150666052578913616040) (lf 7969849220534656024624) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3178833))) (node (node (node (lf 1006739467) (lf 131953073193006) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 8855464095949909688410) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192781) (lf 855761999895183374) (lf 62128917192781) (lf 62128917192781)) (lf 1085498367919587504)) (node (node (lf 10403111059) (lf 138553766936676) (lf 10403111059) (lf 10403111059)) (node (lf 9002857884217955877012) (lf 1022408384944848918) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1126020867820241050) (lf 8117261029244364079126) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 1040507)) (node (node (lf 6375612431) (lf 8265060178308352278580) (lf 6375612431) (lf 6375612431)) (node (lf 103916399665325) (lf 124806381568048) (lf 103916399665325) (lf 103916399665325)) (node (lf 827491) (lf 882790195668746266) (lf 827491) (lf 827491)) (lf 3359007)) (node (node (lf 3825541159) (lf 138553095848026) (lf 3825541159) (lf 3825541159)) (node (lf 5436416071) (lf 738667311011233804) (lf 5436416071) (lf 5436416071)) (node (lf 1941675) (lf 990888681353740336) (lf 1941675) (lf 1941675)) (lf 3359067))) (node (node (node (lf 1206988890464952330) (lf 139650191573046) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 91882494582086001678942224) (lf 1022413881831981068) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6241853509) (lf 1044913185855619086) (lf 6241853509) (lf 6241853509)) (lf 2056403)) (node (node (lf 5838921751) (lf 119858310889516) (lf 5838921751) (lf 5838921751)) (node (lf 100617327796375) (lf 1022408385213284378) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103322218701) (lf 792716003158392854) (lf 139103322218701) (lf 139103322218701)) (lf 9335178535360133824700)) (node (node (lf 1297089471455625232) (lf 138550679928886) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8523341883) (lf 1022424880303865918) (lf 8523341883) (lf 8523341883)) (node (lf 9003074085041039229092) (lf 855771895499833376) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457327)) (node (node (lf 15637815465) (lf 139653412798566) (lf 15637815465) (lf 15637815465)) (node (lf 5302231115) (lf 6493920524759159963662) (lf 5302231115) (lf 5302231115)) (node (lf 8389501029) (lf 7969876248729490063420) (lf 8389501029) (lf 8389501029)) (lf 3506535))) (node (node (node (lf 113811198713999) (lf 2080894) (lf 113811198713999) (lf 113811198713999)) (node (lf 3959857203) (lf 1022405085873045518) (lf 3959857203) (lf 3959857203)) (node (lf 118211661586583) (lf 792714903646765076) (lf 118211661586583) (lf 118211661586583)) (lf 16980582645)) (node (node (lf 5972893717) (lf 125356003328046) (lf 5972893717) (lf 5972893717)) (node (lf 136901614297241) (lf 1022425977802244128) (lf 136901614297241) (lf 136901614297241)) (node (lf 69825364451415) (lf 891795195900248086) (lf 69825364451415) (lf 69825364451415)) (lf 8523751521)) (node (node (lf 10773132750418941878306) (lf 136351925076026) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 13624713411) (lf 1130522267014070342) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642341) (lf 846766896207855652) (lf 66528037642341) (lf 66528037642341)) (lf 3391803)) (node (node (lf 26941055131661) (lf 9298194953222417596492) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132727140365) (lf 6493947546356924235790) (lf 51132727140365) (lf 51132727140365)) (node (lf 1957999) (lf 891820484667686980) (lf 1957999) (lf 1957999)) (lf 3252619)))) (node (node (node (node (lf 598033) (lf 3309953) (lf 598033) (lf 598033)) (node (lf 8707709976289488486564) (lf 9298239990318203011150) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644900102929465414) (lf 747675609777618958) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 9372026984762097385646)) (node (node (lf 11879456911) (lf 126458467762266) (lf 11879456911) (lf 11879456911)) (node (lf 101716973740197) (lf 1022418280415428628) (lf 101716973740197) (lf 101716973740197)) (node (lf 1117012018962432152) (lf 81370169344020) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 113643491687329514818043960)) (node (node (lf 119859250946194) (lf 100067638165556) (lf 119859250946194) (lf 119859250946194)) (node (lf 105015911276699) (lf 124805576376356) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288977) (lf 8560081968405024210970) (lf 6510288977) (lf 6510288977)) (lf 3244301)) (node (node (lf 100617059360931) (lf 139651802185806) (lf 100617059360931) (lf 100617059360931)) (node (lf 118211393167559) (lf 639588118269378572) (lf 118211393167559) (lf 118211393167559)) (node (lf 909411) (lf 882802289357127728) (lf 909411) (lf 909411)) (lf 3342673))) (node (node (node (lf 1812062219) (lf 113261777895476) (lf 1812062219) (lf 1812062219)) (node (lf 105015240155303) (lf 9298194966416557129828) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553901350691461298454544) (lf 882783597659455502) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 958563)) (node (node (lf 14161240211) (lf 138553901154406) (lf 14161240211) (lf 14161240211)) (node (lf 34638441930775) (lf 1022424877619511318) (lf 34638441930775) (lf 34638441930775)) (node (lf 1810525) (lf 6789122477532624715798) (lf 1810525) (lf 1810525)) (lf 2089211)) (node (node (lf 6375563287) (lf 8855446060660679245876) (lf 6375563287) (lf 6375563287)) (node (lf 103916332548268) (lf 855785090914435128) (lf 103916332548268) (lf 103916332548268)) (node (lf 1859779) (lf 1044919782925271066) (lf 1859779) (lf 1859779)) (lf 3211553)) (node (node (lf 7046766629) (lf 131956428636256) (lf 7046766629) (lf 7046766629)) (node (lf 5973286981) (lf 7969786150348663422988) (lf 5973286981) (lf 5973286981)) (node (lf 1958059) (lf 846777890384609336) (lf 1958059) (lf 1958059)) (lf 3490139))) (node (node (node (lf 112711552835723) (lf 136351925076026) (lf 112711552835723) (lf 112711552835723)) (node (lf 132503030849709) (lf 1022424876948422668) (lf 132503030849709) (lf 132503030849709)) (node (lf 12544308438262711205956) (lf 6789077440436839301140) (lf 12544308438262711205956) (lf 12544308438262711205956)) (lf 1728691)) (node (node (lf 100065759912082) (lf 131952938975276) (lf 100065759912082) (lf 100065759912082)) (node (lf 855785096552431766) (lf 137999044706330) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 138553297944780) (lf 8560081966206000955414) (lf 138553297944780) (lf 138553297944780)) (lf 8523604031)) (node (node (lf 15033704592) (lf 9371873831031705026614) (lf 15033704592) (lf 15033704592)) (node (lf 8523341871) (lf 1044959920871243838) (lf 8523341871) (lf 8523341871)) (node (lf 108203214782563847118798886) (lf 972865486348484640) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244337)) (node (node (lf 3959791659) (lf 138555109113976) (lf 3959791659) (lf 3959791659)) (node (lf 13758980291) (lf 5682272792713718054926) (lf 13758980291) (lf 13758980291)) (node (lf 8389500973) (lf 891816086621175868) (lf 8389500973) (lf 8389500973)) (lf 3441003))) (node (node (node (lf 927837190414786698) (lf 125358016593996) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12148170915) (lf 1022420479036063758) (lf 12148170915) (lf 12148170915)) (node (lf 118761685827734) (lf 828743700665794580) (lf 118761685827734) (lf 118761685827734)) (lf 16980549813)) (node (node (lf 10268893333) (lf 138550143057966) (lf 10268893333) (lf 10268893333)) (node (lf 1116994424628740264) (lf 1022435873407041568) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 8523604059) (lf 1044917583902015510) (lf 8523604059) (lf 8523604059)) (lf 8121098337)) (node (node (lf 99517413531813) (lf 113263388508236) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161633475) (lf 124809065988176) (lf 14161633475) (lf 14161633475)) (node (lf 136905372803303) (lf 8117360117232259432486) (lf 136905372803303) (lf 136905372803303)) (lf 3522875)) (node (node (lf 33538393350157) (lf 8043744299713359953998) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939107644646129676) (lf 8117261024846317568014) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735143) (lf 990899676470018116) (lf 8523735143) (lf 8523735143)) (lf 3219847))))) (node (node (node (node (node (lf 548883) (lf 3473789) (lf 548883) (lf 548883)) (node (lf 97318390292621) (lf 9371909873022863589454) (lf 97318390292621) (lf 97318390292621)) (node (lf 990904631520952460) (lf 6936696425724523053070) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449731119) (lf 990900775981645894) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214731791) (lf 119860592590926) (lf 2214731791) (lf 2214731791)) (node (lf 12550824099) (lf 124804099866638) (lf 12550824099) (lf 12550824099)) (node (lf 103972048137830297584074776) (lf 7231970434992514236436) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 8523800679)) (node (node (lf 12416393365) (lf 9298077843139431333934) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550665770) (lf 1022408385884373028) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843297) (lf 7010483408616565243930) (lf 1843297) (lf 1843297)) (lf 3416479)) (node (node (lf 1026919682362613922) (lf 126457528238156) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 125907840344261) (lf 15234482256) (lf 125907840344261) (lf 125907840344261)) (node (lf 136905372803273) (lf 8117423167627042734118) (lf 136905372803273) (lf 136905372803273)) (lf 3375437))) (node (node (node (lf 1384593) (lf 119858310889516) (lf 1384593) (lf 1384593)) (node (lf 1433647) (lf 9371954913417183887446) (lf 1433647) (lf 1433647)) (node (lf 1071970524325265550) (lf 8117360104038119899150) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 62129454063665)) (node (node (lf 1204243) (lf 125359358771296) (lf 1204243) (lf 1204243)) (node (lf 134702591025317) (lf 124804502519828) (lf 134702591025317) (lf 134702591025317)) (node (lf 104576584825608357357961242) (lf 6789095455934860443670) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 136905574121688)) (node (node (lf 2214813711) (lf 125356405981236) (lf 2214813711) (lf 2214813711)) (node (lf 9224218816401005428890) (lf 1130507971215212582) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101296856) (lf 7010609509406131847194) (lf 15101296856) (lf 15101296856)) (lf 3195157)) (node (node (lf 1035923583082487970) (lf 131955757547606) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 963883583378350274) (lf 6493929530858903093260) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 811051) (lf 891809488611885104) (lf 811051) (lf 811051)) (lf 3424599))) (node (node (node (lf 10403045515) (lf 136351522422836) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715651750) (lf 1022395190134030348) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 891790797853736974) (lf 6107619411) (lf 6107619411)) (lf 679987)) (node (node (lf 10201768082) (lf 139654620758136) (lf 10201768082) (lf 10201768082)) (node (lf 105015777091763) (lf 1022438071759241238) (lf 105015777091763) (lf 105015777091763)) (node (lf 68725718605901) (lf 8117288050842128351254) (lf 68725718605901) (lf 68725718605901)) (lf 114852565098911132447113276)) (node (node (lf 6375530511) (lf 113261912113206) (lf 6375530511) (lf 6375530511)) (node (lf 138551150149804) (lf 1044959920468590648) (lf 138551150149804) (lf 138551150149804)) (node (lf 107598678076773038304280612) (lf 7010555469509138186272) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195173)) (node (node (lf 11879653543) (lf 131956697071716) (lf 11879653543) (lf 11879653543)) (node (lf 13490512069) (lf 855760901323079692) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 7969876246530466807864) (lf 1663147) (lf 1663147)) (lf 3391845))) (node (node (node (lf 112161729937549) (lf 1785946) (lf 112161729937549) (lf 112161729937549)) (node (lf 797232803100295312) (lf 1022438071088152588) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232641372183) (lf 693635711844433940) (lf 52232641372183) (lf 52232641372183)) (lf 8121131061)) (node (node (lf 1253401) (lf 100067235512366) (lf 1253401) (lf 1253401)) (node (lf 94300641405253634983526424) (lf 1022408385615937568) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6510338139) (lf 846759198686937110) (lf 6510338139) (lf 6510338139)) (lf 140204511707326)) (node (node (lf 11476967587) (lf 9298194941127789690934) (lf 11476967587) (lf 11476967587)) (node (lf 105015844192430) (lf 1130522266879852612) (lf 105015844192430) (lf 105015844192430)) (node (lf 1071984270166999206) (lf 972865486751203360) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3506487)) (node (node (lf 11611234443) (lf 9298086866831360507980) (lf 11611234443) (lf 11611234443)) (node (lf 13893197963) (lf 7010438366023221690382) (lf 13893197963) (lf 13893197963)) (node (lf 16175177901) (lf 882809986878046270) (lf 16175177901) (lf 16175177901)) (lf 3482023)))) (node (node (node (node (lf 1597579) (lf 3408255) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 9371927887421373104206) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 8117288046444081840142) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 1044956066809086032) (lf 16175194287) (lf 16175194287))) (node (node (lf 3288473613) (lf 131955220676686) (lf 3288473613) (lf 3288473613)) (node (lf 33538661834789) (lf 124804099981326) (lf 33538661834789) (lf 33538661834789)) (node (lf 136903762043081) (lf 846758100114833428) (lf 136903762043081) (lf 136903762043081)) (lf 7986798647)) (node (node (lf 14564139161) (lf 9298086850338686091310) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124557991190806554) (lf 1130506871569350692) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510338129) (lf 738675007592628250) (lf 6510338129) (lf 6510338129)) (lf 3178761)) (node (node (lf 56628003282983) (lf 139651667968076) (lf 56628003282983) (lf 56628003282983)) (node (lf 125358017388738) (lf 124809066037336) (lf 125358017388738) (lf 125358017388738)) (node (lf 8855486620552901755048) (lf 828759094768107568) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3440975))) (node (node (node (lf 1646761) (lf 139649520484396) (lf 1646761) (lf 1646761)) (node (lf 34637904994319) (lf 9372081014206750490710) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843434573) (lf 828740403070435342) (lf 62127843434573) (lf 62127843434573)) (lf 132507057856689)) (node (node (lf 10403094675) (lf 126459138850916) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759972) (lf 1022401787874983958) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510733439131) (lf 7305604289999667413014) (lf 121510733439131) (lf 121510733439131)) (lf 136904768684216)) (node (node (lf 4228128791) (lf 138550545711156) (lf 4228128791) (lf 4228128791)) (node (lf 68723570860085) (lf 1044959919260631078) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101264032) (lf 855768596964950042) (lf 15101264032) (lf 15101264032)) (lf 3277079)) (node (node (lf 1384489) (lf 123159932829786) (lf 1384489) (lf 1384489)) (node (lf 1035945575865442498) (lf 693631314737446924) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1941731) (lf 990888681219424304) (lf 1941731) (lf 1941731)) (lf 3227993))) (node (node (node (lf 13624369291) (lf 1490998) (lf 13624369291) (lf 13624369291)) (node (lf 1450033) (lf 1022401787203895308) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 1044913185855504398) (lf 14698569923) (lf 14698569923)) (lf 2007251)) (node (node (lf 1237015) (lf 102266124582956) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 1022405086678351898) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709890977997) (lf 6936768487716607623190) (lf 123709890977997) (lf 123709890977997)) (lf 1139548161054703804)) (node (node (lf 10551960982613844508694) (lf 126456051843126) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 69823216705591) (lf 124807186874428) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108474179749) (lf 8560081971703559094304) (lf 128108474179749) (lf 128108474179749)) (lf 3309863)) (node (node (lf 12416524453) (lf 131956831289446) (lf 12416524453) (lf 12416524453)) (node (lf 15638012101) (lf 972854491634925580) (lf 15638012101) (lf 15638012101)) (node (lf 8389533805) (lf 1044936275599802424) (lf 8389533805) (lf 8389533805)) (lf 3408231))) (node (node (node (lf 9961593105863934074890) (lf 1966192) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1080961228892078224) (lf 1022399588314824718) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 119311441748167) (lf 738671708118220820) (lf 119311441748167) (lf 119311441748167)) (lf 958565)) (node (node (lf 5972893719) (lf 117659421818926) (lf 5972893719) (lf 5972893719)) (node (lf 101717107974297) (lf 1022421579755667488) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510338127) (lf 855766398881218582) (lf 6510338127) (lf 6510338127)) (lf 8523849825)) (node (node (lf 8338730055520019054755) (lf 123157785346106) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139650796011694) (lf 124807857963078) (lf 139650796011694) (lf 139650796011694)) (node (lf 66527500755045) (lf 828752496758816804) (lf 66527500755045) (lf 66527500755045)) (lf 3277113)) (node (node (lf 12550758563) (lf 9298167931624653324364) (lf 12550758563) (lf 12550758563)) (node (lf 1679437) (lf 675618015739559950) (lf 1679437) (lf 1679437)) (node (lf 16980484301) (lf 972881979425620030) (lf 16980484301) (lf 16980484301)) (lf 3473779)))) (node (node (node (node (lf 106663500726410) (lf 3539327) (lf 106663500726410) (lf 106663500726410)) (node (lf 103915460010125) (lf 9298185947122674466894) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523106831) (lf 7231871352502177021966) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718415) (lf 1044956066809102428) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436219409) (lf 138552827412566) (lf 5436219409) (lf 5436219409)) (node (lf 33538661720085) (lf 1022407285298987028) (lf 33538661720085) (lf 33538661720085)) (node (lf 1117015867454570696) (lf 891794095449096212) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 8121032793)) (node (node (lf 120409073868939) (lf 8855446057362144362542) (lf 120409073868939) (lf 120409073868939)) (node (lf 103916399648939) (lf 1022425978070679588) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510321745) (lf 7969786158045244817434) (lf 6510321745) (lf 6510321745)) (lf 3293449)) (node (node (lf 10847144907794660253730) (lf 131955220676686) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 56630687883331) (lf 5460875833932270125068) (lf 56630687883331) (lf 56630687883331)) (node (lf 909421) (lf 8117423173124600873008) (lf 909421) (lf 909421)) (lf 3211601))) (node (node (node (lf 1812045835) (lf 100067638165556) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943850287122137102) (lf 9371972930014716657754) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 101553310987325458780586000) (lf 8117423154432903200782) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 132507124990128)) (node (node (lf 12013723795) (lf 139653278580836) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 1022418280549646358) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1126020867820175514) (lf 693636812295585814) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 1007707)) (node (node (lf 6375858209) (lf 8265069185507607035956) (lf 6375858209) (lf 6375858209)) (node (lf 139100906021045) (lf 1022435874480783408) (lf 139100906021045) (lf 139100906021045)) (node (lf 843875) (lf 891797394923503642) (lf 843875) (lf 843875)) (lf 3408159)) (node (node (lf 7046766631) (lf 139652607492186) (lf 7046766631) (lf 7046766631)) (node (lf 5973286983) (lf 7231916387398939181068) (lf 5973286983) (lf 5973286983)) (node (lf 1958115) (lf 8560280138883256778800) (lf 1958115) (lf 1958115)) (lf 3391835))) (node (node (node (lf 1207006482650996746) (lf 1523770) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 11216124826914795094032) (lf 1022418279878557708) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6241853461) (lf 5682272796012252938260) (lf 6241853461) (lf 6241853461)) (lf 2056371)) (node (node (lf 10256777044238889312274) (lf 123156845821996) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 855785096552530086) (lf 1022424877887946778) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1135030266232520908) (lf 7969786155846221561878) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 2089087)) (node (node (lf 10805772432) (lf 139650191573046) (lf 10805772432) (lf 10805772432)) (node (lf 4228309039) (lf 124807321092158) (lf 4228309039) (lf 4228309039)) (node (lf 9003074083391570215076) (lf 7969849211738563002400) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506479)) (node (node (lf 15637881001) (lf 136355548954736) (lf 15637881001) (lf 15637881001)) (node (lf 6107537483) (lf 7231790287708884205582) (lf 6107537483) (lf 6107537483)) (node (lf 7315693645) (lf 8117450201319434911804) (lf 7315693645) (lf 7315693645)) (lf 3539303))) (node (node (node (lf 113811198697611) (lf 113263388508236) (lf 113811198697611) (lf 113811198697611)) (node (lf 3959873587) (lf 1130491476929937422) (lf 3959873587) (lf 3959873587)) (node (lf 118761685926086) (lf 792714904586289172) (lf 118761685926086) (lf 118761685926086)) (lf 16712114405)) (node (node (lf 3825475609) (lf 126455514972206) (lf 3825475609) (lf 3825475609)) (node (lf 136901614280873) (lf 1130512368859136032) (lf 136901614280873) (lf 136901614280873)) (node (lf 6376087639) (lf 972859988790345750) (lf 6376087639) (lf 6376087639)) (lf 8389599345)) (node (node (lf 10773348927599102173218) (lf 138550948364346) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 14161584323) (lf 124807858077766) (lf 14161584323) (lf 14161584323)) (node (lf 108807751488355205353373736) (lf 8560136017098110894116) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3440955)) (node (node (lf 33538124898341) (lf 9150666036628746534988) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132458639373) (lf 7010456380421731205134) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523751535) (lf 107758448410692) (lf 8523751535) (lf 8523751535)) (lf 3424633)))) (node (node (node (node (lf 335897) (lf 1409068) (lf 335897) (lf 335897)) (node (lf 8707655931444491223180) (lf 9372081009808703979598) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644900102929465358) (lf 7010555459613533536270) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1974385)) (node (node (lf 10805715085) (lf 131956025983066) (lf 10805715085) (lf 10805715085)) (node (lf 103915996995749) (lf 1022420479438716948) (lf 103915996995749) (lf 103915996995749)) (node (lf 1117015867454455960) (lf 1044916484390387732) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 136905641238745)) (node (node (lf 119859250946186) (lf 9150404814656219037748) (lf 119859250946186) (lf 119859250946186)) (node (lf 105015911211163) (lf 1044959919126413348) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287299617) (lf 7231952423892539605018) (lf 53332287299617) (lf 53332287299617)) (lf 3326221)) (node (node (lf 127005338427555) (lf 119861129461846) (lf 127005338427555) (lf 127005338427555)) (node (lf 127007486189767) (lf 7969633027961332547596) (lf 127007486189767) (lf 127007486189767)) (node (lf 1007727) (lf 7969876242132420296752) (lf 1007727) (lf 1007727)) (lf 3375445))) (node (node (node (lf 9597722763) (lf 117659824472116) (lf 9597722763) (lf 9597722763)) (node (lf 97318524477583) (lf 9298240002412830916708) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553901350691461164236816) (lf 7969876223440722624526) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 974947)) (node (node (lf 7748434236364146507923) (lf 139653412798566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 1022425977131155478) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321755) (lf 6936696430122569564182) (lf 6510321755) (lf 6510321755)) (lf 2056411)) (node (node (lf 4228079631) (lf 102266795671606) (lf 4228079631) (lf 4228079631)) (node (lf 1135011022429913260) (lf 1022424879901212728) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1859747) (lf 972862188216320026) (lf 1859747) (lf 1859747)) (lf 3244321)) (node (node (lf 3825606697) (lf 136354475212896) (lf 3825606697) (lf 3825606697)) (node (lf 7047028805) (lf 8117360102938608271372) (lf 7047028805) (lf 7047028805)) (node (lf 1859787) (lf 846777891324133432) (lf 1859787) (lf 1859787)) (lf 3539291))) (node (node (node (lf 112711552868493) (lf 139650460008506) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030849705) (lf 1022425976460066828) (lf 132503030849705) (lf 132503030849705)) (node (lf 1761367) (lf 675621313334919188) (lf 1761367) (lf 1761367)) (lf 1126034062429536434)) (node (node (lf 117657945956498) (lf 136350985551916) (lf 117657945956498) (lf 117657945956498)) (node (lf 855784546461073558) (lf 1022435873004388378) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 138553499295948) (lf 6936804516513626652694) (lf 138553499295948) (lf 138553499295948)) (lf 115457101795695841518534718)) (node (node (lf 123156108083344) (lf 8486466144289054965814) (lf 123156108083344) (lf 123156108083344)) (node (lf 105015911309487) (lf 1022425980218163268) (lf 105015911309487) (lf 105015911309487)) (node (lf 108203214782563297027211302) (lf 990879885126402080) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3309873)) (node (node (lf 3959808043) (lf 139654620758136) (lf 3959808043) (lf 3959808043)) (node (lf 14698520779) (lf 5903633721598635327502) (lf 14698520779) (lf 14698520779)) (node (lf 7315497005) (lf 103360401899580) (lf 7315497005) (lf 7315497005)) (lf 3457387))) (node (node (node (lf 113261375783055) (lf 131955086458956) (lf 113261375783055) (lf 113261375783055)) (node (lf 12148170899) (lf 1130506870092955662) (lf 12148170899) (lf 12148170899)) (node (lf 118211594469526) (lf 7969822183543728963604) (lf 118211594469526) (lf 118211594469526)) (lf 16443547829)) (node (node (lf 10805780631) (lf 139649654702126) (lf 10805780631) (lf 10805780631)) (node (lf 1116994424628740248) (lf 1022438072430329888) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 69825364418639) (lf 972859989193064470) (lf 69825364418639) (lf 69825364418639)) (lf 14167666970339759226976)) (node (node (lf 125906229469349) (lf 117661435084876) (lf 125906229469349) (lf 125906229469349)) (node (lf 8338874188302428700867) (lf 138003205521488) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132506789404841) (lf 792724800190939174) (lf 132506789404841) (lf 132506789404841)) (lf 3350935)) (node (node (lf 33538124849165) (lf 8265105228598277226574) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793849485) (lf 693632414249074702) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449927759) (lf 8560280149878373056580) (lf 7449927759) (lf 7449927759)) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p25028 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc43fa80a10f32298421f83f307de0e445b04a279e063bdc2c485b90c6e192c35588db081e14bc51048db82163c22467c971065e0cc449488db05f23be23f5c8030fd619223fec7fd119e0cbc46647fd86620ccc49047278ffa1c9a510c4e916f127f638d87108e7f1cfc0aa49eb899a27aa274c6bd09d227f427084e309ca281a4fec9fd142613cc51349fd89ea13e44ff44e98d7e1af42748a33141213fc51044e98d7e1af44fe8a2509d2283a4fec4eb09da27f2511c6bf0d7a270c4d784f5134127be28d84c5135d0cfe2dc833f0c6d27b64f684bf098627ba4f6ca31099227b23b6c10301b91d7612b82e90eda1d723b1c7f90ec5284633887ed8ff21fb432447d38fa63bd451147d389ea13fc506433f9dee15f42c4856b1e0e3c0c360864b1e1a1aac78b8b0f004a0be4085810702020bd43e9833f04ba2c9c4e988fd0326255219fc6c10fa61504133818b067e274a3e9c977069e255219fc6c1067e284412085350d6219542e185b908f210a43e989aa94232c4c5508b49052e24ba3e9c6870bfa284436f88130fce1f4c768899a942313ac27f852f14212c3e2c48b0f1e0309840184b0f8b1215f432586ab1e2e1b0458782f112ee3c3c4e9895506a63c02587c0310a821b04132818b12ee1b0419f88e1125e0cb40b98b0e9e2f1af44f04f118d1a11a4748855a9e1b1af44f08ef70afa16247818f0d092a122c2dc85c30d7e3c444d58031013a3c5a78cc7970e371ff438d4f178b8616e4214899b075a274c1cc8b789e233c4427a84f9140a00c478ac09d08513c46511803109fe02742148a0c9e1b3bdc2c48f030d7e170c2dc8f1114623c3427684eb141a288c21484911e2702740184f11938213947864f0f8062098447e4f0d9e063bdc2c48f0b1712148c5814f0b821a3c2605180309e0f16e44358f058b0218c2781c5b90b0e18c245ac32f11693c060c98b269dff3be431b4b278d7a1b041b481ab164d3bee77d87129dfb10fc3d78efb8fea1e6277cc26500613bde2dc8630823f043c018411d823e002c08e4ef589f22812779c9cb0bba2362778c60f04953bbe224837b074d3bb616f82d7016a3bae08080de9dd30a241438ea49dcf1adc13b81131c5e129c772c77d0f021efa162c69105891e9e3fc87a69dc71f0c3c94ee18f021df276fc7e70fa53a3635c834f1d193b761d285649db71dcc3ff4ed9888e13842524ed7805e09ba749c5371d253b5604e807a9da716fc32c84b8858b03541624ed18732156a767c5e30d9d3b360e983029d970f6c20247158e2a008a3b6c7f50ed91dc63e087709d9317943184ec78c1e18da3efc7df0b553b1630586e09d871344368864f09653a9e1cc8c4690031b0432e828705123a9c25d47078e0e2002760c1eb0b913afe75285c89d7b1b041b186190dd11ed640687b49c731b0408b83eb1c721b040f88117064d3aee014802d02b13ae61d2815c8dcf1834318449b8c161b9a24bc06d18a509ae24b802d093509a6135802704d13ade2f383469d6b0f9c1f180169d670e94211455f8a6e157a758c53b0c260e942b44eaf87b63992371c3650dc51f6e0e581c50aa91ef629d853f034d1c3638687db0b551c2638487bc9d5b200c3db4eab87d63a9a754c04f022a3a9e1f480169d4b0f841ee80169c7738ec3db4ea38026046a750c04f06fa02f400b4e9f8fa2204274ec53d0a7e005a3c4c7e70f1138ce26a8e329ccb17cc7324e9b888a130c2524e998a7219ec2f485549d2f07ac12547598a7217b4732470b8e161d623e8c7f90fa13a560ef82349d270e642af4e918fa61f9c3d44e8f8b561eec3f387de9d1b09dc1834787886208e42d4841e87f712941fd87b5101a1e1a6dcc6290c4636e2745c7b5101a1ffa3aac7e70ea93a26040807f0016009406f4e87834a18543c14e8585d2008c3b787158fc61c52741c2850cbe02e416c4e8186e60ea273fc1c502ca061a15bc2cf05f50ab61568651056d39f605181609cf7071c11e81a49cf308440304e77889212d2058c0b30162197a73ac27b064139ce307806700c2179402281ed0b9139c613c82d89cdf19e40664e6d8cba11da735c16503090de61bc83db074d39a60e381c50439399e1e384049ccb1b040f285c89cb7078472d40c5815e0312731c3670c320daa730c1bf05c9397e00a83aa9cbb042c0ab4e5b8c2a092272cc3cb0061358e31286291ac5395e108826e9cab1af432f4e5386020bec33c82b49ca30a8417d4e4f80c2018c2f9821c9c9b027c0ab47478ffa1d1a3c1c1c50f05057e085815e8f0705940d440038006008c1cd870f0ff61e0a725c35100da0542724c6bb0bd219ec3674e478d6a1a2c1ad86de9c8b1fb43fc87769c8702b40654e2b8d7e38aa720c025093138fe3c585ab0e121f8271ec443090611a2711c4490d7e388c25d83e907511dce40687729c771c1c4074e398cba12ea70dce1b0975389629a86710bb2389271bc27b056938d629c85529c6717bc3694e31879a1a9a717c113061d38b635f84491c570f942594e298d7e388a3bac8030ee9389e13a83069c4b05cc2a44e2387ca0bfe22484ba85fb0bfc01582fc9c431adc22284c50949387e35b81130615202e406880a9c3b1c2440a4e1b889e114400b415d8a7618540d1856882b7056c012815c9c3313a41ea839908391636012802b04dd162e2c5802f0b19) (q (ReplayFast.packedGroup 6 0xf635d803c89371af424d4ecf8d763b3a762c6bd1d893a1e0e28e869cf3028473c47db8a721f6a719c6bb1c650bfe35f82fe9cef1afc73b4e758d8239d2735c1c51cd51b9635e86e48dc31af437046e98d7a1ba225bc6bf096d12d635f84b486531b0419444bb8d7e12ea259c6bf096512e635f84b88da31aec368416f8a7e05ba1bfc53d06fd15a629d85688aab14e42aa45678a76159a2b2c53b0ac90c86360832086471b0419143258d820c92193c6c1064d155e29c85568dab1aec36a46d38d761b4a367c6bb0d9d1b3635d86cc8823178420847058d7e3b4a004c70500113bde04b8edc9deb025c7424edd876a2882025c0790092012c2e44e8f93b223f412888e086f70eac29e837b0cbd389e32f80bf1c4d39162e081f103de197c718c44b089a005a713c5c10b7e014474e4e1d86fa0fb400584528abb17f42ae47938d6a180c20f86df1c3a1e4a70bc64d0d4d35ee025807a9a1307ac1af824a950714ec0d18a82998719dc29c85550d52073c5894c998a0a140c5024c0b8cee16043534b898bb205cc1004b838c1a14ec2be8edc96ff14fc2e08187043d2de61ea842d083d2bc61328a6085eb0bd45784b759c2e35ec2a18dfc8aa719dc718855296e311e45b3c64f0d552d8623e847906f60ea25adc10d02c12d661e483cd06fd28c62498a3095872b0c4404b4982060404355447b892211ea593c65116271a9c354810f05f52c3e3068b0387b610a257dc49108f92bde00880b5034e0b7a578c2f300612b864e9839913552b762c482f30d512b4664e8bdb082e3262565cc0b198604e46844ac38986228a55dc5370c021a3c0c9855c9543193c23886aa952314ec54147538fce1d4a545c3d91c412a26306842a950b077c7134a838afa150253fc2050b9129de2be89fc94e729240c6824f046929863068636949315f430486329447111c27a84a68f231f9c3c849fd8c1218c240dc46f0cbd1fd635c81df06960c1a3e4c5251cf91d463e487f90ea11f2e2de86368f5f1d543bc47959c8a19223a0c1b1165d192e4fe80228a8318242b3443b89161a9a208c5390cee16042a9433f8fce1f2a01ec33f08223bdc2c48f070a82192c78185b90c6e1cac35e86c10e8200f404e80310e422bc421d897913860d3424a895705ea1aaa390c6bd0d8209041b6443b8d82192c21d84950d560bd4380c35506b624fa21dc35512dd00f678185b90c6e192c395874115f61afc35e86c10c3e1a4c53b808b0fea1aac21d87af0f2a1e6c57887fb0fc61c8440d8701144600f408e8ad094470d7403747f58e821af42e185b90d821fd4018826106da2bc42148b030dba26723a0cafb0a1e2c0a19fcef70b7218dc2c48f030e820cfc5248a23151204d45c44a498a222e22511c09d0062124424a8a2317110cfe7818f070a6a3bdc2dc863708221d04240857d0b1215ac35f86bd0b86148c19f809d0062124424a8a231342264c4e189af1376111c2fe8f110726108a467c5fd0ab50cfe2918f031dee16e431b84110e8216243fa803101420cfa3fac5c30b721254467433f9e063c1c77b833f0b7218dc20887410d4a192c2c4872b0a821afc2e186c1004a09941a188cf09161fd4009838d08121ff626e852c8feb195c360864b01be031c15887fd157604b453f47418822192c7818ef70b1216e431b8f070e5615042e186ab0fea1d0404e852f119d1fd6291852116fd1d06018874102022b0c3fa812f16b11d0601880e70c3e025421d879b0fc61d040aa443b887a10ec1e083b507760fbc5ba8b67144f0dcc1c547f58d7a1b043d747138fea1c4c0114a21887a27be77d8022919f10a44c944158f921fe44024411881e192c7818ef70b1216e431b872b0afa1afc36084110752003c009841515f6048c76a8add024e2a22274c23d034d1056781840f1dee15f420883a9001e16e431b8ed51e063bdc2c485b90c6e1044207857d075a0ea4007801309d210523d7c36d06d6098417a803089d31afc360812309d210640958a7289d32a440938ae0882b13a420a472b9e16236c35544e98caa192c20c872b0d5611e446d810109d11cae785849109d33c4c53b44158c9610543558f0b1605105646d8b0288233c1c77b833f0b7218dc2ea857d0b1214d4781864b1442104435588db09d2104c20a8b028d631fec39544158c961aac2748413082e236c360861f0d26025435882650142027420a8399119e0d0c53f46b18c961aac018810105ea1af4360836b159604bc5ad44e991b61af43608afb14c200c408082f5158604bc098836b16b510562a083b5082e2a2c53b8a490a3a03e424387af0fea1e6421f83ef07e60e4454144118afa162435f86b10d823c2c274848b092200c404e826113de105c20a8411082629dc291896f11e626bc71081df1d1d27be35f8afb13de136c5c144e9881e289c54284e917112a1624a803114c30274544841b1711289e7858413144e2c0a518c4950061289e2918a2713420e644dd4a278826105c24a8031013a2a42510c40f1e0e3bdc19f85b90c6e15f42c4856b0a6a3c0c35f86bd16e2289c7858af70a4628c4510849500620274542841916f128c624589bb138626bc2ff868709f20f64710855b1dbe1eea513cb711e0e3bdc2dc86370b12150478186550c96187c34986ab16ea14741e088db15ee025407c8a2708be11ec24381010f5e) (ReplayFast.packedGroup 6 0x89c03c505381221c3a3afc5b50b8e102a215c5e10b21034e069842a84ab1c5c3af82549fd700ac7f5505184da074c0ea86aea09f0f2c1d6504d8b5a16ec205504b8be63ee2824c3b90e25411e017826ca08b09e416b45678c2a068c2b350438b66171c10e50418be219f436a503f8176010418c8120a07b3b7c3f0503b8176197a81cc169030d40de061800100a940d605780c6a0670b2c32f42d585aa197a818c54f071940be0208062a05b1bac37989c08df31be44f0406f806a01ba815c03f013201ea814c65b05b5409e1f284baa04b07340c35023839e0612003c71500461cbc3c280d7000e0e6a810c54f0721407e2248478a03b1e543fb501b820e0a8c181501987822e2a80bc7170f8215da80ace3108f103461e380d0a027058c0ba5011841e0612807caad052e2c7a806c857065a207a805c241013a099a802c1e5200a3f727e9c6c11fa5402608480cca00f079419250058ca20c9a7f4c2811fd1400e37788c2a003027c0334fff81fe038a7fec09b00fd3fee30981a10ad13fe630985c89fef010408d4ff586ba181436f4ff3827230227f8c67d066e09ec36785b5064d3fbe14082d89f3f19ac7cf4f378cd63cda7ebc28106c23f5c7ec4fed8bae15227f5c02504d93fa61af8fe783d60ca27f2c0bd1fc7114c007811a9fc319d43534fdf9c8a0c827eec5f106721b3a7edc0b501bd288e51181a7001a046a798c2f11e613f661b086e89faf16f41944fd58be21b3a7e9c2810cbd3f4628e83f89ec312047b04fbf8cf23efa7e7c025018d3f3630983a50ac93f2e1e885949f9305cc33885469f8f190436f4f3184f23cc27e2c67d0d9d1b8e30c86e29f8719d43554fc18506069a3fdc35103be1fea7dfc2f10d553ef60f082209f7719fc32f4fb983c217227dbc11306193ed622284a68a930e0c2a44fb383020ad27d8c3d90c0e10827d7c6790d553eb618c865e9f573ad42e44f3d8cfe3cf27d4ce45064d3e9e1ed8af69f4b19fc71a45a58b4a12927cac66d0bba3e527d1c03f002d3e863018e469ed319dc7b44f9f8bb61b1a7cec5db1e713e6e06a839908d93e6607e80dc9f2f06042aa4f9586661b1a7c9c5370d1e1fb27c8c02f0056127a7c7c06d0c0e2de27c6c5c704413e2e1ec806d0c0e107a7c4c27706113e1e08180e29f0b07240d54f8382160c027c0c27b05613dfe18a811c9efb03fc06e4f7b830217b42ab4f79804a127a7bbc61b0b913dd618a836a9ee707941904f7184f6197a4f7c32703d60dba21cc9ef08713dbe0f28e749edb010c0304f6b821600c2781c3df1e053da62bd86a69ecf0ddc1c44f658c221b827b1c6730fd93d862b586a69ebf05a40c14f5d86e60e9a7adc4d51e593d6606e800b01010e76224839d091211da2c1c5e90cf61b322a9c5830aa53cbe2f48f2e9d370e0c74d4f57808e01e27aac6751db20f443554f53866e0d9a72bce571ea3004c1d44f4f83ae163a7a6c1810b1d3d2e0e982fa9e930f6422387cf0faa3ab477187ab0956108409c846c9e8f1c5c3a781949e8b11a43d387b89e8707ac190477d86aa1df43db4f41808e020279fc0b10191095e38b875f04ad38be2b78e158bae38ba6e7c69b0d2e373a6e6ce151b993a6e2618e9b0fc53cf60c082ae9e77203c75687e29e733a2c3634f378bba1b1a79ac1c3036a1572799c00f00f13cc633c82b09e5f19ec71a4f2d8bde1b32795c04700f53ca62d986cc9e4f14943574f2587b6108a3f2c4c107ae1f92791c6190dc13c8630c86e89e3f151478ec45d0f4a1f3278dc4d90d993c5e2f784d30d991fe621687f89e230f9426884b29e1f1e443dd4f0d8bde1b3a70ac6991c293c2622384c71e0f0f5c2524f03899e12ca77dc5bb0dc13b9e0e6818a9db319d43544ed183aa163a761c4451d670f642524e9b88ba1e843dc42598e2e1d7c12c4e5788fa11dc22680dc9ca311242594e2f8706151270dc5d50d8d38660ef830e96ff185c370478f8f1e1e9c2344425813a01fa069c5bb084903461b983aa8013034406980090e1d1f8e1eb87e295ef184c75943fb8d6e0fea542c53916fd288e1428af691b714dc78848cf869a3b9a40ec6bf1c35154e29c8552901b1a3476848038d7e3b0a3fdc6b91c5d1fe62ff8e188abb14dc2ae46e38d7a1b8a3fbc6b915091fce29b88ce8fe3074c46d47e78d6a288a3f2c6b71db10ade08082b68fc71adc74d47dd839e39423e3c0a11cad0c2e35c830a8a8b14d42a2455b8a6e156a3e1c8030f8d1e6e40687dc8e6b203439a47498fc61d223c0c7e30f351cee3c0873a8f571f0c3d547a58f861e923c5c7c30f151ce63e187388fbf1f9c3ef47d98fce1f923d9c7f90fed1d863fc87608f431fe43d0477f8efe1eca3cec77f0f391e163bf87848f831f043ec475f8f821d7a3a7c7c10e9d1fbe3e0881c80131fec004474b8ff61d2a324c7f30c911fa63f886488fc31fbc32447dd8fd219222d5c7e10b551c663ee85aa80471c6401147178e2e008a388c71100451c3e38780228efb1df43c088170dbd1ede27e835502260c2432386b5061616a432085a30dbe203c40187b709550c1e35c8306861f1ae418743098d720c22186c6b906191b1e35986c68dbf1ad436f44ab8d6e12aa252c6b70949129e35b84a689531adc25445478a6a151a2a4c5350a912bc62f38af096b314f45ac45418a761502769c5e514c1))) (q (q (ReplayFast.packedGroup 6 0x16fc29e853b0916124c1d584230d4a1a4c29c85770f8228d45c58b6f0a8618944458b350836074c543809d146128d631190cb16f608442098a6b07e625f23e0cb950c462e1a2bbc0f10b6e16fc2118895146a2e548328b87037a150c2bb80950f8128d629c8a350a862e2c4f2841316f527961c189e4946b28d42798a14a17716dc2df84230a722ab454b8aa315562a9c5528eff8a86104c3118a149def230485e4b41804e00941814a9b8f3620cc5978b39045a2a4a542c02d005e0c0a3cdc5390f3523062f8833b150a3974381c1610c9a17c438188c10a4a1b32460c8c10e06058419d864d1eb6248c54d85390a7a0e3c5b28aa90c9a1aac3a18871052a0c3487a8b1a95371934355869b10e129b607f81569247041406647038e0623060b0864d1eb614e429e838f0fde2cfa3cdc8c10f3615d4435470392461c0c32686a90d3221c2491c70302c214e429e864d1eb60e3c5b687ef90c20e0c4354743924e0e0c4914703a18a0cec0b085b70a7214ec32685f10d863d6c86e87030b1616440ea86368e0743d432686ab201214f429d848b07561a4c28385c10a723bfc2c78ed12176009c0d7821f01ee018c01f8a6d0e062c645a08b628e0703dc04a87030e860552381c7710fde0bac38182950c522c22536caa715362a9453686291ded3bfe24a85b70b123bfa76ec4131db943161e890bd8a5e058285cc3b50e213e4e29c853b03ae16440168302971b14e429f90bc82c3058443445338016018a28cc54315e50c365c686970d322d0a0b0c30d0d260cec2db85390a7617c428c90b9150a2d6c0b0802d005616443188533171b2d1c34d8b908a6714ec29986fd139d14ce29c856f0ae6271a28cc30d0d2614e429d85f121b61e7c2c58519160a1bf429945198d2614ec29c858b0a3243823cfc5b70a7214ec318863704c60f442c845198a321e6e29c853b0a6722e42b788b08a3314e429d85730aea271228ac5150a3e14645c64515970214545be430d867617c4434887121ca4324874830d07a2436a186c5f10b820cec87490f510d2434c25e887121ca193486490dd21d61aac29981d5043e162443781cb005620e429c886b0ce20ce442b82750d7214ec436832b21de12644308f1700ba219c74e844502261e6c4278f930eee1ee418685a909511e6e32d90c48a670cec41c853910d619c419c885704ea1ae429d886d090243742df85330c9a17c42c780310922219434684430fda1e6c3dc879f08ba0e0c4308f1710ce138476188631da6084420450bba1762ba457c8629125543d629c853f03a2061a879c1d1043d3c7e2eb83831e3d43c68718af2a1df10d41c18b62a1d71a9486dd0d921b543a62f8833b10e2439486488690b6e14e432686a921d600bc0e790d521ba43a2875c33b10e217c487290c921d621a2876c4e1088e129a875c64d162614e429f81870d4e16dc31890eb079a43a687490df21c643842a1886aa1d7193417a86a8a1d314e45728af921d22bca872c33b0b6e14e429d853f0be200a40138a85030e43748728ae515f22bcc873858f21d32c142a18623138d439e1328636a1cb21a42888523170d2d0629c883910d60a542a18b410d4a2e2a871c52316c543862918b8aa1bf148c58c50dd8a7214f41c650db95f2147457e47c18f821c5a12ac22d04a94366290852316f9435e38d8054a1ab098c0eb8632a1a719342f886cca1a30afc55848c18a7214ec45988c1219f15b445d50cd820e0332454c8a90ada22aa865cb8b0c522ce2861c10f0062074c86150c98c9a42e4863cb5b0d55431606d82daa187073c10f50c1834e0b6a4ffc5030a0a27fa85fc25d0c6d42f60e78186a1772bac572829515292b265bb8b8f08ca2b2285cca8502bd42de12e86329def105c77b50b583ae0bea859c0af2163010474e50af8a7214ec016802b0b1d2a1601380a3013e2a12856c64d0d9942ae2db86e0a1531efc77083089f2f19fc7cb50a78b5a16d412550a58bda38d2851c3c9093942861b9838ca13f0f94214509d839206a216ac2d501b9426e0508060a1330a1c0f78320a12f155c0e88e34920310d42188900a12b17cc1114bc5978a35d40fd8d90a127028420450918bca027c205508f81363d5a846c3df099e12da400c65d1001422e2e381ef03e220727eec0a316b51f361c187cc9f8b19d47ee4f9d8bc618ee19b8fc4898f3c242638f9c8c7318ec2d68638901b14dc40650898cea3b3a843c0ff01bd15a61d28fcd210211fc2b4876d039600440d250858cea3c5a400c4bb07d62002841c44908ed42061d284768e7f1c4c39f507f87ca108a3adc1cd04cd094e047825300aa1c6c3ad507d85020c824fec57913f91f863ef87e08f170cfc3dd43fd8f160ff23e6c54507f21e2e3c587cca0f707440c55079879e0e4283bc57b0d5941d63c8841ca0e71af4838c2790cbd41be0ee8306a0db05940d2506b84f638dc1578107018d39c61788e709f2f17b47cb5069a0c6040c06f876d08e20b4c80a50658a7a4192833c589006141961d8853916ee0e341d98b6aa0c702dc05c90158d3e197a06cc0110016036480a506187560e9c1bc8ff8a0bf038482ec0b9016e197a825c03f01320184031902b00f20f6c30d904aa0b7026c0ab440d8b5a16ec2044407881a16cc203440388060ffc2e45059850e07bc1935057820a031a82ac74b032a) (ReplayFast.packedGroup 6 0x157a8c9c2811fd2112408b844f1dda067400b51918bca18341ed8b0f084643148508408a0d701040324eeb84f63bac0578e3720460ac2775c27b20d6061401581cf018e0ac22b3c7550ec90b7e0d1856705be0b5c0098eeaa31f07ac73a518d815a037a8c5c24f0c71462632e827f1d5612ea8c3c3eb002d461622783e90965460e3068428a303179c8bfc1e5043945f63e190589fb33f642de9170a0df079483e4a7394e62a422b3c15d0ace0e9e1e583a68e731814282806d0e721b7a833c4491e05200e14083268f870034008811a8ec31b4c2d988028ce317342b687c30a8f15b455d432d84ea0cb483742998ce21de43bb833f0ec2151c34c82989447288c0d54fdf8b0e419a7d4c6c11f513d263608fde9d3713ec7a44e458d8239121fdc3d707f5142e1db850a8efb13f43be4dcf8cde3a6a6e6cdcf1b9945d613b9174a17703cc85d4fbb8a723eea02cc08b00b13bde0d88ef6a1ab179c86a50038dea400a199c333103d3e3e2778f8ea2f70f3424e51678142459a89dc337227544be1f0912ea1cf073c87350138362404a4f9c5af13e541161789044901b17fc40649fd8bc227f2802c339200901be042806ea02307348084f358d0e3cd27d0c5051f411576343855c8fe71a1c3f944e9838e13a23e3c1d30f8d458e04c9162a18b00fc862506d838a41b28bcc105206942861e390a08aef02642bb5177879a43727bdc67f1ef53d761e38f5c807b16c401e4e8782ca3a1a740c3c71d0145d60ee834f060d45ce0968131185d45c61b0907ca29309fc8a4516f8ef61c242544fbd84ba3ef27c5c4fb1f1545b671d86dea2d70f4424f516983a6047a8b3c1cd041e09ba8b2c1cd03050aa608382a8a2430e24890838c85530aa40585163807e40ac30d80789f4b060c7d28184a2c300bc01482670c1e09ba8afc6770aa94576306826ca2b7183431a91598b6610a28abc48b08f940861e79020a2ab179c31a450b88c2142c2435153814244c28a8c09d1ead453e2d685bd043944a61ba8388914744a444d84cb1145453636784dea297013c02685c8a29309f400b51478c1a0f6c2f285c8a28b20748a1c115002d3dc63608f70a28317941ed8b0f047708ec89fc09d00950fe61ea83f8954319d47ad4a2588fa2a8423b4a07a27e281c27d8a24a27f140427b8a0ea27b04140ab513b9cea19f42da86d4a27314040368bef18a21194623512ba256101289bc2811e851ce639c8150a26b026c79547398e722052059c105018e40d405984b8a267027c898c04100c144a625f9128a25f01740f38050a25b133443d4e0598a2382c20b8e04a25717cc0308406a2531314456512782020b3c06e47b18e2a1ec4243437981a603441b983790c2610a2892c38906e60dd42115123806a021402b51218bd6155288fc02b004e055a81dc0bd20750c0e0878302844b0f4488e421b843616d4112511d821a430a88dc5e70c6d44660878300a22f0f3c1c6511587960eaa852c183214a061a889c623087d44462008062a21f043c35283d10939443604f8062a217027c0304fbb84f23eea1b9c373078e0e22884c3cd0931441e04883f300ad441601b8056a20716042f08632a203417406f42d385a6197a87fc3c9074d43f639e8154a1f700fc04c8062858f0b1c32f50f983a23962181c1d7060543de0208e4ea04b02bc8124e6f82d20a2a153ce6f018d02c605880c6853b0a9c14e865e91831c6c46050ef804a009c163829b05f543ae1ba838a81930324737ce6f016143a62c681e11fd5439e14e8186a063075c2c84043808601142e448b5879e40c242cc859116a2102872c21304d1016601a83f300b1434e2f390e6a193040c7ed50c581320182861c09f0061410619d9040a17b0ddc1c749eba17a27aa4f6c5e10dcd27ae4f684cb13d542f626289ec95872b0c121c4c5099a21e211dc23b0486172285dc0ab052a030a2a6c54d1cfd41960148027071a00540c35037816a1db2812c109018d39060148e409f27069c006807885530aa48664eff8cfa19ec0c341618be219340b086ce8f9f087411180a100c51f0e2a387c30f9d39a673484e905b206a259dc9b90ada26ea54ec0471d3922a645488a693e717044f94a9785e22e3251aca9716162cec14b8a9c93ef021c54349f384462bd411045738ae627124f8c53b13e20e0c4fb856d13e527c62ba856f070627c250aca1516da0eec5c54741946a1d0458f4ef7852e404a76ec0f901e22aa25bdc099164300fc03c4b17811a2c1e01b805495eb14e429f90248113025c0448a86953703f405680c6952f2a6c54f8291152d2a6e1498295161928d60de81b7160d28561e183bf16c52796046809514c5230639390368f8310041c7479f813a090413642a5854a2e32381cb8b0a3e2e422bbc03f00f9095631382548393072459c81b3165d07260e081b7164105863818ef7021e230419d81610b6e170432685f10d9a3d6c26890090aee1e7c7c98a8516820c0c0e981c92186018c01f8249153515de5c685390a7a0e3c2db85bf0a76124c24586a5075618c421190bb0aee2b945828af316022be477f8af48aef03c429e853b0916124c1d586a50a720e3c5c685070aee2db458a8b6b16c62d7c0de80950c463b722bbc5b70b7e14f429d848b09260eac21186a5171a14e42bb8b1f163a2c6458b86230826279450a45778b6e)) (q (ReplayFast.packedGroup 6 0x45d437882770d72199444f88b110fe111419d457989a21d82123c1e10c1e097412345458bc62982102c205090b1bac439433b87061512102c2050de221ba102c32b040a19f419d84850b4e1994342883f0bc609dc3738f5b0ad6219c40f8861088a07748ba83d70bbe489c3bc886d067e15e470a886a8b4f081433e85e30d9a134441f4485840a19f441f85e30cca1a1436684d10bc6169a102c83f0d260ae417e85e30d760cac1a786d7060a491c0b084850c1a298412e820506d217241f2883905c62cf43b187770fee20ca3b1c6650d0a09dc35c87ed088a219a242c4850bc6199434285a790ce169c431448589a20d3c13b84851cee04441848ee1102e3e8443144858b060d3c2428f8902223ca2242c7770ec612144325247860a0cf28b7c3a508fd24e627f899e853305cc2ec8298907f1bcc43447b38c1a3b2234ec60309f21b7a242c665069e1a1413b86b90eee20fc17182c3031a1ecc3328443090a45bc3f6869d0a6a15ac2a088ae907f3b8440b8777127220fa794c4b5096e193c794493988861fb429a859d248e24e2924c603248f13fc36f52458c0a180c487503d8a6e40f455d47a58a6a0e0c3d243858bd63a941c28016a48701b42828c38870b0e14202493d927a1b82920c1e504cd48fe81689c2a47b077c902523b8c363ee291cc53b23a93fd67fa86cca46f09dc18752358c1a4502902c3071db73b6c36351958c12481286ac3a106fd20160e7914f21a9169e1a7827709f2169a2d2c8050ffe1fb43da85a48f5346543d452058bc24812910c1df2441354635c81dd07aa35422d3c4450c061b7c4078ead0b4e38ec19584bd0da538be3328e2ea467072c0d55231866e39d42da863a971339ac16d47518b9a09447e48751171148be020910ca45b1bc44e1522b87be134c78b8ff58c9e12ca79dc4491fa51f168a581188e3313f479d8ff48e1b175c1eb85350d6a199430281df0e321c3434b87c51c2948a63f687b90949489e35a85370bfa1f82912c67d0da1488e2f186d28ee71dcc3e252218c0e0f5438651e987b247a290fc5bd044148762f3821ea4370e141bf5187a30a461c259419d833a3b5290cc5e70441485e1ef8e50a42b026c03d4937926e24d285fc60f217d0a161418284a31b19f42f8833b0d9d24f62dd82fe926f24f42178936a0871b94668ce630dc1307e14f865e92773bec72846958cfa41c207ec0fd231915266a38cd1025a307a1fec38312750f4e2eb83830bc61aec307825d1f7207841e99043044205c402983fd0a91151629a87790eee0cfc3f686950a89484e33e8f1aa42341e4318520f8e121f8a2afc1930abd38ee27c8ec294673ab42d245a78d721dd42d34a139c763aca504ca130a0a13f45044a13946613ec509520d8c1e3b02905c3cb08f948260e38266a283450476951d988f2195432c844d08964762903c117022a3a72823c029208d47ee33e8f168fd747ec194431b863617222d3c5a70fd548162bc8634a3b347642e451c58bca4712772cee51f69480e1ed8408a393452c8e4517183ca45c28dad16b07a246d2900c4bf24013ee62f881611f7138fe1e683908f4338fc1fc471987ae130c22285350bae0e0c3d08718a403138c7614dcf888a373a3d0c7a108b947fe307836ea3fb16fc32f51fb83ca0d1a8c4c27d231147e68a4865e8b4f169c3228306a3ef044c45251f58916407a8f9ca9b1ce10c96194832504f60d1a8f8c4c51f69465e33b9196a3df0e0c1fc51ed8c3610a28f5c13918a547a630387dea3cf171c10f51e589f63b0a665c445199519fe33f8f70a3c73c6421b51e185020ca28efc165034d45be29b916ea3bb009429951db87ca12da8ecc1ed03d2005a8ebd03b02311e9622e87a50fd14756224865e850b0a1400b51d38c360f942e451d1871a101a8e7c1a305b5473600580c6a397186c21151c9a07604828dac02b0b2945be34687ec9d371ae43dc87bf0fda3b842d3830e9ad70f341c44c81898646d263fc3991d36203263dcc7f18f63202665c3d90951304e6b58c13028e332a70fc4450226130c1eb916f1c3d3eee007801302313e5e09a8c1e9ef73dec7cb8fbb238f0ddc1e78388a38b0f6c20551738026048a7d9c67f1f652d065a08e5c9b8f00ac01282669ad33534682813d197535462ef87de997f074c1334c07980e32fc0a38d52998f02d48934c7f9902115c22d8dc6981f303c66381471ad12f966028ceb026a2f92602c131025a30ca5f1cbe3180931ee63d845518fd30166a88cbd028e30125f1d17319c204d45f151c3820e40d28e0c1e504f60cd41934f6f866a3dba8dfc4fb0fc546f609a8be0a377009c0128300a373422c4008326a36b11148da51b79fd6372a8dac3d7095146ce02180628f9f1f3c0208222a363028403351af8b5a16ec202437586ea0e3a8d6c1d3060146ae1e6838ca26f0d7c89b4555a32e15541c44ea3801e3a8a4f7c9ef0645365e0148d95805a055a639cd9718e6115c6ca51a98b1a372e05181569b9340ec08d4c819b96320422c8dc8a34f0df422951a58cba0c6425c4ed5848e3b541264e6d9cda1db423f51a3850e1f0c1945097a12e164c71a51a1893a040c08782dc8aab465c01783cf0aa91f6e3ed81a68aab060c2aa519f8bfe0e6474d855ea33b003c229519b8d6e11143f55199a116200419451978aae425c0c151959dbe) (ReplayFast.packedGroup 6 0x48123e4c10d0f914b6629d853f25af072c0d450d1a1a22b9a80cc5390a7a19347ad838e878b4b5c5b743c3a0320f141e18b7ca03340645c852d79716156459552d5877e0f145b2509d8a7614fc84e52d388ca1ec2968c3a916bd4aae52e89db94ca116452549c393b64aac4e152cf8546433228cc51916092b3e3378acea59b116455352cb820200c21a5c9790696255a964c1d70a7214ec3268f4f0e564aca963ca9b09d14b160508030a5870f44960c1d50f5d4afe29c853f254549ae52c8b4b07e62d3a567c5d524d52abe0c282a1044129c65578a71025a2b3a95ec1cb034d4aee566812515c54ae65728aeb05222bb295bc0ff1b954ad60dd81bf16114ace2db85af0c6d4ac629c853f039a3be40c252af8a7614f423983aaa55b16dc2d7863089d3196c29d853f05b213a481445198a322b92955c6fb13c14aa629c853b254f00a4013858ea51314ec29e92888dab1bf436a52a58a7214fc10692a3839a0612950c52502b548fe205838e962f2bcc52e8ad7011a03c458b51bf8d560f447684ef5837e3bd2186c30d13ad2a7605a8a9c9c1311cc211475187a2163a0edc1db0ea135966b285230a4238226b2cd650a3a357a7f0c48b1fc1277e4f089db0dee277a816c6eb237d34263078d088df31be491f89be8df31be44ee86ef13bd1be681686f8a53f0f5c1ec897c997f028c65f529d8dde26d2471c8e310d12356478825111a94a6e4de86ed13811fae3f58322a53300540d083a8a2b316b48ac5125879e449294bc2850cbd381e7068c53082e381a796c6751e594a561e484228acb15f42b25293822a045c00b4f998be63b2a6f0c2830cbd1ce61ae8738991b018c03385e700851d760568f988dab1bd44ef45678be21b5211cc2c50ace08e22d1c1bf0eb908de6eb8c8d08b23782119c2370b4608ca11ac601046910861ec8eb31e1e1082948c12718714a3e1ed91eca51b1a2428186de9d271a3474951f98cf21afc2df83eb23f147f635f91fd097512162428812a4f71a1c36f4f63888a3d8a3d7c53b0a7216423b0c3d90b5508d61a5876103261ebc11a51e983a206128eac28703de0ca27d9c0431cf13cf63288ece9d2717fc7494dd5866a470413d8fb323863cf233ec6bf23a919e633c867c9917322c22d8dd49c970d843724e198aea15bc4e7449789f6125a33cc6790dee2cf493d44ab8d7212aa3bac60b1d9112ae27d811307b247a43bc87bb0ff6191c255473782260f6472587371d5a1dd425586471c314a2e18f908a9f6301b48f284fb1f614a261e583a88ab718042ad4fbd8bce3ef2910c6b924414a1e1ef84cf08094a1604e823f241149ee93d8874a5070d4c1ac893ea5031834211527f8fc6373c3dd8697067e38521d0c3a1084549f61f291828cfb19f4439527b8cfa21cc3758678951713ec54552798c1e09749064fc78a0a3f1a93bc11d205e07941104ffb89ba149a06dd16f074a2bdc7fd80db1d691dde1c18776a3d3077c8f44a8b9516131479c52759d3612aa939c5910c71453e2f3914f0c6d49c6327847e9f8f1ad430183d50fbe1de44098fc7060d1ea6067818d08db1ea4236526f8d6a09dc3ca8e8ca37f1bb44eb46798cf221c263fc68d18fd45b68b691bea4db13dc784526b899a385420a86c6a4d31bec4df5267a3221372932c3df097515a630985688c5f18bc2e44fb18f761e447d852638bca474a8b6cf0f1f1528fe3788a3e8fcf13d48b687e6a4c321cc2628866a4bf00b4015925d8b1e1aba92dc5810c713f463f187bb0f120f5c1c185d71fa2373a92cc7e30f163f2292bc42324ab0f241d550e7808e0462782c5e11e09048e0238122928707a4873494192823f344a1525388520f8c88a515d8f221082090c65f207612bc090513f813a44fc8ae807ea4a3417406e524f8bc6493633a86cca4971a8c238865ea037032480d52498422454a923c289065148ee050826ea473183c7644f7783d63dda759c44709e63aca913c5e7217d2c5e3258b16898f13cc263520d8bca18da901c3d70fbd20161318804a3a71b0490646958d761a528d1c1ef2345439e35f91d2a16f1a249244fed8d7e48e233fc5390cfd3f263378fec9f7317949014fab8d763ee270ac66f1c2917662ec8fc89f1305a487346338bca18ca77dc4d11c423bec7fa4e218b5a1b822d2c6fd13b5166622284c50b4a1b1c2cc859b0fda1ee47104f798dfa2cf6762886e9427102c203904d07ba445c764493392660c1415c90429267081443a48e58cfa3cb2471c4bf10cd233633e8f5a8997132c4c6483f90e613344304817899221823fac3e515ed1e860148f788eef0f543d047639256239412888cc8ec309dc3fa470d8eea077c183468583c60692332c5e70c1e42da2efc5d111c5169e3068faa890b14d42eb86b90c0a077c3ef43d3886a24ca19dc6bb24750816102848485331a7427c8a12840b081414c86f10de621bc4348e330bc61b4c26885e30d9e19f433086d3097a39241828839201a219c435886107a61c344194299840a392437886f3053219f436786d10b96178c2f885ef137a2374268833a85331a4c15c82fd040a1bc41a786d7060a0a6449582e306d636ea14cc6f310d208142f186d31c660a643678661097a1a4c15c82fd1c920d3c36b830510720b8c6dd8369103e21ac1e9886085330814724827722ea20e414c886a8677)))) (q (q (ReplayFast.packedGroup 6 0xec41e083b525ee2d92037c037011e0152029c2411ead00d6029874700de2ca40cb8199166606cc01a8af301e2095c113822d15022dec21e803500de2ca40cc8b330366156452e82e5162d10f60cc8b3300de2ca40298747032e06cc01a8af301e22d8c2ac8257045a2a0411386290e261e647a0840f21c610f212bcb630c52156412b40358216066459980530e8e01bc59481970e3600d42854571813e397201ac2e500aa00d454082eb81363972172c5390a7e07cc0fd9023162906660cc82eb150204cc5aa82e5024e2af46638ad685d7014c3a3806f1652065c3938571162a065457980f105d600fc74e80a725d62d2c1dcc29701850bae0378b2900a61d1c0cb8571162a06c42ac819515e603c40b18a5d05d62d2c1dc81f302c22c5c0ba828d06820c545aa813716d50ee658a81b1013a074c133900b04de089c5aa83b909360d6c43a457183a6014c38d85390a7e2e340c29011051a07cc52e88c1160e03a456b8a9d15790bae0ff8ef6832f2d8c29c853f012e022c0488b3315022974975901125da2d2c58a81f31ded014e029806fa13a0b441668abd032e2d52029c0c116520bac0378abd01d2014c2ac871116c6024452e865b0a7214fc04b808b012a2ccc5408af303a64044975810b1ca515661d885390a761c5c5b1419782922daa037c2eb0e4604043748b550e1e1cb4599806f032e297434c8a81048201e400580dc832f1c8c387872d16661cf41d8806f03a6040417591ad16521d34060865b0a7214fc8088b151ca6058c0d887c7032e3f7c5b6855916be0f245b28b6301ea15c438846998e461c3c3968b330e7a0ec408082eb235a2ca404280e3091e2d9407a86988e7b01bc0e992ca80df14ec29e8029013a02845408b6314ba01bc207841725a11cb659485b70b8214ec29e824f03661cb4124873d0e9600a403a809b07522bcc5b18b5f01e242e23a5c10105d617042db824f0e5a092406e800b00f6038c39e8b2903661d2c5b280f50e220f045b1474b8b6e16fc704473d812e2d8a396c6e916aa0bac2db86e106dd1c5e1e08a1516ca1a94818470f8dd22d5417590ab044e0dba374c34914811a6602987108ae302540488af30a17393452e42eb8b6e0bac16786e916a9014e29c853f003606c40d981b7162a2ccc5b692a52022014c52e42eb85721cb455e80e90152035c5b5845f0a7614f4231846716ca49545af42e585ca2a0404e82411eae2b5c0928e5d15e50b96096819995e606560858dca82ab06dc3884053818206540e987970e7a014c0aa8af30216028c0cc8ecd13e63f7c13741998146042c5b1865b0a7214ec32682f1056a40c42c592f3257e43e41e8861f04ba2d7c5b2851d087a103c20b8425150106565b181d30f5a1cf432d815515e6042c0518e53235a43e434986a516be2d942858b6a82ab054c878815480432a8c15c92e31652196c29d864d05c200847218193162a0acc14a8842810f028c04382bf14da2af2043c699014606340ca808702ae2c54170865b0c9a043408280ff0d5a2a8c1599029052a247a043c1d50c9a021c016872b0f5d021e17582e105ca065458a81630146008411381b50b6e16fc29c853b0c9a0f2c1e88b6316be2d94355851d0b16187c0438a5d0332022c540803f084601f20ccc7170f6228843a78198810f414c043874b0f6228840ccc39903310bae0ea80a30a7214ec3d78fdf1da10b960ea853b0a7a19341d887af0d5604345b183b516be44542458e7c832b028c0da82e10a7214fc0e690111c86297408280871d0a0ec4018408781222d8a010c08705d61a642b8802115e6028c08282e480430bac2b88699004206d429c853f05d21da43b7874b032a058c38a8b15011a404452e457181ce03dc6e58af287732c540b18f4685d7021c15c82bf0eba2af2172cb6305c2196c29c853f0c9a1c3c14692f10122022c52e8a8120224bac157402185c2063429c853b0c9a1a641728abd20520afc0108b6d0d52258c2b8896480430b8404382e5157a0afc34c8021003a0ec42db85bf0c9a4b04355810916c61c3c1da828d16be4bc478a928885cb0ec432682ea810f0b843268e4305ca0afc55e808707620bae1dc8b6d25821aac9578b63076a2d7a043c2e11c860b9415d8b55256e2bcc0438aa3162a0a5407981b50e2a1dbc34c82ea810f021c0468a8114ba090401f808300f115be2b78b6c87730ec496a83b925ef4abc5af52b785c2390c17282bf256e2af2721c65b0c9a4a941588af485cb2a8c07981b5162a058c14a81950e961da4172470f836a2bd458a8163032a1d2c3b4870f15e64bdc7218aa301e60b92721caf5162a1c3c57992f7036a058c0ca874b0ed2390c55e80ed0d320b9a97bc2951b960414551470f96c6025407b8b1502c606d40ca874b0ed21c3c50a92f505d11a6634c92f58d264b041e8869b16c94bce1d892c114294bc65b181b505ce1da43b7874b032a058c38a8b15142a0ed40e68e5916bd4bbe1088268a5db00fc84d46998d322db2975c03f1cf129062db86e996d61ba436e8874947f40b451f8a40a5d315bc2b689d6a5bf4b7c092812714dd4b9e32686a90d5604247ef52e58b7e16bc8498030a37f14e429d864d237e1aa2971c53b0a7e071c0d450d1a1a22baa970c09b22794b7e558813914e94b7629f853d008e02bc00b52db862a0d02902c27703ba) (q (ReplayFast.packedGroup 6 0x43f2056c09d00a5015e0598741213a0b341688b5d025e2b32011c001036a02cc15281070e8240d484e82d125760a943a0909d05a206f4559812515a5000e5c881bd163500060da8005006a0f0c05985390a7a000c5be8b91012a02b400087c1020e0e3c532903507de2b7c88282e70e3d000600180cd16e602cc002803516fa02545c883c30a7214f476e8aa920921c4438e8727071e0fbc200800114c9000e059815321b6001429c853d00060fbc1c74003800a00d40598255006a0f0c0da81c3019a000c05980f90186095c02b871100461c6c3ce9105032e2a948e18ad8832f0f140839113032d0f1655384131555015e05980f900461e7402b40c3806a00141e181c3016603e429c853d0e22008c38d87270f3a00043e08057a226298a000c1b5000a193402b800101860a3486e86a71509000e05980f9000a14e429e838f0802279438880230e361e7421b8b6f14c6441456d80572246000c5438465153a2b0212ac0830dd2279401f9110819b033400241c3816600145c580950e0603e41e185390a7a06ec535871100461c6c3ce90dd071e00a41f78057224610dc0198a93081e01ea0ddc00504aa00d20dac005006a14e429e81b50a2a06ec3e08a6a8377001401a81b50a2a02cc38983c30a7214f41c783ef08022994531851f012a0f120dac5c10cb614e42d7853b0a7e06bc0da81c1038606f40db8b3116162c8c0c292a51c862a6c73441b5835e14ec29f8b47037e06d40dd8b39165e2c7c0d492c71c85145605680b30e260f0c059808d0e7d0f1601182e78f3a444a0cbcaa7206a2b6a066c539214102b686c80b2806b001429c853d0b5e00d42df923e806b02cc0028035012a024c3748b8116fa2cd40cb80ad08ae2a9a056d0c502c20b945c085bf0cb214e429d92dd097242841e280cc806b1c5c01a80ad17222e4c22b8aac819b22f4262889c815b1c5c2b7403585ce40d401a82a50e2e0f0c0598515015a033431a8a9b0e2918d62db85af0c6a0a94059870f0e461d0439f472383a614ec29f82e503520b440928a6e815b00d41528717078602cc28a80ad019b2b8c56f8ad301f206f439f40ad8e2e02cc28a81530a7214ec0568529115102b629f853d0e4602b43878017007e2a4a01ac717016614fc29e864d0d5a033401a87250f3602b45718017007e049c5494035800a16dc32d85390b5e14fc326863520220abc73c800b0069033617380cc8e4b1e6c391d2bb01650b9e17380048e2f065c002471581f203ac562471381f203dc5a1470f824e02ca374c09513ed1a5e5778ae505ca2b9c0b180a7007e026454a86590cb62ac405f82c1249241545768725077102ce00280b3000a1a5c75d90dc8d2f00148bb85b70b7e196429c85af0a7a40643708875032e385c318838f21423c0c23b84230d2d1ac631190ca8d33428421146978a7214ec51f902d0fa62e3c5ca869725d2290a2b7c64d255a1a9c3cd45598b6e16fc214450b85a2427221ec09f2279096604f8258816745dc0cb80b285cf00b486e4259821a055a12bc00504ab14e429e87c0847f16dc29c85af0a76162c9608636804300845c3841716ed07ee56481fb08c2118c55f41fb96e6119c562419981fe3f6a0cbc5390a7a445a059cb0515fa2be42db85af0c9a05d201ad0dd005a031a010c41908362dba002c021000a14b401a4005804216bc2df840516d20014551864d01661b345614021800a2a8c54d802115ae2dac09e8abc804300d40108af30a4a2dac0028aa30b6e16fc96e8a810852065c0a38abc832f041432c853b0a7a03f40bbc477075200a40ab41758d4e18c434b862313ad055610f8346818302b474e40aba39a0182043d003253501562d790ac806b2dac0028aa30b6e16fc32c853b0a7a008457981051d76056404d8a81085205040a383a915ae2af4057902508ee421a010cb6b004204ac56b4021826204d455e8a9d150100160028035167e03040df81bb1666390c58a400596c600d459f80f3000a2af4054805514ba021c061872900421d2404b819716662ca427492e2810f00d459f85390a7e0a3414a8293162a2d2c10b818880ab001455e80a916c600d459f80f3018214e429f80910042030c1468295162a390c87a818916662db450a81f30c4e0962010c0a916c600d459f80f30a7614f439287290d621c541d88a15076a2d7c1d5845f01ae0ae415f92d9165100165b18035167e03cc060865b0a7619340cc82570ede1ca404387110e8e015458a82b3052a42ec0618ad7014e00140ba8177216229740fd8b331086008417392f50add01565b18087033200d459f80f302aa2a04388871b04ae1ca406085b70b8214e42d7853f0a7a390c599823f051a030c05380010156005c56b804114ba01540f991e91cd62db431a8b290492189c1168834847f00d40608e4316662cfc07985390a7e39fc87a818916522db40f9825482ab2d8c04382570e52066401a8b3f01e614e429f843d166608fc58a8a9d15ae02ac061828d052639fc87a818916962ca45b681f3042e055452e871b00dd08fe12b8729006a08fc59f443d806a2cfc0608e43162a08fe85d8a9d15ad021e01a8b3f01e6020c04b808b012202545998a8114ba2bcc043803f165208fc03c425796c61d2412b80970116065c5998a8116520b960e3823f0f79095e5b18199006a2cfc07987148333) (ReplayFast.packedGroup 6 0xac2340c6790d011e2e33787a48f0b19e4775476f8bca284a3b4c35d24851d761e881d51e151d3e2a7874d86ee445a3a5c54d0ac60dea2a6c6790a991d2627884ef13391d1e7e991d68e0b481c382474582660514662474199ea105c67d473d80da3a9a28bc51b0a2e3582396cf03211a0f7c8338f5d1dde0f2473384070a5217cc89947299e4a034c8b1904c8e4f1f8c3c58e1483df07bc8a147258f663b4c2f283db0c1a14f429d8001222a0e042138fb921262c8412e90c48e471ecc76981d50c1a0f6c5878423228202741e58e590c9a19643d78491169211e238fc7b31da607542f2860d07b6471420280a10702000475791d304cd1c7630787830afa19947828e6a856719e415947179d063afa324c5e514ed128e89688ac861f111434585f7069e466c32487e1101e3b8436f84a3061d0cce199883885e70bcc16b47158d4e2d9c0eb8f6a85bb0b747e082d881130424044471385e219e41408f3105660cd47354711a40e19f2387c22f045a361a381cc27183608ac61b46e98cae3ba476046dd801e45ca34bc5f303ce017410f46358202494433c82fa8adf0b3c15b867924a101de0f6807700a11596018916903aa1aa228fc5e10b02457a28ac66d065e48f2285c41b1b4d13a60998145197510de36685f10679105671086cc846b077c11a407d80fa370414b8c828033006461e8c41082630ea1e3c2c70cbe0a6c59343c58c1a41fa1e1c3f51b390ee633c8e36873719d4367407d852201f21b8c6090ac90b9e262866b0bb63ce43f142d18706133416842e5869e0cc490242d19f2a105471242a58d1649ba12bc23d05b509567f482811d72068c77641fd8a6a28420e4c1fd1ad9070e0a0813919910706608813d17bd06ee6838ff3198106de85484a6836b19bc78f416384ea19cc26685db02c5065e33c82790cf905d61c18e2482c70cbc76d830882b3448c20b91e281f30f1c51340d991fe03361aa88ea81870b3c059ce630dc20daa053cb7f1eca0eb2044d0090cf202c2042c2071ed901f614a8c9080af1a3c81e40238bae1f3200dc4df24ca136a00cc0191bee105c6fa4019883610646f94005800a000c00c815b1561001600c8083000a000c558802300362b3400083810b6e16fc2d7864d1582022c53790fb080a14940ba8ac4804700041c085bf0b5e058403384d50809006e0018019156200041c085bf0cb216bc00d8525158e10142598ac28037006400285b70b7e196429d853d1582022c5378479222a108c815401980320014011801b01063972011c08300020e042df86590b5e101480090fb205e058425c8ac31702022c546401b8032001404185bf0cb2006c800902f02c2007e25d84dc8037006c00c80050b6e196c29c853f0c9a007c80882b30046135429286ab0dc221d401a8053946a24bc375892c806b08441a3402382b6006200fc019000a020c2db85bf0cb6194c29d864d003e00fc00e902b00f2008c0ac8ebb021a03641bd8422804716dc2df85af0a7614f429291d9084636541d5401f811229ec0458b348037006421e80048033001400186590b82196c29c853f00322be4045809714ea2ba401f82e5003a431480892eb017e07cc193801f219a13a495c90d1106d00660018af9000a000c00c801b010614e429f808b012e29d4574801d25ba40440298696803f000c57282e515ce058c00d80830cb6193414682af2026074c3a29055003e0ae4577824104da3b141b4401d8a7e14f47d14005800a007404780850122020c2db85bf150e2cd41728b870dc221d436e8b57048210941b7929522d240a200ec005010a02440008ac1150e2df45c3813d15b64b74966400594c6022c523800514be00740018a5100020e042db85bf0a7216bc29d853d0c9a1024531809714aa008c1e4852507561b84366848b10ea4b04535863113e228fa011c001070229a4526813d149e4b74955401d800a297c0018a510106196400e8b5b08f1007632d86530a76193475d837a800b29340028a4b015229a40118035003a051c523401d88ce00041b8800314a2006400e8083211e3cac207839b02921e1452d8733048a035c52982bf02be295a01ac13d149d008e525800314a20004011852508b6299a011c9db000100165268a630116291c96e8a4f027a29a2001c9e50006025404186e925d600fc1728b4f1656008c01a8adb000a04a45ab40358a7e14e48088b1921662a9c77b81f322a5008e04a853f000614e48088b190dd20b945958163007e3a7405392eb0032006c04185c10cb61d143a4872900462b0482a801f05722d5c1208f5700fa2dfc193836a80472d3c06083b9154d007e00d808305824152002c24100f1000e0498095166900060029177000a14e429e91170a7214ec29f81b5000206bc00f8b91000607040db8b37165a404484e80c3034d007e00280350a7214f43e0800100ae06dc01181b501660334595851f003d03360008057037a06d40d781c101f2142c06640f98b8214e42d7853f16122abc5c640cd8a7614fc0d3909d059a02cc0618b11025e2aca061c5390a7e06149528a971f7a1e6a00fc01f03922ad40928ad5025a04bc53c80ad1649007e00f801b035e14e429f850b1532294c3a08b8d030a0a340f980c280af008c000801f003606bc0da80b30a7214fc3818aad00ae2e340c2828d03e606ec53580c39182))) (q (q (ReplayFast.packedGroup 6 0x14e437686ef06ba0d541ad84fd05ce128433b8201034625444de898911f225cc4d38fd30bd61b047f481eb0876122c2a981110d56181c17a88dd00be096c3e1821f1d42294c20445998cd613f436d859904e21bb41ae835506b60d2426286650ffe1ed47da81110eca1d4c7f3893e8ecb0d7441947539fd2215a332c6c711521d920d1c45f0cd613f436d859904e21bb41ae835506b60d2417384a10a7219dc1008951131223e44b98fd30bd63fa40d186c11dda40ec8d383a3031a1ecc8cf899684030d7427e82e7098a111428f858102e2199446585dd1e6e201c3ff87530f6a12942d4918b0401232e4689239119519961ae835b0692199406688e70c72083483747658b961b0c77989c7217e23d2303c4c523e23a2c79b42c58cf2307a11cc06d0c0e0b1411c87650b524572319c3cd0d463e24319865e94a7153c7c4874d0cbd294682e9086904f043424c41c3824e070a412c8271049293e5fa8d05025a3292526cd791b860a546494a4b89a23ca2348c4430d223e6a0d4c66f0ce621020b6c16d0351291e6928c6b052a343a521cd2d1a5e0fcc5d6423584a208d2520ca411746023c63a4a418122025c5d0477d8d0e1df251fc4e702263b947db4a27839600c202bc27300ad03e607c8422831305a40c441ff9e1a13620fcc1dd246d07265e281c903f207fc5e041c983922ed2510c4fd142f1414443491789ea13e444245218a461484705490b922e10bc4854435886a10b44474a139156222643d842f111109f613e91e91db127fe1ac8832939f376464784591bc525ee4bd86290c4a34f24bdcd150c4634724b3c6251b61258690586a68f2b11143ca495f87e620ea4adc4f113fd25164a285210a4637aa4a2cd570a3a3552489ccb7025a2ffa487c02f00561262392c6030dbe42dc50a868b12bd0efe2a183bf202d1c8e3918725246923ae6b88dbb052a3212474c4b1023523868228e6b0abd061613e81848fd3112472a47c18cf20bc43544767885e45b23b0c3e923f11c7e33a8f0c8c2b009417d455f84f20bc415942558c02157a126c3831e3a3f220d1c61503d60d7c0d18fe904aa3b54023824c8e3b310409c8d348db307440eb82b28d0b09d40fe463386ee0e322d5c1e10d0916762d0859d24510d3e94188e7069e23aa1d1c6ed139d0e7e29c86770cbd0e2e0cf84e5241d0b863938f611b9d0b0e0e682ae833f1bd4377819f10dd09de2bd824f8cee1aa20cfc9450c1228fc548857d06e209dc127897b1442139447e8a83033e1c7417089771cf60b0a170c633220626344e580f90b550b0e4a28a3f152215f41b8897b144220544aa868b0d3a266c38f871d07460e7c4c6851f071613044e58de51af2150c6f84277947e25ec2728815142a181436f868913a6289c1b88393097e3ec2127ca3f12f6139440a8a150eae1ad412782770c0a077c36f863f0d161a244b3896114e62e0c2e5876112b509de127897b102a139413b86df0d16255213bc6030b3a28fc4a28a91031a15f4127897b0dea1d9c35a86d90f82244c474844704ee0b0c3f482e10cc21aa23e0c6d9147e2a440c6857d049e25ec3b3877b0cca2554470827705860cb4170892f0cf21aa22d5c4c116e9093e51f897b09ca205450a824f1426274a127c815049e1a7431f860307b228fc3ab86b503be251453985cb0b55093e5208a3f12f6139440a8a150eae286c304857d15222a0c0c6890f248a3a5412791030c66285c3e089e6948325ec40a84e51482290c30286df0d1226aa521ca3f12f6284c4a24a41947e25ec2728815142a2e0c4e9494592f6251251fc97b0a0e1b5c37c446986e215f41c986a7090211a2513c9ab1706266a489c91b121e2e0c489494589ca205450a89d29283103c4a089449443141c25084db0dea21bc4bdc97b0de60f9c438497b902a139450a886c928b251475c897a928315f45418940942b17f493d4a13950623f2508d0a10e5115fe0e291de8a831aec30485e30b91066e0cd857f0a810f9e2f18a76838f07540e3854083433ac40d080db1c620f9c57b49f78d6e480a4f8c06500ce002c7e749ed8916302a4f2c0410231276e132863892cb179c5788fdf0dcd236e2fe839909fe236a4b1c58113d922761ac889c8c97041c80d456f820215ba037c08f0366192c037441d8d1a0e642ff84f307b2111c3c7841c90531b0435f811c8f9b18143e6431fa2f20c7a1e1c829078636bc1f98da087870fdc1e14829977e2eec1f88bb6904f208c41487ad104d0c7e4b1831f062a056c762836b06da3efc307852521a6493c1a1431f92c6027c051809b1e6223044b2836f06d63ef418f83b9049239ac8ca878292cb3cc446086e092c719e472e815b02ae1254355489d8326227248fc22103ce079408c48c18c1647fa456c04f07d922a63348e1a913b3a4c74f90b6835706ac7c281cb0d5d210e2458526906f186430881a6906b3bfc36745998d6616623f3c6b71ec51c7638e906c85cb1774172451584ea1452210c4f308411f8e32e8e6c8e6f0d4439b47e18bae47ba3e9c66b15151f3634487e68f8312fc7e847bd88b200020f7c04d03dd195632a80888f671b047bb40cd86ba03323d7c53f1bc11eb62ff8c7e8b4b1bcc2d2407787ce01da12ac35f04a91e9622590d48f3b19e47c047998cf23dc23cbc67920e50abe33c82ae856b19e415a42b18cf2) (ReplayFast.packedGroup 6 0x3032529c0bf1d3928fe2ba90ce925324a4092812b19f5282e5fc812d1959280609a8bdc8e8b2fac3a28cec8c2f185c4e8c429138b034c1f183aa925334ec0988cb08b43025449441bb837616845f981451945270e652812b19b5269e092812f026234c246fc0f111bd262e29f865e92530eec39f4927924e15b449449859a9234540928cd492eb334c1f98cd48a431444290495381e603c40748cbc8b5316842d48133025e2f724a7c6e316fe3ff24a4c62319b9251e0e681d3055925066128623185524fe3cb904292172f0c3118bba811b242c04680951775242e5d880911a9124064808c0c9033070c40c4903998a051c6b049018e8a355247dc12d026230a246fc0f701d6317246ec0990061235e6a486231a9d234663c862318e9233e0e681d30565232e6018cbb028e3532415c82b0dee49a2463c99b13a61eb44da484d8c3e21322e1c1dd119d16c62d885c30815214603a80a4909b277c81686f113b920c630f8087810e270a415c9c10dfa277240ccbd318c204b462b47e38c3e240448589028f6b2fec3b9c12d19611d960b687830569035e3718f86815302a406b4755826a04b4681475391ae094447940e1816a03823a7c62917991c763148c9e8e370d3c47f46ff8cee38d2374c10d22111b6e35f84da8d3316bc2df840884a706cc12946658ade1b0435e836a8caf0a04722464b85121f8a303d00d107116a66558d07025a2fda2d0c5a1027e04a409d8bde8b4306ec093812517cd166e35482db254e05942ab42d388e20b4a0e1c0c3038604940958bee8b332e945cc8147175d0c1e42b811310cd07062db8675066e057c73186a90abe1d3c34a40c38186070c0e040c397e6328c0a38d0c80df19d40038f5b02b50166231897e800f056c5bf8f230dca3ff433a86bb01861aac08586e10b6e02c435381d70b5a1b3c77d85a10b3201640038f7f02ae057c87782fb060e10ec16681f310c201bc5cd8b9708b22e7a037c3f3187e30845fc8bd7182e0f0407a806e877b309c5ea845b18410166061805882bf0bc47a940598cea1aac35381d7021601640f986e10dca16b4367830705e2195a02cc67502b61aec0af86ab02161b842db80b10b5a1b3c37286a71df601640ab8f7f21de10ec034814702721c7463584591a7d057e33a85250829016633a80590c0e0ef40af90c6877b19d4292859a80b319d402c8414861f3364669845b18b50166051809f004e00a400386750d261b5c36186bb02b6141c5bf8efb0a4a3b1437086e51eca1aac332830f0b6e15bc15482c708fa3d9c02c862919a6316c22c8cd680b31bfc40c871b00b2106450084f71415016667980591755001e00380c3a542181a003c0070cea1a9c061857b061f19d435383cb0d56075c96486bb16fe1b94053856f16c1030e33a86a707961aac7628f651e9d001e2d08675061e16a433a86ab0d4e075c35d82a1171a001c7c481870cbe005400880c3056e1b92061c15b1df6455c22940078d320ce433a86ab02161a9c0eb82a105f61b8c15c8b8d0d76192c2cc857b0a9e05e40d3815b1df604743728e5d0186020c04d86db0dd2326c64e8c7118ea2f6464b8c5f077a118c20d81b301de001a374c4591892382c0a38cf68db734cc678813918791a6633a86ab0542042c35381d7060e1b922d0c09f0b410c3e2cc830e8ccb19d435586a7021642d42d48657866e410a303c6750829168633a859b9cba1aaa2ccc675032a1aaa21dd1c70cbd0c3e33a86ab0d4e075c08586e10dca16b42de86cf043e0c1c178863b1cc50c1e17d8361067909f68c68279109e0c1c2cc886f04fa19442f186cf05360cac7ad82050b32147c354856b1d8a0c3a183c30710d10c3e40f886b10c221d470a877322e90c1e18782050b321314138865110de207c844924f0a3e0774195829b097a21ac18386a90ef215ac19f8a3f1c2a219c8fd8860861f166413c884f04fb24cc43842058b3209e42cd85a1231a09f442882050cca275a13ed18d0b42195c32d865d053a0a7c2cc86b904f209c432886f1109e1bd43678e490b9609f441588b3137e077429a843b114219bc18745a184f2168430388548ccb195c32d865d053a0a7c33245a18cae196c32e829d053e16848c686659c9209f22d0c5a1118e181e14f86510b53388436745a192661662260c8610982219a2cdc29f1e7908e60c98501073208e22ccc27b10ad165e43486fb10e5154e37e8868898b09e4262855306aa0d3442a455384f213142a983491e41154e1a8834d106113161a4827904f621341ab835b10663c8442f44a5888e3d14759443b89a248921d1c48b0a5d0b9e7528e6484bb0ce4719425b87b61a62100c65b0dd1068e27e84c50dd619ac17381a30dde08043848809102a1b1c4548a150b2e4a3412d83a313a226944dd89ed1389096e37686ef0d86096c8168087134e271c2458f6884b7096c4c5898312fe27b44c2425b8c9227f44e4420189fa068c37682e7088a1314375866b1d863ed42528111022616a42cd85a10d8e201c3ff8755101628549468e4704b64a7c4cb8999132a1794539820084b71bb4432886d1f4e262c5c189888403096c1008953128e25245c1894e84b723ec47688ef170623da100cfe912e225044b541a386ba0d541ad84fd05ce1bac0d1902d12ea254c47d898b1fd2183c088920d0c0e097446f41a38b32)) (q (ReplayFast.packedGroup 6 0x31da30cc6230c5236e466e81471855015e5bf8007226a01bc08686e521921b842dd85bd0b5a1af40ad815725b614940138221156a29cc56184b30c9e2c4c38e8fd908b6181c57b8a74800f1b842dd80570c9e19d425d80070ffa1862093c12b024e315230cc6191e46187c4878e4104d918665bf80570cea1a7c37085bb0c9e12ec7b2848109ba2b0c560841c800f1b842dd80570c9e19d425d869f021a372c003441b8836312a003c0070a4a0a4e5618ab480af1b842dd85bd0b5a2dfc37286190926125456984bd0a4a015c36784dd0976114432e8f6701be0c9c3368ac705261a942ccc0c30e1e188c52b429396fe1b9456388190186070c3878a0b17c62a5c2cc829312bd19b637085ad0d9e16f437283491e4608842ef851590e620e4419851510ad015e30c8ad30a4a1b842db8b7f00ae2c5404e8a6f0e1e2184217c42f10c5015e02b861915a613442928f650dc216dc5bf848114de2b944e140578c322b4c24986e10b76137425d84411ece3d9424a86e10b7a16b4791861f06820d1c7eb8b11043e1f7441986a90ad621cc41c886d109e1acc3368056962312547a5820d162a1aa42ab92a695a718642968b7f1e463ff458886e10b5a49342dd84b71586186424a85b70b7a187c5378dcb04422b2c747862906662b4a58ac49509261592588c6190a5a1b842d6924d0b7612dc5618619092a16dc7b28b7f1e461af42408ffd06823f5c82f8dcb15ca2b2a30ccb7f0c3e390448786e10b6e16ec7918b0909be01bc30c8a6f00fe1ed2584c6e10b5a49342cb4b07863a04724e1c9c31ad12c16879803095fb2ea40968b9c949f293c66a4af78c4618a46c94af3873e46aa577d02f1586028455a45a1946a20e21d9c0010e7e16841d98b6e95af1aa414e8ad6918b16f42d6821f118a39ba576c287002d299e4f28a670cee40ea11cc3570471299e0208a671f7646aa573c041063204621e3c3c70d5113262648ab495cb18a420e4ae3880e17bc2c1840b07ba0e3256fc3d10d5129c626d8a7095b7114c1cf4ad9880e1d7c2f98a5f043e49341ee88b514e3228c55a4a538c9a196c32c8e268ee74b7c538403fa09600fc52945ab8b5641b410f470f8e1e2b64093877295b32fec0928bea959b2fac61682bf18312af633a8fd489af188c31485231b4a36ac5668c2a800f209c00383d109ae2af256bc6a9058e2c4a56ac6750da12b4e6738c31027234a2565cc2719b204e468c4ac7848210924c2cac710e1252605085648fc7235c4bd81250fc6242e31489488fc7235c4c286250fc51d3e48586250e9d293e3128cfc91a3293c6af471d91a2189438e4ac78dee21ca55fcab51702405255ec9eb156b2b0455f4a4f8c52352a505cacb1416049c0928be88f6b293c5638ab5157a1ed2566c3f302b12b2610891b0928325ec0938940958318a4560461984de09b430c8faa8fc71f8c4bd4a838c3e14ec29c87510d61128e21a8ac50d3e29bc3878a830a36128a562c8d712f6049c5624ac78c52293a562cc250c4a313a560c6231b6d2afe6d786251c1d2af609381250c522faa55ac6290e1d293e5278ab5024e04945f04ab5980604e465d4aad81362d6a545c09d0ac9293619b815f15591c3e6628c0d0272342a33fc61f068e0d0c33f879904f614ec38747e3824a33f2387c6b10db2163a358d0cb0d62189459a4703864a0d0a1e9c7e307a61c3c3818a8b1499235e6b188d6853f0a7c7af4a638f32298a541cd39024a33e23aac75515062fc2559d1851d452abe69b8131195d2a160bd8a8494e70f3471f8d6b1ece457c1cf8a730cfe3d7a556c3670abe09e45c44aa9a2ee2a62513ca27048a02923c1cd7b097505b63c1816d05652a9e75e8aa3954620ca552cd911a8a04c46674aa3868e21cc4318865103e0ccc28082511b21142e2858c24953316bc2df8404952f070c6028ca8830b0614158441d90da219c431841d10c906160c282ac95270c541a14a8d903e09444194a8b846235f2543c251103d294e32d865914a513368a482b0899730c46ef814719cd132626484cb1305132626484cd138119c6427883310da21cc435866b0ce12a1637190c0950704c462a4a818052009424e4a7f87a2164c015849c94f7411c7f5849c94f30f341bb912094eb33c46fb8147187929ce8c286dc81c3040c070483782ca20da4e1c9c30262049468d4213842629fa537c10314d123162d685bd0b6e0b1410f48598bda425a423c1d51e252106462885d065e211a387c70f0e0508562d785c1044501f6420885900f9081e10382150b9129ae2d785c1044129a635e910094cf44ac0314a658b663e3249bc5ad243d237e46f8936886b187c5098435086221da1e4c3c90759298e0848f3e94bf17cc2054a5d814a00c24acce8f07862562160ccdf1b760b046c04a5b8b66479a14bcd2f1bda050461a429595c2266a148c291052e322414a8d7285230a5c149829118dd01f603e8d768bbf173c2e985de852f35bc63e82971b7928fe57a81cd041a3d7c32f49c9841a09a24c5d0a52072262a164c2c902d902360468a5a92a704bc0968c34926f254c62c80ed18d90f4e30f893708620f4a2b9ca3f0ae62722046c0930119296e0468097011e2eca52bca57024a04ac6814a57997204c46a14a559a16358409e8cc48c2f034c1e486168b5336c40988cd4837716a40dd49039206) (ReplayFast.packedGroup 6 0x344205cce210da502be0578ff6816f106c700408d82120a9a003c6e1000e16dc03ec6bd0111001e5bf808d01ae187c03e8a7b0c3e3d94003808d038201f453f90c901ae15dc093407d82e2001c046810303821b9406f80b70172002c00890c90692035c2bb8f65097a1af4370839f0b6e418c53786790cea1a8c7c38e4b024e39e4808817b00fa173428a412791ae25ec56289410c4e049a0bdc62302fd05c604680d70c3e05c453d817b000e05c4050808d020614cc06f417182e205f40468103035905f60b8817b811a040c35e86e101be004c05c80b7073e46ac8d7417182e207040bd4171811a040c35e86e101be43242d685bb0b6e493425b90630525023630f800702e23c8c9778b7b014207048b3826d128e07540e9808d0c460a4441c41718382001c0be817116fe40aa0b8cf650c3e29fc0b8417d96fe001c81586e10b6e1b940e086bd02fa07640b880410d3e40ec4f2811b063a12bc80a41d996fe001c81581c10f6905f60e0852d03b21b842d685b70b762dfc003902b0dca070435e84050f6a2acc0be91ab2262299c6ea8e4b062a07cc8bf41d98dc216b492685b716fe001c81581c102fa40bc25141c184b2001a0dbc3430682085c15941ad893a0f348d786e082ff0a44493417d8a5a39020b8c0570c4a02363aa8c12800f187c003808d1e4629ea046c08d02e23e1c3718b7f1d1105c65bf80071eca187c53f8171011a001c5408f2b0fc502360b8808d000e3d9430f8617079205f408190c922f629fc24e88d70e9e0ec426b8ac482fb3d94003861f14fe3d9430b8007090209ac4c28efb0c3210720bdc52d04d505c6003810d1502055a0afc15f0c4a36720b1ccd51b62051c612415f9b4a18a46fc407f886e0d02003c6bd0dc216f42dd85b7000e19e403f8f3102be410c3cc83b904f60c9c81d8163081a0ddc319845302f638e48a24163800e19e437085b70d7a01fc798815f20863c8c1dc81710d4a16b43678f6502c61bfc33841638d4a0f347b38e3f053a457a0afc07f000e3cc4372879d19a104861628377046901fe30f8b7f0dc21b942db8007024210341e681631e463d940af826900fe125455083431526392c3cc827b211a0ddc22991ab0022002c0d6808114ba1b6417b817f03b101fe30f8f2302be09a45bf86e10dca16dc003867914de048420681631c8201fc0e08a930f6905a622281b682bf187c37086e5000e048420683cd0b7a16b47b28f23066a05a44e4855f06cd04860038f230dca187c09089c904d2157c19a83668243001c37085bd0b5a1b947b2861f0242057c249816906863bec7bf86e10b6e001c33c815f092a29a4090861f1eca16b42de849302d20d0c037832b051619e435486e102fa157c13c82db03a220da0becf651e46088a0b4c679043e0a840be81810b1e1aa20afc1210656001c37085b70b5a3d94791815f02d249348c69213095e1e5c1114169921e048400386e10b7a16b47b2861f0686137c264821f07a23d320afc90f0242001c33c86e10b6e3c8c3728f651612137c26c918d231229bc0af9043149a2a141594121800e19e437085b71e461b9418a8337066a29bc0908169049d0a2e35287e2849f20cc54389c282d3001c37085b70cf229bc2dd8f6516fe3c8c7fe8525096e2b0c55a856b106620941288aca8243001c19b84df1611001e090861f0dc2001c2068169079a058c2de85ad1e463fac1348499049e42540e6826d1e26419482681f30a9e133c7ec811d0b31093e5bf81210dca001c30f86e1081a0f347918feb09322a845638f6525b64234195816902c60f2438780c303862abc310829510c61f4c4334235a35622d41274121800e1b842de85ad0242088438f8b7f1e462a8a111c81f10ae20cc4368235109d04863708007081a04848268f2316fe1b94111828b1c822a841a0428b96fe3c8c03f42238d7a0c4403f80811c82003c00584cf15b646aa02bc057119504860b486e1000e058c82681210f6907ce2a78cc282d31af408180df002602e405b8af282431b842db86e50d7a0c541a0922b0cea2c1c36e81212355058e2dd85ad00661ba420440338a4a4132003c0070066187c0b48f23208e3fac24c86e5022207cc111811d1df60d2442b886110e6058c41c42238dc216f430f8f2304d216b411181710d7a1b947b28e4b063a3f1426e84af073e19c20f9d2db1df63dfa0b4c0331e46187c0b4810d1b9505a68238feb0a5a126202bc8fb237a336a019c0570dca001c86486e10b6e16f42d68f6516fe3c8c34986bd0c3e0c3c1e886a50d3e237c81d83bd02d21b3c18a833d03e6087c0e8858f02f2048432e8b0705163bec15c87471e8200cc0468be3099606fc314890305d22bf486b876a8997232c47d85a919b614444444121a0760e7c09084af23390ef637085ad249a001c2de86e506923c8c5bf92db0442177c553883f0a290c3e00386e10b6e16f42d686e50d7a05a433a924d0d9e3b6481d8315067a087c0e78ad7095e3f8a0b4c6e5000e1b842de85ad16fe0d2479192db0442177c0b484bd154e14520b4c0570a5a165a02bc05707a2209c29280070dc216dc35e869f20762dfc03786e5219216b47b28f230d3e1a9489a810d0c3e055c96d891f15664a9c6b591970aae05a40b2859b077a132c19989591d1e2b3418781471b610ef6314830f077a051c6da8da308b6))))) (q (q (q (ReplayFast.packedGroup 6 0x18da10bc2f70061070e1dc88008263006c43740c3905e212c44182d1116d02362ea88d88037187c00d80c3026220ac0b0808c8263030c2db86e10036030c2478491026221d430f85390a76123c76884910c9a2a2c2ac86f5086a2cec5c5413180020e042df85af0c9a04b68498564824f0acc1a34123839a0a7a061c01b0c3e030c0918f2307e1030e06185970036187c0bd8f2321ca4932061c01b0c3e030c0918f2301860fc2091cfeb208e127a061c5970d921aec00d861f01863b643e381d302f63c8c37086e513920f1c2248a79081a1362061c48f0b2e1b2c364801b0c3e030c26c867d02f63c8c7b286e5127a272476883110aae3eec1c440c38b2e1b2478b801b0922123c54586bb1fba05ec3728f7f0a2e00fa03ec07d081502362c687a11dae127a03ec3dd23a101ce60781271a0204b4629405b8282302200dc01b0b6e1b840bd401b82b6187c091801b07a245ac01585931eca0fc2027c34f06961c6a026c6e502f501264ba8ba68037048c34f807d00360124414807109b2137c007804f009a1b2c2e4805b0a2205ea02dc44907a211fc2b083a916fe05ea024c01b00fa136449e817a807f070c06189130262280200dc1230d3e12441e8803f0a660124091861f07a200fc2c7869f092201f426b847108e600c400d8fa70d76132c27a92510cbe40e419e815d00be1a5c04080a4807f01f4091869f00e6074401f847100b601c481b812107721a5c2af8f170689016e091869f007e1444239847103a2009c03e80490922006c35d86cb0996418c16984f524a2197c19e82830d2e3a942b4840100b6087c03d81e101b20a5c31484c8807f048c03e869f00e6023410b803f0f69085e0208070807f00fc10b86da811b048c03e869f0092135c03883f7009e103420486e10d9620c2039c08d086e1b6a02dc0d307b6108c206861b1e66445a024c1230d3e1a941e8807d0c3e16142bd85eb0a9211c4239851107620124248803111ba016c03880728a93048c2c2869f09220f442a487b50a6701c402085328a93048c34f849107a2237429984d78a9e270c3148a5482d3044c0b4407388e2124400d86bb099613d426b912f06790126248803108e214cc052801b0d76135c03980488a6701c40238a5c80e320a481d811b02320c6433e404988e21244169925109ae1ebc03880490c3a1c5a288c5330dc9048e09182930f422d6c46b851110d1048e0ad85770a9220a40918ed90b2d15de46b857702620a4a2bbc90b149d15a6238847306fe135a148c291080d01f603e815b1056187c2c191b5156a235c28d88688a9f270c31489288a93235c4bd812b0525150614282d88a671af428bc10305a7417416980dc82b30ed40ac451597ca301a06dc0db0ad1070e08881c289db0a0432544e9859e199225bc4cf0e59128e27c893888df142428b441b89f61cda1f1c0bb15cd02a607480a886071a9418143d38a7615021d8c3dd24350b563068f248517122c84141c5838a20da11ac3e30f4908661af919282b302440ac415f8a9213a45f0812f1805049e098813517d904861dc811c80fb0484276807d0d4a048453841238d46124492582cb24a1048603e86a300aa49342d981210cfa469414d807e824301f479680550d4a048412c90fb05aa049a090c07d0946057c03e924d0b6616b40908aad0851048692685b30b5a015435d86a30d4a108c214847308de048c3f1407d8242128c27681210946086435e8b7f00fa196c32c8aa9086a27ac55f407d824201f410cc121094620c2090c121046a0104145906b205e0864013924d150613b416ad06b04324934414804115de40fc3e18e3120290a2e4148f2d242e0a2c34f8a70846b048412c8e770a2a0b544f588d1096e40ac11a812b026a2ff216ac5151cee048412c84910d7619d402a924d1db2160c87d85ad04320ec437087b508e2132c82e84f520d241ec16a90a701b20a5c264841b07a51456796859685172aa490b8dc8824304842768121089249342d984b2849f1c044ab41218b2e04842c1824f07622ab41454123a0760ee4091424f824249342d686e10b06093a090d217024113d67e9925082433cb420385b11552123c56c867f068e197409082b289db24ec41844d78922135a06cc0d9019a0d444bc44c98992366226bd25108e24a5a265c6bb09224944238869489933e5c6a3415f8d4a2ad453882911e5a057a25bcb7f1061128e02a84378d76022220ec26d10e10a2e24088e3156a15ac145889b10f6229c22281b485172344288823482bf0a2c21a815e88371d4c25f88d487ef46ac850844b08fd0fd619d833c87e31b5443443b1a2b24932127c3b1049d0ef6069855910350ee63608fac876328241d8889309ca221a1d8c4e309da2292187c87510c613b443442e9902e21a214ad1db1af612da149cdb912ce3842148c583079a2b8c71f428b88b61c72136c6f110e9093e71f809510c108d66da86291c19025604a8e0d17a20fcc6fe4223940e245c49c8886842f40ac5bd90fb218a0f6c19d42058a7a14ec2df85b724ad07ce87d8f992189025604a8bc907e22f2a04ac3f507ee37da049c1f3012a024c6d841f39a9a025c6b041d990060dba0e0c875035b219c27a886483170294582417f855a0814158417d863a0daa0bdc87502e31bd4434416b830a062a06fc00d02d6393a06bcc01045a) (q (ReplayFast.packedGroup 6 0x122c5b8471d8b6a1f2a38dc60d22b218da15ec6370c72182491942bb85820af415d8ccc8e2f158c95e41658456059218dc6c1063511fe2df847e880f3744475874283e7101c8d781f316051c4632784788e1f328470984591bfd02de05b841308323112386c4190dff104c611422f8af61bfa0b2c22f1829037e0b280de8dd305843744435886a284a382c3c1090d1ba60f285f1126e29942e446dd9bc611946754085814202142014615804e1852064c1050191147628f820d2205119e379892c88730f6475984a50f76147483a43b5876a10e2109c60d07b61aec844816104263b4a230c46108ce33a236dc11121d9011630690c5161e011235cc49322d11a664d886f713651a5e2f2840a8d2b01bc2974685a44e0cf203fc67500fd19fe29a87768ce34454069466d8cf219b21baca310a5d03e61ba80f88cdb085c35546658202417a325c6eb1365177e7b385de8c831ae413a8673203918ce5678a288c4f2b3c4e646218dd6280a30ec99d0c331bac4cc4617959e28622fecddd1bb6118c67245dfa25212ea2eec3990b51175642689d8854b19bc15245a98d1a41143d48e708b4b3ee406882d48b37136492741838b02147c0c186ae8403183c10045999022203c51987e68aef19bc011407f80fe2b522b4c67720ed159e0f592408acb26fc91689bc8abf1b04531454f8672401a2a6c3390acd06f607881bc8a6737142998cee8a93005487f4533857e3622118c22f046235fa291c5b30b7618c2290c64f0d51145e8538ec688ff1afc2d985bb07be46ca092c47f024a3562289c4911a0e05246514435886a265c21689888a2300041c086988a1f15cc4e38e1913ad060e0e78182893f127c287445588aa139409d8bee893f148424f450f8a42359c2878d5c8a1b07440b5450981b21392278c1672545115609f84e4885310a422a915a88531834214915b0afa271223fc12508fd139661c8d31027233ba12bc25705b1135e2be92bc899724dc10d8fbd0bce45542a68e7f02ca46543ed428385060b6214bc6ab0ca20b6a099c6d5052d04a60998129252104ce698813317fd049609289a7196e04dc65544c98d42197a24fc51d0a1a3582248c13d02863302092c129024a33ba22bd189056111561e580d2846f08dc645845508ae321a247c0c3119111fe686813b199111ce419835d06ae215201dc84511860cbc42d4039807600e43ef44378cf241c2046c5dd0119109e33a8fd287ef1ae434243f18dea24aa1e3c86905f30f1c6b2421785f2085a1dfc33310e50cc642b881f066221ca0dec1bd077d078e0f18016878f1424289851b1acd048e30681231da501168628065008a10a21c5c9d712a20b8c495431780be01c214fc609025a49ca11fc5b70b5e08fc31842978b4a275a0d1cd0123d63502096c3d10c7101c62f2829680ab068c038805500e2068c096815b02c216dc2df86590cb614e42d7853f0c9a1244247801b09a60a1c31886a523d2098414f82b3067a1c4425d429fa06a2a6c3b94287800214e4098c9c707062622096c1a300e201540d1848f00e243742db85bf0b5e193424884d9026204b414f41a3850e068c247807109220cac86e85b70a7216bc18b86310ad627044dc8acf13050a1e247849103460f1c14380710e0a0e2c95943c789be01c40d1848f21ba124418bc5bf0b5e193409692b2850f136c038848f21ba00042db85390dc221d437789cb07062a644c64261951618da0ddcb810a462bfa0d1c01b137a01c42db86e1200621d2091c23b084d01c60d1849102461b0409882610cea0cdc2f180711e7619f47a5828705120c5c354862d1d561722038c1230262098492784d9034619d42f18339066e1b040dd92490f860ee40388ea122ca452c204862d14f106ee09182610cea068c7ee8491091e2a2c0dd803e84c304c409181a30922123c13084490f32070a130c8a309b6048c09881a30922123c7ee81c30cf22a2c0dd807283870d3c1a341bb8d82124423884f48247070c0d18491091e04c41a781a302620f1c92787c90922123c33a8a8b0bc61aec04482610cfa048c19e855f09960a6c13f836b1db218b43e281ba84c3068c09883c7249e1f2433a811d067a132c248848f151615940dd826106d9097e12f8f00878f123c24881a302620e2e1a1834f84c63be20d1c1a303873b1409841a390d2068c1a786750cfa11240e18131069e178c76380d90262068c1a788750bc619d41e38f170656218c42b8861071620ca1e3c6bf0c1a38a48a58070869f0d3c434438b885a0f54278806d1f1e1e4c3c686410e190d3e43a86ef10e50d2e2d985bb0c6d068e09888750346493c26c88671da611141a585e31492493c25e89bb13260a7c343860f05320d74479434b9da6218c9008709033e0d741a58832834721d40d1929d135d068e098834f10ea0cac1c584e50902068c1e383dd0c1a3b4c4c68dcf2206272a1e3c4e50c0648043dd87090f2220540cf8fa106ba255447e8d090c1e01a45bc920d13190d3e43a813106560d3c2f183c7135e29244b789bb0bfa1df21e3c867026221d41a7924f078e13647698862878f4804384819f069603621a7c34f135e0cac1c5c1a313810d3e94e832b078e0f7476981a3069e0e2c4c643dd8346266a1e3d2010e12067c377834f86aa25da1a5c60f053d0b4e2c08cc2853f178c31b4297881a) (ReplayFast.packedGroup 6 0x13cc252401d8a021a42002c66f0499000600080ea80070fcc04891071e3210fa000c01f005e00040018161003a39f2001c01f000216dc370800301da001200fc001003d00be00080030b6e1b8437c401f8b6e16bc31b85b70dc20016001813280030014000801f0b6e000c96186e10b6e16bc318800310ea144414380218de221c200fc0050b6e16bc31b80030a7614e42c586b10a220a1a002c0010b6e1b842d7864d000a1b3c00f8003258618c4093401f8372001600085b70dc2000c32c865b0b5e193400290250f2647f431b84a309aa0afa002c0030b6e196c2d780051592084496184d50c621ddc1a340058b6e16bc31b80030a7614e42c586b110dd0006002816109aa14bc0008dcb003b000c016823f0b19000600180010b6e14e42d7853b0c6e162c3588130800b196429d853d0a5e007400280ff003e008454e81990ab205da010c0c101fe16fc2e0905b00a1007e00f8005003a14442978001070216fc32c85af0a7614fc29e84dd0976481c54e819900a6156484183a9251200bc7d2803a803f14bc00280ff003a007c6e580f2803f0074288852f0b7e196426e84bb240e0082002c52f000a45e400e86590a2216fc00f4005803a144429785070b7e196426e84bb240e008402980050a2216dc3708875000600041c0833116a22d3c9358b531572263442680ef08c61bac38240538cb629ac4f980a31cba0ac2010c65b06860d0401080a3254a397415940218b8216bc3c680c4803b007405f852e803b0084297809f0b6e1b8443a801d2166000c32d8e5d056203147218052803b14bc21e801c804314bc04f80ab14da008205fc0ff1c9902ae04f8105259e02ac10880c48043027c00e92491cba031200ec65908f216dc37088750b7e196c29d853d097602fc00e8559075e07ec01080030c42281201dc65b056a000c2db85af0c621ea43cd803b1082403c37b8848824f000c15f41098dd621c2079c0c505460552062c0030b6e14e42d7853b0c6e162c358830c800703ac06292a10005031670b864d0d561d6c001c1bd0c9a062c35487af07a246fc00185af0d9e05640e88af501e6049c08489490189049e0008381153228d409381bb0a36116c54a41d18cb60ac41578109256103ce0de818b237e000c2d78001070216fc57a80f321264b9c2d040f381e605660de864d03161aa43d783d1237e000c2d786cf0b6e196c29d853d0a0e122c24a925504c24ac41a78949055e0efc0ac418b8f5e1a942db85af0c62000c32686cf031506f600181b98b6e16bc32686cf0c6e16dc0c5c6e10f49049e000853907fa24d2079c5af000619348a64003800603ae000838115321ed2001c7af00aa000c08480c7001603ac73c8001070216fc2d7818a80ab122c02a40eb80061ebc80482ab259e06e40848a9b01d60014812864d01e62b7c24c40f38a7614f492a85b70b7e196428386e1040a12ec1d982231601000e001864d0d521ebc00181d1024e03cc00083810b7e16bc924818b88121ed2079c5b70b5e18dc0de87af000616dc2d78637255242bc10a81d10372049c1e8853b0a7a141c24586e124aa08140798223099e1344903902f031507462db85390b5e14ec72181d10c6e1d42093c7af0c4601542a181d50006196c15983d10b82049c0b0833d0652402c3b986530932040c529477382c207542e0865b0652402c1e892c502061dca093c001070216fc2d781270422102426f46238a8607543d783d100020e0424a92e50f69150e00185b70b5e18dc0dc82150a8606f63d781bd10dd150e00187af0b6e16fc32c853b0a7a141c24586e124aa12ec102822301e72c045a28aab01e60eca28cc17b10dd000e3d786a50f7a16dc29c85af0c62000c3118519037a22c228cc0010702146486f854321c1000e3d786a50b6e16bc31887bd0d26122c370820510ea000c11184d10f2d188e45581bd803605ea001c00116022e1c5ca8aab163a000c31181bc8f7b00041c086590ca614e432681cf0542262a3dac0010a721fba0aac5c10b5e2e340aa47afa1b61eb62978868842b000c57c809715d10566000838124d62d3c52c8a7d02b22d32062c2150b82196c06287ad064e0cc23d6c21500020e042df85af081214e49358b0d10fa20ec0b988208f532d443de8a9e868b219c43688650f5a218a0dcc345256a06e458547a590ea1e5e43786ed10e51e4e08480a1042202aa3c8c315036d0d1695a8b30831714942db85c10cb614e42d7853b0c6e4aa42c78f2b0db2062c1a2475b821616dc2d7875b1cb91e36150821e894727c40b084dc804300842518a8e824f196c29c853f23d2049a3bed02523861aaa3adcdcb0c6e4aa2107c20f0eb50216050808519191dde467923a81db16dc2d786312586436c43440eb81d62bac0768ab081d703ac07b8ab6876b105c1da47598c1a04ca317c62d0c5d086e49b821b14ca1d640c3476b8d963ada2d3c00d0016079c2d3442b8c7210ac31b47558d3603ec2d147538a761afc1f28ff88037006c00341239f720f6c06881228e231c4423c89610e291d3e31c82be8e0b0f0477e870481bf037c0d347438bc6488c36785250e211cde307825f0c6d175618a833c8acb122c7e1439b8cea0e6c02a86aa890f07ac778413382661592171c69b090d0b064ee892f05c6255215fc9df205a175215dc2bb0582338c15f8d828e5b))) (q (q (ReplayFast.packedGroup 6 0x3ac0b084111ece0e7a0b0c3c9069e00f415386c3097a38fc0928347237238e42fe8fdb095e0ecc1bf86a301861502092c2810cf20bc4389859f05b5030e1a4834f04be00f41538ec50d8610940928f3103fa030a092c34f03862a4c33c859f007d038e24a8493069e097c762848b0c4e49541e286c306620d0c1b680d9017e374a006c03d054e3b1431c834b0b121a7c3528fdf0b3e020c46f812505ba0db4071828105b60dec26b9281001a020401f41258c721a9415c8ec50d260494094c35f1fdd049691382270696187c361862706860cc492a9281154a02fc2d18dbe809f0494094816c808b14bc24a849309161b0c022825f069e013c4b1926701d70f1493e83ab22a20862027c52f092a124c022834f009e03ac0b086c309ba17942458ec509263e1c11191a302ee3b240e88fe51d46454c206838d0a3e11b48b24177807a18b434f81250932116c08d416181d614bc2458495092601141a7825f009e46647c38425095e1b0c236834706661452075c52f092a124c022825f1d8a0dba070c399003d0116027852f1d8a1254249848b007a1b0c31c871d0696496c34f86a51fbe0a9c07080eb0c1a259402292811da64494933832510a20dec0b0827b03120ccc239840681d718e4245869f0ad6496c1a583c901d60d120b5c44311b504867f2812081d7133c8cc9079095e045c0b0837f21324512070c52f092a18e47ef8ec501c22594022885106dd038636180e109ba230490640e18a5e00f431c848b24b6013c76284cf01c646e431c856b097a0382071c31d095e0eea070c3490656188c2e440bf82ee1702027c52f092a124c24586c3009e258c4b29267078a189c1d5404f8a5e3b1424a849309161b0c05f84cf0bca1cdc0278ec506d20474212805a809f179401e86390e3a496c15e85890d3e1a947ef859d054e013c02f80c50442087c3a682c50681013e1b48343066205ac0c282bb009e23ac48e40bf8a5e122c24a8493007a02fc12f834f01c6148c36184dd01c21a8c2db8a8b0375038636185210976038421281ba81c71b0c34f88470b3a06ea05fc52f092a3b141b5848b007a18e434f859d054e496c31c90790d4a162438e86c309ba3b1401e850d223602fc1a0914f243240e407183ba817f137431386a51d8a02fc90c84570082133205fc4dd0c4e1a942b580bf077606dc25780eb0b9102fe32e918904fe452402080be8a1b41e42b586c306860cc428681850b4e1c0420343a19d6a0e8400b465b8d0e1c6232ccdef1bce116464a46559c6211b2329c8750aab008443741a990ae044c43a84fd06aa11147da87bf1dc21edc19590891c9220e40d482751d361a0c43841839d461f0c2aa4175905e212c45281110f8632040c187bb116e0cfc0ba464d903e0cac55e46478672191a31ac33722fa18d2323d17d0be2079480287cf106a009c0e692768c6b39243c28ff08c5f077c3fd864513ed17f62588ea3115911862fe84610db9189e7dd821883fb218c0fe88608c47189c31188648c4f21dc567888a8c4742dc409880f1dbe1c1c4068621915222ba2e4c89910aa224c00e88be853719e4355829b09e517064d685011339169e313898e800300042d34085800202122dfc0010c5d048e00081228637000418d45b98002206a064c001019116de00086648abf00042af44c9800213222d7c0011285081e0008206886f000421b44278002109a2d0c0010f8904860008120877300041dc44f5800213d22cfc00122011676000905e8b3300048e4458d800224fa173c00105cd0b1600082c48877000421d44e9800213a22b7c00114a1156600087e88a8700042b7453f800218d229ec0010f6514ee00092628a730004819451b80021d1a289c0010ca9065e000819681130004044451180023eca11dc001047513ce000867c89e3000492844a5800244fa251c00123a51266000914a892300048a3446d80021e62021c0010085116e000903a81630004058429d80020a72163c001058d0a9e00082a688ab000482e443d8002412a204c00120c1100e000906887fb000420143bb800240521d9c0011fa5012e000804a8737000473943598002172218bc0010cbd0c3650a8a1a85570e6443642a9a44e207a147c9ff109d007600e8e9110190a1e1ae88fc84c31664723424d930a21ba11fcfe9106508f6478835912950866007801507d2207210ac3e52395014e3238052840b231c4d541fd90ca1ad43448443216e204c408880f067e1c1c43588391f923e7c14781fc8407222c41e82d1104507ee4398109821221d20eac725142a22320e8c5bd11820c920decebd1065038e22484af01c506ee1a183310a2904de1f291ec81d7049428980eb0a06141409b8a4313c505b609280eb0a26269c655413580020aa2095c1cb02d904a609b851280b7016c0948143026e052c5f9412980b604a4686813f1821016e0dd812b00b6341a095c12b026a2fda0ddc1291ab1038e87d80e3007d06e61aa885681cb4564072418b86b6213a0bbc5050a0622120b0c001095e0ee20acc6510d5505561b7870282630d4c42b412787060062072c7530ce1038e07191dd01c9000e1dd800281e7044422a40ed8aca0e6a075c12b0921031613283168183080c27840bf8b722312055c23d144d02462cf859c80a71a34236405187961d2a01dc64f0e2900be2288218803f) (ReplayFast.packedGroup 6 0x443490a811902a603fc7be846d0766372c14086610d42342495e82d725b6086c03e8333011a1b1c4038edf130e1fcc4c7407d93f627d44f389070d0e1ce2021c05f001a260402f800d13da161c1c8857d091600f403e80af0cea159429781350fe239742a2809b00862d8423a897d09f2006203ec00d1d8a263c02fc00d13da161c1c885890afa3b14245803d00fa032433a85e30aca14bc08587f121861c742a28637018a010c5b0860f1f7e1974226912700be037408e80d90212290a06ec64702ea0ca202fc03d0b12161c0648675249e1594762848b0a5e010c226857d0fe215145b09127019e197422080c51f7e178c31b860f0e3a054c25e807d00be27b406e84fd06ba0b8447a40dd87ae06a4194811109521efc39d84fd029d032603e80af801a137442140858cd61b1a03ec00d13da161c1c8857d1d8a122c01e828b23ea112471180b500e20ea40078015230a0464268852f1536195407f9135245e3df427a8dcb1a120a04350871d09ae0b5c96d921900fa123c2828203112101f61df89ce80e347d41d1927d01fe026c7ef405f8916003402f86751ff5017e00689ed0b0e0e442c4857d1d8a122c01e86ab0a4e010c226844b07461cac82b803b09ba026c2f185450c6e2d841d480c50c1e0b3c02f8a17146e049c507405f80be0064507405f803219641ae89088087122c18b847902020b2c2784035a44e20ca009c5e507b618347698043040e426a006c0130a5e00340098071006a161c2c48649007a1c8c062400d80263b140068071006a161c2c485810c921794550803d0192133c1ff8401087a460c29783ad044602143e180af023a44cc7f284a308da017c1b7818723020cac03e8658810b01c400980c9099e3b1401e852f1ffe003404f843d07fe460c11180350b0e2a84726810b0cda0564042839b1eda05541b789ef0a11021601e843d244e0dbc04285088193004c293405f8c5a081a009c00d00e200d42c385890b0219242f28aa1007a125434f86a5035e237406483df250e133c88b874d1fbe424425c800f002600541dd805f014240941f1811925ae47a41008185063a0efc15d815f123a239c0b288ea8193003401a85890b0e125434f848b1d8a15ac3248aa1223a2524769852d01c60812006c071006a161c2c485810ad6192401e876f099e00342978723068a03165b0853f01fe03747a88a24810b1fac0ac810b216901f603e808507ba08f2042c91106ae257203ec2230031003601a85810ede161c32485e5091612542928ec50b4a1cdc55080710c9220cc00688531192225c448889d117901c67628085006a16042b586490bca2a8401e80710a5e120424581230ede022c4648897112205ac45e4071806a161c2c4856b0c9200f403e84cf0a4a1c8c0388031007603fc23c834480e300f403e85251f7e1c8c2678ec5010a00d42c0856b0c92179455080a30e3a01c4740874d20ca11dc10f8223068e0724412407d810a00d42c385810bca01f2042c0850a5a00d455080850b120dd4297848b004a0284906860b0c1e192426780c4810b00d42c385890ad61924550803d013e06dc0428ed3069628c401d803105ea19b406480ff02b20b6414b92bd01be4a643c8847b09760d1200cc01915a2116470241b7813e00f493c839a810b00d42c385890e5600d4316803d0d3e021429340358a4606dc34b8aa10c7206ec0f187c1006a02842f286310c1e16f43ba81d10ca20734133913324120bcc193836c839b18e429181b70d2e028413181cc83cf071c43941e3837618e429181b70d2e02842f284050c62183c0f3915f03c607f41318a310d5e042c7a541fda2c20e34007910a83cf028410741e38c72148c0db8697014219e40e8c6a70d721aa20e6ca310a4d06ee31c81b70a621254249834f0a461a5c2f28405014228c40e6915f071a003c84d41b78c7206ec0db82650d5e397429741c7865e20e20e1c525011506ee292808b154221ca0dbc6390bca18c4307852f197e3c9a0d8c35b069a25e20d7c4550ed9069e2458006834b2d242cf419b867238cc32341898cba194435e86e10dca410c2d682c701d90246048826082ef10441cf8c0b06ee35aa030cf5b09aa483433d876f235e18e43049117079e003c2c8802700c105b62f186bb1eb638cc26a920d0cf614443b7416183ce078a092c04f1eb2016a061c0e301163b140614109a3ee217a078c71d049103ae84f80d30c264952071c08b0211030e361824c81170034297848b0186001c04540c3801a21ba045c6c30f4900362978495001a15f407187c1091629dc31c819b09263c4c8ac86091d92179c04585b51e0a1b0c25e8347018641f2071c00d15220dc42be852f0916124c24a8a770c72179c0e3825f250a06948ac85488117003454886090afa3b241b886c30a5e13742458a770c72179c942927d0c4e43fa022c60d13a10036022852f1d8a1254249848b007a1b0c153800d09ba0fbc2f287230e6e0f2411180c5084a038c140808b0b023c141cf87c10b7a3f940e1832681171b0c762834f01c6187c09281c31dce0ccc8be8d751866377c6478d531bba022c07883b5035e06c40d38d8481c70db408e805a818b00f415386390e3a496c2c4869f0d4a3f7c2cf82dd06da0a0409283b31fca1d3419380c5068d00362978495007a0114249848b099e003412f80e30502)) (q (ReplayFast.packedGroup 6 0x124c24a800d002a3b140ae85e309a20f9c39b805b0446099401f897f134a267c32d88ee80b705741438544807f1254249815d0bc61cdc1f384d1211219d47628525097a00f40068015007e151431c86371fbe17d4090849500b602640678fc500ca003c00584530776109c1888124819f19d41b681a50a11016e052806910ce218c11d8420807f09940ae84950926178c39b84d1211219d4292800d002a0a1c14c86310bea00fc33a8120807f1a2433a84810886016c1a486df10221e9c23580cf158e00fa02dca8b00b50a66762803d0c5a211c14c805b06da0c4418983bb1c3a16fa14cc4990b320c6c1dc837d07d90a1e0ae83e70bc6124c24a8015053109960ae84d11d8a12040068265050d0a6602288470dcd0a1e4e689b71b9e263a132c49302ba422433a803d001a104428f925b1ece09920aec525011621ca00fc9e1135626d44cd8689088e007c57082990726057414342c586da0dac30d91cf05b608d44e842bd818614b211ac2451f25004e01e801284271bec4374075874a01d4069847d041614ba0b0d08900aa302c92786750bc61aec0b082132321058630684d924220f94714823506b20c6c22d816106790aee377886882db220400d88c2814305b4773916101410a960ab810d0a4d022633c86cd0bc621bc33c86cd0bc6172c912832b066e239482085830d760aec430881f10d6215c04a81dd16fe21d42fb82a5109e022415342a58a6a3a343bc89f710ce38ac22082a4857719e436685e30aaa239433c886110ea2dfc04a40898d760dac1b6827905e21f047df80891eaa100c36c91cf0b1d0aae83c8638854f3efc04488e0853736246cc822d18710a2e227837e8473042c11c41e3802a078a093c6bf024d09fe15c838a84e7192c4da426f81f60b8a136c8290b4109961628a3e84c71b0437442618a26157a12dc4e30871095612d907884a711b42c642499052146a11cc10d24bd08be0ac86510eba1aa2114c75d0a4d04ee327865d1e920c8c2578fe4821304246758d2b0276374a084c1091a4e052465440b1820a19e4058421180aa1aaa105c09b14d907fe0ff84da841313a40138e5c83fb059c10491e883ef233c13740e981d20edc96941f589ca014e0298141027a2f9a029cbf7028e32aa011ca8d10dd006e00d80230c3e1e9201cc23901aa14041cc80528047006c4c2801b10e60fbc00d802309be081c79184dd0dca3ff441981a7085e218c25e8f650d7a0f54335886d03fa21ac33b86a70d5616142a1901f029e219403683991885008e00d861f049a006c2cb81a70a4d006e431842f0036082c0fb85531c9221ac77d83d50cc6084200dc03903ea1b2401188690daa21a400d815b05f1008e0fa867b0cc200e443183d5085e082c77d82291166228426180231eca15ca114c20b1df607d433d866110c60f54217886b042315d443384c30045082e13681f683eb07d40fbc03910e107d62a9809509a2218c13688671e461d9c41941db83b606f204ac039082a107201cc675012a1b340fb8869041607dc43484d110ce1adc04a8445097a218c2fc842f0ba221d471d84f9170a1eec38483fb0f123b7c3ec89f7102a00e43f083f910d60e04797822f0ad621b4315855d142a07d4114825283ef141c04a867503ee01bc367801b093d07de283817a812b38840bd8e2110ea1ad42f4886b0be2207c43185f9085e174404a84bd0d96134443384f924b219fc0fb8dde812b388443a85e90be219d443183ef0da2149c29680551c7e400443284ff0129028656485ef1cf20f8400780a104223db42df84051d320e3211ec35107b213ec08984ab0c8618f431f864524e908ee1558862830f45f40c3421b80ea4202107c06d1851082e0378207834e14ba048c4fd0121081680489230a5d080e2ed87d28403082c3af402182f621d4550802083fb15b401141f389161a520f1c5e32112015414d921283b311241a584ba83a3189c1d44075874a01d20e6c451204d072e0f2833903b2153a0e4d1f31e6106ee50881f2836f34ec3148d1a8353051465b418981120ac20c2c60b06b1035e06b8d1c82ef33fc09c8c5081e3183c078417588ca314208ccc1d082e3632076c16b1b51036e34782548177112435f839e816f02ec5768118813b02dc70340878a0a13ec51d40758c263ac47e681cb07a2021c246807500622a24211809d0695021e06d916f02063f348b58613010e3f3206dcfcd0c26036c8b580878afa1a94370808681b711c432786130fea2bec2118fa70b661b8478d86f8810f108c2d980ed010d01d60d08fcd07a23ac40e5861309163c942468fcb0062108c06991250b6601d406d906d0c9e155a0b5cc29082e36c20b2c4450c81057e302928c82ab103c0408768829f0f2482786a6824f0f9493e860d04762982084c143027a338a080c90112a61d12071c87501bb1bcc43840918ce6111434582730121032633a86e50ab224f418e8188818b0c6c2d0402f805e109a05ac0b51ef902be51088a509f6224a046c7a100aa390203ec3cb0e2e158c72f40018bce0002038c74117dd017e2f0851f0b0219dc006803d18160b4c0bb8add1462276c7af40158916005435783a30216372c31c404386de2304124401593da3b14245800d0ad615f42c4858700be010c14591f5089201c41c98e230752210c08880b5001e005425e84d10a5e) (ReplayFast.packedGroup 6 0xd8c2368f4105fa09fc5f1404383e20874013cec506de14bc244848d04be0dac94588c120ce14b491386370c720764268906b0bc202ac0be81170d02010c03d8fed004e10aa10ec1f11d8a0dac10e81fa842f085c73b421d8e860c5452541ff813644d43c141f183e207fc10bc525203d07fe0f881a90892394488f847909123c2c0fac34b10dd07c629686e503a713440fd41a98352407c0e98525127606a48fa841c83a714b426881a923ea26120d4d067089206a42688189204e24f430f801b02da1bb444141a99cee02d481b8528831302d481b852e82bb056c24f407f811201fa0a0c22b053503ce07981f503522ffa09ec26900460f0c43f410f827a05045f640cf985e04e467040c184d2008c02b40a58b7a16b43c6822080ef11c421b40738f42085a018c5af00ee2072014c8790036227a00fc22d003e04b4014827b0e3a0c9c31c834b0cf21b0481282b1221e16e494086d904f619e43609119062e44dc0cb8031089a3d047fb80a48053007c13d86390d8200a400f80731f3a14bc31b85e5019d01ce00f871d1cea01cc7df88c080e709ec31c86c100531a940c4401f803e00a413d86c100e60c9c2de8f05018204d41574073803e00a433c877c8053007c13d81d30cf200a481283270ace3ea454040299d8a14bc0f8401f9d8a09ec15a8f9d003e0c9c2de80c11e0a07ea00fc27b056a0ac40e98f9d0cf2007c7b78e75231e371c13385bd018200a478289fd060215fc32b91a10a5e1be200fc22d003e09ec15880ad03a63e7433c86c1062e16e41de844900e644641d188a303fe027604e886280e709ec15882f10439007e13d82b1015a074c7ce86790d8208b4240810f00e60c5c29684bd02ba12bc18090a301a60af400f4073845a09ec1588cc7015a21a4039826b04f60ac47ce8f310d4a0dbc291853b09bd08b624f87ac845708c460e822b185107c67ce86f8802f07c400b422380620b6a0e9c1d30585085e81282b1056a073c10b911880630bb4177803083ef447c7c141b390ea06e40d983491ede1314111918f066e0a8c11680a3119e07dc0fd8a31001108b60858349044607ac82d8ef103660d24111918f066e1e92111c1b310ea0a3c1788653043b3e740fd41b3835606cc0f583490216372c72e8b410136037c437824b0c36006c4308aa10f4906ce419835d10e906ae0dc88748323178c34286ce831f1c0443a4187869e446a0c2c3490dc901068338040817b110c3fc839909061e3a020c3e50d7e133c2f5908d1e063b2c394840b230a010405e838708120e141bc81e916f505e600486ae82eb0f04137416b8cf21ab20a5c72120161e7c12085e7094905264ce86191335050e13989b680a7014c0a4814b02862f720a3cbfd028e32d208dc4651321046635586af0cee04267628f65254d037e00483030c7101760f280df064e0a24140865d0ca246e48e0905902ea042404f8e5d223e055c6cb810d02361aac0b585f300ba0b9c200821d002e230485281190762158442c416b81be046c80291b909b9046e084809f02ae0434293815a81bf04240ba8d9701be027c36081e5245e056c0ab810d030e18442f985bb010645c412e857122f21e7488f831d21ee046c78184cf02d600ec22781790b260e34437857318f608dc38786c50581046e8bc879d0d82010408d8119017a0e7c12640df83ca0424917817502b6027c0ab810d04ba15c48bc911f14da0c740c282db226e1b040c3879d21ee39fc06f85690c120afa0c2c6c103ca0424917815b013e055c086818721ee3a1c0c2418787fa149a0c2c109245e05d40ad825d06de49e404f8157021a365c18e86c1087a396c15f803b073e08e20bac109200e3dcc020922f0cba0a2408d8f0302b505ae23f80e91e0505166e6829313ad046688f8186821303140f2921904c61e92078c6ed126103be447899b0dda2672074ce39228a12bc8c240cf89be0f1a062c9370dc1026615682b504f24462039c46f00e5020e35e818480d7126447480c4803b062c43a40098a5e00540048e5d0146026c21440098a5e042c0ab80990a5e028c04d801d01e218e43508015007a0694349857d209e020c76280cf001202fc2b585071c0a01c456880ef00d604240a2816b01d206cc08c41459b52380c6c581b302430f043d841098bfe0e644068c470fa20514408928c80d726b439e88fe80133b144ce8ec5002a02fc04c852f0146026c00e80f10c721a8400a803d034a15ac041899111da1a1c1ae815f10263b7c2ae855b031e06441ca8397021208b4035800919b504260ba8bee813314bc051809b003a03c431c86a1002a00f40d2857d209e496c76280cf001a265404c8919227228b204cc50501320dbc16390bd003102663b488f6803b14bc29380a30c721a8400a803d0afa413c2b5925b0136027c01380291d8a042c0678065001a0634164843b021242d40d587650a2e1cdc19583490d9602640908a45145e287c00e89688243048411185010031088e30b89e8824318cc4bf4099813204842ae87d1102202fc50a41218c421ffc40580bf0e4a265204ccc990242204c50a80991455048619f8edf0aba28f470a89f4821300f431c857d0592132435081a524b61c7417882cd1cfe145c90e8109095e288a084c329067a181c08440cf807a04d204cd0b70619019600684bd249e20fa02dc52d007f)))) (q (q (q (ReplayFast.packedGroup 6 0x1be0148ec501290186762886f004221a402488670862103c014887100363cb40de84bd1f163c3c8f2404996fe218a014c02110d21a4c055886f1d8a1a4c0714021804200a426a8ec516fe024a014c52700523d6c010852d00de160c08682910dc2027c8d78a6d21420f34938849c80530084762802116fe160c010852d00de149c7b2850f0b1602e471f810d1df600a412c8dcb02ae026c79186e50dc220cc7bf85ad0b7a01240cd821f10ae071408980d6809302ac09e40358dce494c544402181421354719887500f601d401a8049088a03dc341886b00420ce40308554804320e435d833d10ae008410083f710de1244408922710c620cc1a9869c81ef01ec43840a180f621c4430803510ea012443584fd24fd025605589d680f72a84430804910d621d401a867509fa0b8203ac089097a233401a84a1009221d4430886b0cde11141c1807b090206d46e7845d0ad613e40e087a31fc2218c03a833f10e238bc436407b919a2184024886b070621d401a84a10a5e01ec6cb811d060e13f41c88d3480c31aec71984d500c202843b7403590ce00d42f184d11fea0246296834b0452148a01ac87501220124915803509a2022404a886f10c2006c71683e50af214ac7fa85d5219216b407c886b10ca0e0c2818cf31ab604bc6f34091a45613440488095a3b6024e00d886e812300d4024922b09a2365c0448923072246a48008091021a15e482d833d0baa194c08b8675249a429c8ac8833027a02540aa8876812346a432980890cea493456a807f0b5a1754043905b1d2e20cc011835d18e5021e08586aa806b13442f8924d015600d200dc01b10c100d602484d1245617c4366864f1c561b4c19c832b10c2215c0dc886f10d6218c29a85d71f8e077c01a40498b0613542688e49065601248c685e90c76218442b887506aa207c0ee8e1f10cd01262c184d109aa12f433d8e490bd2021c049833d030620e40248fe910ea219c048884e8127392419c88571c92160c19584d1097a20e413a887506aa219c27e81688093187c1348a8d0091021e437808710ea1ad4724832b0b06134433d89fd010620e40c888330262219c04986830cce215c43682750fee14dc3ca40939176217429b868702c9021e43a886f0b0613544308583107213447248339010e135425e867b0bd221c443386830306024438c823f109d021e2c180838b0200fc0bc408183ae446202cc087141a13f450f40498106012402c84d503f50166041805910c6024c08484dd0bc618dc3078833010202bc10740818106042426e88610126178c31b860f00b2218c07b871d069618e487d811b024a020208dc11b015e36c208dc3f31782104c5dc4109810601240e940ed821203b202cc0490126020c02c40118022002c08d40f78092024c041805901ed046e22d881c81ef024c02480f702360dcc041863906961c744318d9d0832308409280810c1e18dc2f181fa824b0f2c0078047074e0ea41e982ff09b9046e431811b1b3a104c6cd411b90c6042431c82ab0a960f3c1c48637001e183c04041098e1a142a07bc093069618e46d182ab06e6152c1e78389250218dc007860f10c6020407640598a8a07ea024c09301060d2c01f852f0012496c00a800d16ce0aac07b84bb245e45e40cc81090236012402c8d9f08c6219202cc0591b5a0fcc5de411b9106140c4bf405980b2116463a405988b22e8462d83f300b104266d98da308b231da07bc639001a15f400a856b09ba15141a240938106024c29281090ca619d4353810901061354329867509a203dc0498525097a046c2b5865310ce21842228f070e4e1c2443588150af621b450a81b30d55046e08484d101ee13f443340f7810621d2049c08310ea14bc2408083097a141c08484d509a2194c1d1811b0ad6443c437886510ce21840e08443036a3c1c6d88d4d0126363c43587bb086603dc13b8edf0e7e3cd4436411b90de0704149410981061e92045c9b70dda26d202bc9c31e82015a041c08b01063b14126408382120d2c38e85e30105042604580e1815621ba045cf65097a2dfc762808b00de07cc5508efb0a5e081c0148481111e22e444a868d01c1022e76281090116081c46141098a4a1b945bf811b021208244318f231ffa20cc7b28d9702c62d84053806d0dfd04267628f650d7a042208dcec51eca1af46d9811b02131abc5b38159073e042411c815682373c8c3728b7f1ffa3d9435e8135041231dc66d84591b463a048ab8da901da046a056c197004d02ae055861f0ca62dfc00d40ab90e226142a980ab119a2182055c8710dfa261430f88691072194c4308efb1eb638cc433867b16fe21ac43185cd0aea02ac0cd88571266213c371823d106502ae195881f03b60cf203dc19b0c69009e0d48027008700544374027808611240c484bb127a292c2d985bb004e03fc6e58637057d009e2248043031212ec2d98a4b127a409c2978489091a009c15f87370249009e22480430312292c49e9027004e0afa021c4490d7e07c40218f11204e0f945bf836b06de05f49458115022e186c09b82150a7a0e84122816f00f614bc2dc85510d0101ee0f884490086409c5bf836f026e02b430d839d043602ac88f842a808707c4021807b015702ac10b8f750af20afa055d01f0a4a24ea03dc1a9008625440f884490a5a134415f893d2086) (ReplayFast.packedGroup 6 0xd1a018c005125d00be0028340805b001426e4025805e3d945bf8f23004a0d9c0168fbf1b2e447c0188b61056e0462012c02f1eca2dfc7258d9700622d840128e571ef900b60178f6516fe3c8c7628153005a420c6cb81d0805b02ac01640319b2e29b45b0402f821a393400280470a4a24ec2458b7f1e463ff43708ec5006600bc0268031123501363628699132e125c47c4047891602aa017c02f006226c44cb8243092d00c600289f9143a28e42618496805f001448a890d1236080c482402d92e626c44cb841b11f100ae002814280430014045401d800a4982009c0b104090016002802b103d00160098867005e00b401088690bde493425e86750d9e007422284e7000a219441c8055066e3efc42b85c3109d00be438802110d2038c0108f7910d100b6016802100261364044401d803a06140108005107200741a4923110d221d40c786f501ba00bc437401d80260074433402f80561aec3e08581054d007600e802110d2001441c802f0c3e09f4018804710ae44ec19b8323097a1b6a023c01d005e00c4182802110d2001441c8013011212f418390ec806300844348709033e126c43a402f804221bc026801d804221a4017801d033e1c243f288610f561a2427584bf1c7a38ec1c9886300620b544374031804205c400e402f8026219a00ec01310ce00bc088800510723fc400e402f8042004c471802f10ea111c010886909c2129c3df8ee10f7600ac00288571072207c33c81dd03f20c2c427832b06ca3b3c419886f0bf6174c3178f0d10c100be0188833005e001441c8f9d10dd00c61b18874805f00ac30f8021044e09a4011886909c2117c0098483005e0c546da8db309b21c7c135402f8056187c01082690046345c003817a80574634016401d860e004e00e922b0026024a00ec005107200bc1f380610026013c3a4922b003a3e740f18627075e00ac6f4823b10c900ae030802f1f3a493c2f186750d7600aa017c02110d20184071402b86da183c01584ad0ec100ae008835904da07b40f4881c803b00b4015802f23720d2484c8ea901d24a4c010815b003a4224434827b093e09ac5ac819700e500be00e8ec503550076010801d030a00ac0c78349005e013c03f826b039200b2017c01d030a063c0cb802c803b0d24372802b237204541a490991d5203a48c38021003a01bc099402b80420d24372802b01c621a2016c005107100ae1a4801300421aec33a86e5005603640c7802f002200b425984bb02b6092426986cb00d6011c30784350202069429c8210805b063c06c83490026110432e844905be00c44ce8349017e26b44ea802d073217fc2d44031869200841aa895b000a25ac4b6892112e2180c2ee402f8b8e16ec1f583e9033a0a147558451062d00ae33a834923320c64279802102b60ce419b86e500261aec01884af249e00ac0178f41034a0302018c349066e1b94213802b805600b6002893080570d6c002891c80270014015803107ca015c5bf802b002612bc35d8067005a03640d8833b067a10dc127406780ea00ac02a805700263eec25786c90d760c5c05b804701d500b61f2805716fe00ac36586c9002612bc016802102b62514027c02110d1004e03a805700561b24010815b0d7638a40d2804f002601d40158b7f07ca019c1b5836d1f7e0fd2033c02b000a00c619b8838802701d435d8e2900ae00ac3649027034a1b2c010815b16fe00141f2808d121e0254018836d066e422c009835904ce18343b189c28063015c01586cb09a60f9419d80670061025602b8021005601d435d8e290d9206940ad804e80f7040c2cf402d805a0dbc29e836a805b1aec21b83b3005a0cf203ac02100f638a4135807480630f94018407b80ae00ac36486cb16fe0f9435d807b002201aa03dc0210eb100b619d836c805700840ad807b10d200ac812849e805702547f88095004238a403d8a9b02b62dfc0e680c7020e46240278025005600b4162409580f60734065407b80f60014010883902fe02541358f91032e446204acb7f2112008428c407f8042057203dc02100eb0574434406f8276109a02bcb7f004200140448931124a119c01089251262493c1f84017a3aa005c194402984261bbc7628874800b00a400288708027153425781ca800b008433a80131e2e218402b887510d20ba4002830f10c6006c1ea842d10de42241f3886d0d0e02f443280550d4e302c2b5857710d50016010867500263c5c174886100ae21d435a8869051a1aec1f2806f10ca110c34486f5090621bc2f190890c1a0d6403a886b0f16001413a817310ae3f1440f40758a3e440c28e816722c901be01081610a31004e010801310d2015c43a86f50b3621ba009c02110d201d40378863051a1aec2f7807b07ce004c0b0812280f7008402b851880eb12f479684c080df219c02b88751c76008402b887510d21eec384833f1dbe067c037886500ea21b41f3851880eb0d24010805710ea21a433a86f510de422402a86a7181615ac435855d0bb2063440f82471f8a0332037c603081e008443486f50d1221bc12d83e70475015e030886700ae01bc03f84bd060e01d43bd87091996012203ac06100de015c18386e50692215c13a832d0c9a0c22030c02910e22dfc842801b1679015e030806f0cea1aec06481a516fe3af47e2802102b63b14134802300ad)) (q (ReplayFast.packedGroup 6 0x34e000807723ea034c05f41098002040c03b803f008e005400e804b0a4a07040748b70820f040c0008047020e0004023810903420702084c001008e02ba083c001002a01dc8fa80bf0c26427a081c00105023fa40238101007e447c04d82eb1ffa055c086807705b608d40d081c116ce03e2080c03f00a60bac7f7800081fb06fc34d81208017002c7f481eb016903e681381fe81ef1b04000403d820619e401e859e807f000400a80770a5a14bc01f803980720282079c03f016103c6050803e811f36646f78dc5178e023c3aa405380a603ca05ac0b5248e3df2045c6e508e501de02780b0807b19e403b81ae806303c4018400180022cf4003808b015600f405040679066094403340ef967a00e482140ed8156038e59e80b08073187c01c405b8c3e016a017c02f10dd00d601a886e8037006c43740e18c3e46da048c09110dd020e041886e80cb019443740c18c3e0302004c00910dd037e0bc886e807f00fc43740b98c3e02e206ec61f2351036e093886e801b00344374045808a21ba06cd28110dd035e913886e8143187c05040cd8ed621ba064c5bf10dd031638d886e817b121c43740bb8e3a21ba05bd21910dd02ce28b886e814f132c43740a59de221ba04fc3c510dd02664b1886e812b11a4437408d863e21ba043c72310dd020693e886e80ff187c874407b94ee21ba03cc57d10dd01ce306886e80df179c437406d8bc221ba035c58910dd01862c3886e80ab18e4437404f9d8a00e2024c9a910ea1bac0264039807206f2023c361050201fa01cc04901c21b94036803916fe089c43781a701ae00f41b08f650a5e016c6cb80cd0d4e1aac0a78f4f01da397412886150c523754626850111a500e6372836116fe3d94023804f132626ec4a680391341013e7b286e506c2011c5bf886f00d60184437805500721bec026404781c21b945bf8361069221bc4348081010e01ec0c9807901b6151c1c984ed008e01b4109804e808f21bc2fd82330eae3b8c035807307b21bec02380bb00dd021e030886e81033d9402ac6fb00a901ee3728b7f0692064c03c8625157501e62fd87d50fae3b8c38580e300d501ce21884ef083d01ae37d804e80c31bec0304063821a021a02ec2790445004635f801080830d740af402587d20a2a011c4cf008206ea00bc06d0e72018c629400f8c721abc0a2400b813601e4007800b002e0a047be4013832a0094011801302b60434035805d0ca602f48a78187100a0c0c0c0829e80bb017403d815a80d7124c096865280bb0094009819500b90096011815b004a01cc035407b8916001a035c195004a008c05e40258026056c29283d10eba1a940eb83030102089406482a114b602948698a5f0b2a17b410f85c51ef5008e0118013021a06540ab809f0189008e88f815b0dca0094009810d000e0d8419a82fa8027056c00981cf00d61a94245849314621fc404d863900f62dfc0d38f23014e223c01180ec80f7056c03586a500e7124c3f88639014101ae086815b02ae02c437280251501004e009806b02b6009424580b080d7056c009848b0dca02c2009c06b03ee056c35284930fe218e403580130142056c05986a509261fc431c8ebd16fe069c7b280dd12a101ae035807b1c96001a035c073011a392c88f8b4100d60262046c195221e02f2009c1950026443c31c401380261b94329807b82b6124c17887f101be0282009c15b0dca39748dd861500260282031c1530185017e04d871080b719dc33c852f0472447c6cb82fb24b9007e058801f0141001e00388648097068c0878146803709ec36086791f7e1f04178826100f6160438982da800321d405880010129001e00380a1000202c4003cb3d00ae117c42b80070b9e012c4348f2310662dfc06b88630036140411e806d10ce3d9425b823b188d012e30f821300ad00f6372848b00950006000801590d200a402b40018002015a009c0090d4a0bdc2498f0b0c710006000802f001a019442b886310c221ac00a85350cd2070c07780091f5e02da000c05b005e0034032803d16fe1834430886b002600042f38af1244e1b9c03180d904aa0db4093811d060e290a009c66916fe21d442b806b103e0b9442780131e620b4441c405b80b614ba017c67700bd005600a8865001a019442b802f00be21ac29a866901de215c04683d51d8a21d40dc92270c064a34242883281df176c36388070ffe3b1491088751066180c6a882a8805f215c33086790cee00bc0e3886b098e0e0c4338dd7230a0e3a02fc00d007a104428f858118160f34354805f1ece0a72074c0a1001202c2071c06d09de1e1a06ec88f1172225401c883281af3ff4297404b804a14ba01ac5e721a6012c01a40398326180401c40cd8146414200fc31f003d01ce89e809b013e3904292851322f212d449180fd0026094c2d880730382068a015c0250dc90016015800509f61872065c20d006503261e8811e80b311b42579198800b001402c40c7800a0522060c00501dd02f6002874e817300140b640b7800a079a058c00503f5028600287a4812b00143cb4093800a0efa046c0050661022e002859681130014549407f800a1faa03ac0051ff501ce0028ac280df00144e5406b800a0d0a033c00510590186002885280af00144394055800a274a027c0051335013600289aa808f00144da4033800a) (ReplayFast.packedGroup 5 0x21d437680810dd6218c00788710032010c1d3400580020074002803f01fe372c6cc86e5001607ac0f288330176094403386ed105d002e8f080b4800b0054372803f003a03fc6e58a9b000600140d98001001604fc3728bdb185230bc07a869b189a0f0431480b308e60ae477a401d807e365c0018481000a00542838021005600b407480b10142033c39686af001a020c03c8045209e218c0388139003a30a40519079227a0062016c015009600c4058401d8d360072010c03f0006120400a802b0a4e000c2408015007e0bac05880a116ce03e4006802c803b06fc07d8139189a0f0404b87b101aa3bd2001c01d01da00fc88f8d9701ee005400185251462122c785809b00421a7c2b780310095008614980548007382c002803f01ee00845e7803701da365c00a85070a4e03a405086af008600340418079000615ac6fd804701a243ac06c8344806302840324021a23e365c861843d01fe05da002c0ed000a00fc00a802100ca00346a085250106037c0048d3f16ce00c46e5810518d641e422c8d34806307d425d802c804300140db8005003a00fc06e8dcb032a038403f822f01fe041412b802106d6063c6984021a3820c9c01880cb148d00760278000800b00740778005003a0054076803d00a60dbc01081c1026e02fa013c081017d0086013848b0086149c010802d09f64a3c060403d807e03dc00a80ff1ffe13c4013848b0086016c293802d1f4e02ba002c03d0009011e84685de807b0074077803f0136055c08682eb04162d9c02f80f90381001600e80f7002a00f407780ab008e009c0438004808f007407788750a06012201ec015007e026c152401d807e007407f8dcb041603dc00a804700ba00f429340478416000402380a10162031402180be803b034c00e805100bb00fc00a85251f7e02ac59e805d0152031c0028505015a26b2054c0ab01ee0204043c0870059017605585010a0613dc0638081136d0146069803f002a00742928fbf04f20a3408082b9223e03dc283843d01364b84175814b129e055c15980e70156015402e845f0a02140c27b80c7136e027c02882da80bb02ac02e8cb11966329465383c1012e06fc34d87b080bb01745208c6318ca319c07e8c6880bb02a4398877100ba345c7308d2280bb02a4399877f0e5e1e04398877108b2017468a81751a25017602e8e611a4101761e08097087e09bc1f790211a3d00760698101007e447c6cb801d0136253c14a8103015e01740d08234803b034c025803f002a00ac08181970039040e08581c08057013c015800681a700fc6cb80150002011c0818077020e042410c91f50756034a085d1db017d))) (q (q (ReplayFast.packedGroup 4 0x4a4c0f780c9003a0a0c14b8011014e024c230800a803b00040028199245e149400e83150066033405e85ab0043022c05f85330282023a00ec00522f202dc04980bf139d00660078013000a44d46cb9185002a02442938e51021a43fc24e80650139005601c80008027004c007852d099e030c05c4013967a14bc079852c8023022418a80d706d9003e00780ab01c6003e007801116fe03c429640118a5e003e0008057001e122c0e191850029003e0078b7f0141003e00880050222008c0a98b7f01b6027c040800f00120194293806d01be010c2e580cd00d2082c847809302b215ac00c8f43010a0d2400587ff0e6a05340a880d50a06255a008c021000a02b400a819900222dfc7d7801d026e0dbc02c8012804309ec33c86bf089e0c5a00ec67900c6416a008c00522f219e48fa8b7f07ca1afc21b82f11ce23cc4008844f062a0224873801502d60db40f080e48027004c293401985b604a403e4015821a416c075400f80de036a005c97f13462b3c0264005807e000c00a802b0141000e076803f223e365c0018015000a002c04d80f9146200ea005c043167a009a002cb3d00860702001c03f002a00ac0508005002a00fc0158003090202c40068074800b005401f80050056007410580ff1b2e08246e58a9b0006120410c804700ae) (ReplayFast.packedGroup 3 0x7c1904011801e00544198011001a005c43280090082203c756926d10c1005e000886680070024419835d001e00040d680150026000c34481111e821f3400b88868017005429a802f10d50006000800a8027003c432401190e21bac004400f80121b5c00a80b100860aea005c02910d1002600a8b3d10e90016021801a8003004c00786bf002a2cf400c84cf0a4a03b404180430012037c5b3815900f200140ff9179096248bc0cc8001011a3efc15982b1025607f406480a50041000607680150026006429280df00c2010c0078079075a00245b3806b03fe00140cc84cf245e12c40419079004a15ac59e86bf0002)) (q (ReplayFast.packedGroup 2 0x540078007000201dc032806f0d82035c001807300f600d2000c0090dae02c40008867002a0194006800f000e00440f5881f001200040d680130d12111c00588611e121ee438487a7101220547ca8017107221ac33c8005013202540c581d4802f003c00380090dae1acc33488a90fda0cac1998271064e) (ReplayFast.packedGroup 0 0x2b80090576))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25028 : (runProg 6 (evenMask 217) (s25028,get4 s25028 0) p25028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h32 h64 h78 h79 h96 h104 h106 h111 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u2 := (R (R (R (R Z3997 u14 14) u32 32) u78 78) u96 96)
  have u66 := (R (R (R (R Z3998 u14 14) u32 32) u78 78) u96 96)
  have u3 := (R (R (R (R Z3999 u14 14) u32 32) u78 78) u96 96)
  have u67 := (R (R (R (R Z4000 u14 14) u32 32) u78 78) u96 96)
  have u15 := (R (R (R (R (R Z4738 u14 14) u32 32) u78 78) u79 79) u96 96)
  have u42 := (R (R (R (R (R Z4828 u14 14) u32 32) u78 78) u96 96) u106 106)
  have good : Claims4 f s25028 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1098,Z5721,Z1098,Z1098⟩,⟨Z1968,Z6930,Z1968,Z1968⟩,⟨(R u53 Z2819 53),(R Z7819 u104 104),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z333 u67 67) u79 79),(R (R Z4847 u14 14) u78 78),(R (R Z333 u67 67) u79 79),(R (R Z333 u67 67) u79 79)⟩,⟨(R u121 Z1274 121),Z6070,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2242,Z7124,Z2242,Z2242⟩,(R Z2998 u106 106)⟩,⟨⟨(R u68 Z580 68),Z5247,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1445 u96 96),(R Z6338 u111 111),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u15 Z2419 15),(R Z7287 u111 111),(R u15 Z2419 15),(R u15 Z2419 15)⟩,(R u64 (R Z3289 u32 32) 64)⟩,⟨⟨Z908,(R (R Z5590 u32 32) u96 96),Z908,Z908⟩,⟨Z1712,(R Z6658 u104 104),Z1712,Z1712⟩,⟨Z2703,Z7578,Z2703,Z2703⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4756 u14 14) u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1126,Z5789,Z1126,Z1126⟩,⟨Z2003,Z6974,Z2003,Z2003⟩,(R u64 Z2873 64)⟩,⟨⟨(R u68 Z372 68),(R (R Z4880 u14 14) u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1325,Z6136,Z1325,Z1325⟩,⟨Z2295,Z7168,Z2295,Z2295⟩,Z3093⟩,⟨⟨(R Z650 u78 78),(R (R Z5327 u32 32) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1495,Z6402,Z1495,Z1495⟩,⟨(R u64 Z2473 64),(R Z7347 u104 104),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3382⟩,⟨⟨Z958,(R (R Z5618 u32 32) u96 96),Z958,Z958⟩,⟨Z1802,Z6736,Z1802,Z1802⟩,⟨(R u53 Z2728 53),Z7663,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4793 u14 14) u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1163,Z5860,Z1163,Z1163⟩,⟨Z2083,(R Z7013 u111 111),Z2083,Z2083⟩,(R u57 Z2922 57)⟩,⟨⟨Z440,(R (R Z4898 u14 14) u78 78),Z440,Z440⟩,⟨Z1358,(R Z6210 u104 104),Z1358,Z1358⟩,⟨Z2350,Z7193,Z2350,Z2350⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u15 Z720 15),Z5420,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6510 u104 104),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2560,(R Z7392 u111 111),Z2560,Z2560⟩,Z3472⟩,⟨⟨(R u4 Z989 4),(R (R Z5636 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1836 4),(R Z6826 u111 111),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2748 117),Z7695,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),(R (R (R (R Z4826 u14 14) u32 32) u78 78) u96 96),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1218,Z6004,Z1218,Z1218⟩,⟨Z2194,Z7053,Z2194,Z2194⟩,Z2946⟩,⟨⟨(R Z543 u67 67),(R (R Z5125 u32 32) u96 96),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1394,(R Z6284 u111 111),Z1394,Z1394⟩,⟨Z2402,(R Z7245 u111 111),Z2402,Z2402⟩,(R (R (R Z3258 u111 111) u123 123) u128 128)⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z5479,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1592,Z6604,Z1592,Z1592⟩,⟨Z2645,(R (R Z7476 u104 104) u111 111),Z2645,Z2645⟩,Z3566⟩,⟨⟨(R u117 Z1053 117),(R (R Z5652 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1907 117),Z6905,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2780 117),Z7759,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z3878,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1107,Z5725,Z1107,Z1107⟩,⟨(R Z1973 u104 104),Z6937,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2833 117),(R Z7833 u104 104),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4852 u14 14) u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1280 121),(R Z6080 u104 104),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2273,(R Z7131 u104 104),Z2273,Z2273⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z587 68),Z5260,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1470,Z6354,Z1470,Z1470⟩,⟨(R u64 Z2457 64),Z7299,(R u64 Z2457 64),(R u64 Z2457 64)⟩,Z3337⟩,⟨⟨(R Z915 u66 66),(R (R Z5594 u32 32) u96 96),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R (R Z1760 u66 66) u106 106),(R (R Z6664 u104 104) u111 111),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,⟨Z2710,(R Z7602 u111 111),Z2710,Z2710⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4763 u14 14) u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1131,Z5806,Z1131,Z1131⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z6979 u111 111),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u64 Z2879 64)⟩,⟨⟨(R u1 Z389 1),(R (R Z4884 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1330,Z6150,Z1330,Z1330⟩,⟨Z2320,Z7178,Z2320,Z2320⟩,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨(R u15 Z708 15),(R (R Z5347 u32 32) u96 96),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1499,Z6418,Z1499,Z1499⟩,⟨(R (R Z2502 u104 104) u111 111),(R Z7356 u104 104),(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,Z3417⟩,⟨⟨(R Z967 u67 67),(R (R Z5622 u32 32) u96 96),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R Z1814 u67 67),(R Z6758 u104 104),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u53 Z2735 53),(R Z7670 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4797 u14 14) u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1178,Z5956,Z1178,Z1178⟩,⟨(R u121 Z2121 121),(R Z7022 u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2929 57)⟩,⟨⟨(R (R Z490 u66 66) u106 106),(R (R Z4903 u14 14) u78 78),(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨Z1369,(R Z6222 u111 111),Z1369,Z1369⟩,⟨(R u42 Z2359 42),(R Z7199 u111 111),(R u42 Z2359 42),(R u42 Z2359 42)⟩,Z3203⟩,⟨⟨(R u15 Z724 15),(R (R Z5434 u32 32) u96 96),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1553,Z6536,Z1553,Z1553⟩,⟨Z2585,(R Z7428 u104 104),Z2585,Z2585⟩,Z3493⟩,⟨⟨(R u68 Z1004 68),(R (R Z5640 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1853 68),(R Z6860 u111 111),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2752 117),Z7708,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3778⟩⟩,⟨⟨⟨Z281,(R (R (R (R Z4831 u14 14) u32 32) u78 78) u96 96),Z281,Z281⟩,⟨(R Z1230 u96 96),(R Z6018 u111 111),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2210,Z7063,Z2210,Z2210⟩,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z548 4),Z5220,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1419 u32 32),Z6302,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2406,Z7252,Z2406,Z2406⟩,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨(R u65 Z845 65),Z5508,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1601 u96 96),Z6614,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R Z2665 u123 123),(R Z7483 u111 111),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3581⟩,⟨⟨(R u117 Z1062 117),Z5662,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1914 117),Z6909,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2784 117),(R Z7779 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1116,Z5736,Z1116,Z1116⟩,⟨Z1978,(R Z6943 u111 111),Z1978,Z1978⟩,⟨(R u117 Z2843 117),(R (R Z7840 u104 104) u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4857 u14 14) u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1299,(R Z6092 u111 111),Z1299,Z1299⟩,⟨Z2278,Z7135,Z2278,Z2278⟩,(R u57 Z3015 57)⟩,⟨⟨Z599,Z5267,Z599,Z599⟩,⟨Z1474,Z6366,Z1474,Z1474⟩,⟨(R u64 Z2464 64),Z7330,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3352⟩,⟨⟨Z930,(R (R Z5599 u32 32) u96 96),Z930,Z930⟩,⟨(R (R Z1764 u66 66) u106 106),Z6682,(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,⟨Z2716,(R Z7649 u111 111),Z2716,Z2716⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R (R Z4769 u14 14) u78 78),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1146,Z5821,Z1146,Z1146⟩,⟨Z2038,(R Z6995 u104 104),Z2038,Z2038⟩,(R (R Z2906 u104 104) u128 128)⟩,⟨⟨(R u65 Z421 65),(R (R Z4890 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1337,Z6174,Z1337,Z1337⟩,⟨Z2330,(R Z7182 u104 104),Z2330,Z2330⟩,Z3105⟩,⟨⟨(R u15 Z712 15),(R (R Z5351 u32 32) u96 96),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1509,Z6450,Z1509,Z1509⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z7367 u111 111),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3428⟩,⟨⟨(R u4 Z973 4),(R (R Z5628 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1818,Z6781,Z1818,Z1818⟩,⟨(R u117 Z2739 117),(R (R Z7675 u104 104) u111 111),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3729⟩⟩,⟨⟨⟨Z225,(R (R Z4809 u14 14) u78 78),Z225,Z225⟩,⟨Z1186,Z5970,Z1186,Z1186⟩,⟨(R u121 Z2128 121),(R Z7028 u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u15 Z500 15),(R (R Z5115 u32 32) u96 96),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1375,Z6236,Z1375,Z1375⟩,⟨Z2377,Z7229,Z2377,Z2377⟩,(R Z3207 u128 128)⟩,⟨⟨(R u15 Z729 15),(R (R Z5439 u32 32) u96 96),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u15 Z1567 15),Z6550,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2604,(R Z7441 u111 111),Z2604,Z2604⟩,Z3530⟩,⟨⟨(R u68 Z1012 68),(R (R Z5644 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1864 68),(R Z6878 u111 111),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2756 53),Z7733,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3787⟩⟩,⟨⟨⟨Z310,(R (R (R (R Z4835 u14 14) u32 32) u78 78) u96 96),Z310,Z310⟩,⟨Z1235,Z6038,Z1235,Z1235⟩,⟨Z2219,(R Z7101 u104 104),Z2219,Z2219⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z557 4),(R (R Z5239 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1424,Z6316,Z1424,Z1424⟩,⟨(R u15 Z2411 15),(R Z7266 u104 104),(R u15 Z2411 15),(R u15 Z2411 15)⟩,(R u64 Z3269 64)⟩,⟨⟨Z864,(R (R Z5516 u32 32) u96 96),Z864,Z864⟩,⟨(R u1 Z1663 1),(R Z6632 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2669,Z7522,Z2669,Z2669⟩,Z3586⟩,⟨⟨(R u117 Z1069 117),Z5698,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1935,Z6915,Z1935,Z1935⟩,⟨(R u117 Z2788 117),Z7792,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z3888,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1122,Z5742,Z1122,Z1122⟩,⟨Z1986,(R Z6965 u104 104),Z1986,Z1986⟩,(R u117 Z2847 117)⟩,⟨⟨(R u68 Z361 68),(R (R Z4875 u14 14) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1310,Z6118,Z1310,Z1310⟩,⟨(R Z2290 u106 106),(R Z7155 u111 111),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u64 Z3070 64)⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z5306,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1479,(R Z6378 u104 104),Z1479,Z1479⟩,⟨Z2469,Z7339,Z2469,Z2469⟩,Z3359⟩,⟨⟨(R Z941 u3 3),(R (R Z5605 u32 32) u96 96),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1782,Z6715,Z1782,Z1782⟩,⟨(R u53 Z2722 53),(R Z7657 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R (R (R Z4786 u14 14) u32 32) u78 78) u96 96),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1155,Z5833,Z1155,Z1155⟩,⟨Z2053,(R Z7006 u111 111),Z2053,Z2053⟩,(R (R Z2910 u104 104) u128 128)⟩,⟨⟨(R u65 Z428 65),(R (R Z4894 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1341,Z6194,Z1341,Z1341⟩,⟨Z2346,Z7186,Z2346,Z2346⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u15 Z716 15),Z5367,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1535,Z6486,Z1535,Z1535⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7384 u104 104),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3465⟩,⟨⟨(R u4 Z982 4),(R (R Z5632 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1828 4),Z6822,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2743 117),(R Z7685 u111 111),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3737⟩⟩,⟨⟨⟨(R Z251 u2 2),(R (R Z4820 u14 14) u78 78),(R Z251 u2 2),(R Z251 u2 2)⟩,⟨(R Z1208 u32 32),Z5990,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u42 Z2151 42),Z7038,(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u121 Z2942 121)⟩,⟨⟨Z523,(R (R Z5121 u32 32) u96 96),Z523,Z523⟩,⟨(R Z1390 u123 123),Z6266,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R (R Z2396 u78 78) u106 106),Z7234,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,(R u64 Z3216 64)⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5452,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1571,(R Z6580 u104 104),Z1571,Z1571⟩,⟨Z2623,(R Z7458 u111 111),Z2623,Z2623⟩,Z3543⟩,⟨⟨Z1018,(R (R Z5648 u32 32) u96 96),Z1018,Z1018⟩,⟨(R u53 Z1885 53),(R Z6895 u104 104),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2760 53),(R Z7745 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3799⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),(R (R Z4841 u14 14) u78 78),(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,⟨(R u121 Z1265 121),Z6050,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2238 u111 111) u123 123),Z7116,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u4 Z564 4),(R (R Z5243 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1436,(R Z6326 u104 104),Z1436,Z1436⟩,⟨Z2415,(R Z7279 u104 104),Z2415,Z2415⟩,(R u64 Z3276 64)⟩,⟨⟨Z897,(R (R Z5520 u32 32) u96 96),Z897,Z897⟩,⟨(R u65 Z1698 65),(R Z6644 u111 111),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2693,Z7535,Z2693,Z2693⟩,Z3594⟩,⟨⟨Z1087,Z5703,Z1087,Z1087⟩,⟨Z1945,Z6924,Z1945,Z1945⟩,⟨(R u53 Z2809 53),(R Z7806 u104 104),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3875,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1103,Z5722,Z1103,Z1103⟩,⟨Z1970,Z6934,Z1970,Z1970⟩,⟨(R u53 Z2820 53),(R (R Z7820 u104 104) u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z334,(R (R Z4848 u14 14) u78 78),Z334,Z334⟩,⟨(R u121 Z1276 121),Z6072,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u42 Z2243 42),Z7126,(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z581 68),Z5251,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1446 u96 96),(R Z6340 u111 111),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u15 Z2420 15),(R Z7290 u111 111),(R u15 Z2420 15),(R u15 Z2420 15)⟩,(R u64 (R Z3290 u32 32) 64)⟩,⟨⟨(R Z911 u66 66),(R (R Z5591 u32 32) u96 96),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u42 Z1729 42),(R Z6660 u104 104),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2706,Z7588,Z2706,Z2706⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R (R Z4757 u14 14) u78 78),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1127,Z5794,Z1127,Z1127⟩,⟨(R (R Z2024 u104 104) u111 111),Z6975,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R u64 Z2876 64)⟩,⟨⟨(R u68 Z377 68),(R (R Z4881 u14 14) u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1326,Z6138,Z1326,Z1326⟩,⟨Z2310,Z7173,Z2310,Z2310⟩,Z3094⟩,⟨⟨(R Z651 u79 79),(R (R Z5340 u32 32) u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1496,Z6406,Z1496,Z1496⟩,⟨(R u64 Z2474 64),Z7348,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3384⟩,⟨⟨Z961,(R (R Z5619 u32 32) u96 96),Z961,Z961⟩,⟨Z1803,(R Z6742 u104 104),Z1803,Z1803⟩,⟨(R u53 Z2729 53),(R Z7664 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4794 u14 14) u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1165,Z5866,Z1165,Z1165⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z7016 u104 104),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u57 Z2926 57)⟩,⟨⟨(R (R Z461 u2 2) u14 14),(R (R Z4899 u14 14) u78 78),(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨Z1363,(R Z6212 u104 104),Z1363,Z1363⟩,⟨(R u42 Z2353 42),Z7194,(R u42 Z2353 42),(R u42 Z2353 42)⟩,Z3158⟩,⟨⟨(R u15 Z721 15),Z5422,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6514,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2576,(R Z7395 u111 111),Z2576,Z2576⟩,Z3473⟩,⟨⟨(R u4 Z990 4),(R (R Z5637 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1837 4),Z6827,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2749 117),Z7701,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),(R (R (R (R Z4827 u14 14) u32 32) u78 78) u96 96),(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1221,(R Z6006 u104 104),Z1221,Z1221⟩,⟨Z2196,Z7056,Z2196,Z2196⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z5136,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1398,Z6286,Z1398,Z1398⟩,⟨Z2403,Z7248,Z2403,Z2403⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u1 Z814 1),Z5496,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1594,(R Z6606 u104 104),Z1594,Z1594⟩,⟨Z2649,(R Z7477 u104 104),Z2649,Z2649⟩,Z3575⟩,⟨⟨(R u117 Z1056 117),Z5654,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1909 117),Z6906,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2781 117),(R Z7760 u111 111),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1110,Z5728,Z1110,Z1110⟩,⟨(R Z1974 u104 104),Z6938,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2834 117),(R (R Z7834 u104 104) u111 111),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4853 u14 14) u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1282,Z6084,Z1282,Z1282⟩,⟨Z2274,Z7132,Z2274,Z2274⟩,(R u57 Z3012 57)⟩,⟨⟨(R u68 Z589 68),Z5261,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1471,Z6358,Z1471,Z1471⟩,⟨Z2459,(R Z7301 u104 104),Z2459,Z2459⟩,Z3339⟩,⟨⟨(R Z916 u66 66),(R (R Z5595 u32 32) u96 96),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R Z1761 u66 66),(R Z6666 u104 104),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2713,(R Z7615 u111 111),Z2713,Z2713⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4765 u14 14) u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1134,Z5809,Z1134,Z1134⟩,⟨(R (R Z2028 u104 104) u111 111),Z6980,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,Z2882⟩,⟨⟨(R u1 Z392 1),(R (R Z4885 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1331,(R Z6158 u111 111),Z1331,Z1331⟩,⟨Z2321,Z7179,Z2321,Z2321⟩,(R (R Z3101 u123 123) u128 128)⟩,⟨⟨(R u15 Z709 15),(R (R Z5348 u32 32) u96 96),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1500,(R Z6426 u104 104),Z1500,Z1500⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z7359 u111 111),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3422⟩,⟨⟨(R Z968 u67 67),(R (R Z5623 u32 32) u96 96),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R Z1815 u67 67),(R Z6761 u111 111),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u53 Z2736 53),Z7671,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4798 u14 14) u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1179,Z5958,Z1179,Z1179⟩,⟨(R u121 Z2123 121),(R Z7023 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2931 121)⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),(R (R Z5060 u32 32) u96 96),(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,⟨Z1370,(R Z6224 u111 111),Z1370,Z1370⟩,⟨(R u42 Z2360 42),Z7200,(R u42 Z2360 42),(R u42 Z2360 42)⟩,Z3204⟩,⟨⟨(R u15 Z725 15),(R (R Z5435 u32 32) u96 96),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1564,Z6538,Z1564,Z1564⟩,⟨Z2598,Z7430,Z2598,Z2598⟩,Z3498⟩,⟨⟨(R u68 Z1006 68),(R (R Z5641 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1854 68),(R (R Z6871 u104 104) u111 111),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2753,Z7723,Z2753,Z2753⟩,Z3780⟩⟩,⟨⟨⟨(R u15 Z295 15),(R (R (R (R Z4832 u14 14) u32 32) u78 78) u96 96),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R Z1232 u96 96),Z6022,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2212,(R Z7065 u111 111),Z2212,Z2212⟩,(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨(R u4 Z551 4),(R (R Z5222 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1420 u32 32),Z6306,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2407,(R Z7254 u111 111),Z2407,Z2407⟩,(R u64 Z3265 64)⟩,⟨⟨(R u65 Z849 65),(R (R Z5510 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z6618 u111 111),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2666,(R Z7486 u111 111),Z2666,Z2666⟩,Z3582⟩,⟨⟨(R u117 Z1064 117),Z5680,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1917 117),(R Z6911 u104 104),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2785 117),(R Z7782 u104 104),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1117,Z5737,Z1117,Z1117⟩,⟨Z1982,Z6944,Z1982,Z1982⟩,⟨(R u117 Z2844 117),Z7844,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4858 u14 14) u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1300,Z6094,Z1300,Z1300⟩,⟨Z2285,Z7141,Z2285,Z2285⟩,Z3052⟩,⟨⟨(R u15 Z615 15),Z5283,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1475,Z6368,Z1475,Z1475⟩,⟨(R u64 Z2466 64),Z7332,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3353⟩,⟨⟨Z935,(R (R Z5601 u32 32) u96 96),Z935,Z935⟩,⟨Z1765,Z6694,Z1765,Z1765⟩,⟨Z2717,Z7650,Z2717,Z2717⟩,Z3686⟩⟩,⟨⟨⟨Z175,(R (R (R (R Z4771 u14 14) u32 32) u78 78) u96 96),Z175,Z175⟩,⟨Z1150,Z5822,Z1150,Z1150⟩,⟨Z2042,(R Z6998 u111 111),Z2042,Z2042⟩,(R Z2907 u128 128)⟩,⟨⟨(R u65 Z422 65),(R (R Z4891 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1338,Z6178,Z1338,Z1338⟩,⟨(R Z2342 u111 111),Z7183,(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u15 Z713 15),Z5352,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1518,Z6462,Z1518,Z1518⟩,⟨Z2507,(R Z7371 u104 104),Z2507,Z2507⟩,Z3430⟩,⟨⟨(R u4 Z976 4),(R (R Z5629 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1822 4),(R Z6787 u104 104),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2740 117),(R Z7679 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3732⟩⟩,⟨⟨⟨Z228,(R (R Z4811 u14 14) u78 78),Z228,Z228⟩,⟨(R Z1203 u32 32),Z5978,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2131 u106 106),(R Z7031 u111 111),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u15 Z506 15),(R (R Z5118 u32 32) u96 96),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1379,Z6238,Z1379,Z1379⟩,⟨Z2382,Z7230,Z2382,Z2382⟩,(R Z3208 u128 128)⟩,⟨⟨Z758,(R (R Z5440 u32 32) u96 96),Z758,Z758⟩,⟨Z1568,(R Z6558 u111 111),Z1568,Z1568⟩,⟨Z2607,(R Z7450 u111 111),Z2607,Z2607⟩,Z3531⟩,⟨⟨(R u68 Z1013 68),(R (R Z5645 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1871,Z6885,Z1871,Z1871⟩,⟨(R u53 Z2757 53),(R Z7738 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3789⟩⟩,⟨⟨⟨Z311,(R (R (R (R Z4836 u14 14) u32 32) u78 78) u96 96),Z311,Z311⟩,⟨(R u57 Z1239 57),Z6040,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2224,Z7109,Z2224,Z2224⟩,(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨(R u4 Z560 4),(R (R Z5240 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1429,Z6318,Z1429,Z1429⟩,⟨Z2412,(R Z7269 u111 111),Z2412,Z2412⟩,(R u64 Z3270 64)⟩,⟨⟨Z882,(R (R Z5517 u32 32) u96 96),Z882,Z882⟩,⟨(R u65 Z1689 65),Z6634,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2671,(R Z7525 u104 104),Z2671,Z2671⟩,Z3589⟩,⟨⟨Z1076,Z5699,Z1076,Z1076⟩,⟨Z1937,Z6917,Z1937,Z1937⟩,⟨(R u117 Z2789 117),(R Z7797 u104 104),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z3890,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1123,Z5745,Z1123,Z1123⟩,⟨Z1995,Z6967,Z1995,Z1995⟩,(R u117 Z2848 117)⟩,⟨⟨(R u68 Z365 68),(R (R Z4876 u14 14) u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1315,Z6122,Z1315,Z1315⟩,⟨(R Z2291 u106 106),(R Z7158 u104 104),(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R u64 Z3071 64)⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z5308,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1481,Z6382,Z1481,Z1481⟩,⟨(R u64 Z2470 64),(R Z7340 u111 111),(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3373⟩,⟨⟨Z952,(R (R Z5606 u32 32) u96 96),Z952,Z952⟩,⟨(R Z1787 u3 3),Z6723,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u53 Z2724 53),Z7660,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z4787 u14 14) u78 78),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1158,Z5837,Z1158,Z1158⟩,⟨Z2054,Z7009,Z2054,Z2054⟩,(R (R Z2911 u104 104) u128 128)⟩,⟨⟨(R u65 Z430 65),(R (R Z4895 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1346,Z6196,Z1346,Z1346⟩,⟨(R Z2347 u111 111),Z7190,(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u15 Z717 15),Z5397,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1544,Z6494,Z1544,Z1544⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7385 u104 104) u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3467⟩,⟨⟨(R u4 Z984 4),(R (R Z5633 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1831 4),(R Z6823 u104 104),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2744 117),Z7688,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3738⟩⟩,⟨⟨⟨Z258,(R (R Z4822 u14 14) u78 78),Z258,Z258⟩,⟨Z1211,Z5994,Z1211,Z1211⟩,⟨(R u42 Z2154 42),Z7041,(R u42 Z2154 42),(R u42 Z2154 42)⟩,(R u121 Z2943 121)⟩,⟨⟨Z535,(R (R Z5122 u32 32) u96 96),Z535,Z535⟩,⟨(R Z1391 u123 123),(R Z6270 u104 104),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z7235 u111 111),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,(R u64 Z3218 64)⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z5462,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u15 Z1572 15),(R Z6592 u111 111),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2634,(R Z7465 u111 111),Z2634,Z2634⟩,Z3546⟩,⟨⟨(R u53 Z1027 53),(R (R Z5649 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1900 117),(R Z6898 u111 111),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2761 53),Z7749,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3801⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),(R (R Z4842 u14 14) u78 78),(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,⟨(R u121 Z1268 121),Z6054,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2239 u123 123),Z7120,(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u4 Z566 4),(R (R Z5244 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1441 u96 96),(R Z6328 u104 104),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u15 Z2416 15),(R (R Z7280 u104 104) u111 111),(R u15 Z2416 15),(R u15 Z2416 15)⟩,(R u64 Z3278 64)⟩,⟨⟨Z899,Z5556,Z899,Z899⟩,⟨(R u65 Z1700 65),Z6646,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2694,(R Z7561 u111 111),Z2694,Z2694⟩,Z3595⟩,⟨⟨Z1088,Z5707,Z1088,Z1088⟩,⟨Z1948,(R Z6926 u104 104),Z1948,Z1948⟩,⟨(R u53 Z2810 53),(R Z7809 u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3876,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1104,Z5723,Z1104,Z1104⟩,⟨(R Z1971 u104 104),Z6935,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2821 53),(R Z7824 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4850 u14 14) u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1277 121),Z6076,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u42 Z2245 42),Z7128,(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u68 Z583 68),Z5254,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1447,Z6342,Z1447,Z1447⟩,⟨(R u15 Z2421 15),Z7295,(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3317⟩,⟨⟨(R Z913 u66 66),(R (R Z5592 u32 32) u96 96),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1744,(R (R Z6661 u104 104) u111 111),Z1744,Z1744⟩,⟨Z2707,(R Z7594 u111 111),Z2707,Z2707⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4759 u14 14) u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1128,Z5795,Z1128,Z1128⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z6976 u104 104),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u64 Z2877 64)⟩,⟨⟨(R Z384 u104 104),(R (R Z4882 u14 14) u78 78),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1328,Z6142,Z1328,Z1328⟩,⟨Z2316,Z7176,Z2316,Z2316⟩,Z3098⟩,⟨⟨(R u15 Z706 15),(R (R Z5345 u32 32) u96 96),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1497,Z6414,Z1497,Z1497⟩,⟨Z2493,(R Z7350 u111 111),Z2493,Z2493⟩,Z3412⟩,⟨⟨(R Z964 u67 67),(R (R Z5620 u32 32) u96 96),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1808,Z6748,Z1808,Z1808⟩,⟨(R u53 Z2731 53),Z7665,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4795 u14 14) u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1172,Z5868,Z1172,Z1172⟩,⟨(R u57 (R u42 Z2089 42) 57),Z7018,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u57 Z2927 57)⟩,⟨⟨(R (R Z487 u66 66) u78 78),(R (R Z4901 u14 14) u78 78),(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,⟨Z1367,Z6214,Z1367,Z1367⟩,⟨(R u42 Z2354 42),(R Z7196 u104 104),(R u42 Z2354 42),(R u42 Z2354 42)⟩,(R u64 Z3174 64)⟩,⟨⟨(R u15 Z722 15),Z5428,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z1551 u78 78),(R Z6522 u111 111),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2581,Z7424,Z2581,Z2581⟩,Z3488⟩,⟨⟨(R u68 Z999 68),(R (R Z5638 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1838 4),(R Z6845 u111 111),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2750 117),(R Z7702 u111 111),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3775⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),(R (R (R (R Z4829 u14 14) u32 32) u78 78) u96 96),(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1224,Z6010,Z1224,Z1224⟩,⟨Z2198,Z7057,Z2198,Z2198⟩,(R u57 (R u42 Z2949 42) 57)⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z5195 u32 32) u96 96),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R Z1415 u32 32),Z6294,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2404,Z7250,Z2404,Z2404⟩,(R (R (R Z3260 u111 111) u123 123) u128 128)⟩,⟨⟨(R u65 Z840 65),Z5500,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1597,Z6610,Z1597,Z1597⟩,⟨(R Z2660 u123 123),Z7479,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3577⟩,⟨⟨(R u117 Z1058 117),Z5659,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1911 117),Z6907,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2782 117),Z7772,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1113,Z5730,Z1113,Z1113⟩,⟨(R Z1976 u104 104),(R Z6940 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2835 117),(R (R Z7837 u104 104) u111 111),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4854 u14 14) u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1288,Z6086,Z1288,Z1288⟩,⟨Z2275,Z7133,Z2275,Z2275⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z590 68),Z5264,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1472,Z6362,Z1472,Z1472⟩,⟨(R u64 Z2460 64),(R Z7304 u111 111),(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3341⟩,⟨⟨Z917,(R (R Z5596 u32 32) u96 96),Z917,Z917⟩,⟨(R (R Z1762 u66 66) u106 106),Z6674,(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,⟨Z2714,(R (R Z7620 u104 104) u111 111),Z2714,Z2714⟩,Z3682⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4766 u14 14) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1135,Z5810,Z1135,Z1135⟩,⟨Z2032,(R Z6986 u104 104),Z2032,Z2032⟩,Z2892⟩,⟨⟨(R u65 Z415 65),(R (R Z4887 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1335,Z6162,Z1335,Z1335⟩,⟨Z2326,Z7180,Z2326,Z2326⟩,(R Z3102 u123 123)⟩,⟨⟨(R u15 Z710 15),(R (R Z5349 u32 32) u96 96),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1505,Z6430,Z1505,Z1505⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z7362,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,Z3424⟩,⟨⟨(R Z969 u67 67),(R (R Z5624 u32 32) u96 96),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1816 u67 67),Z6770,(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨(R u117 Z2737 117),(R Z7673 u104 104),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4799 u14 14) u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1181,Z5962,Z1181,Z1181⟩,⟨(R u121 Z2125 121),(R (R Z7024 u104 104) u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2932 121)⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),(R (R Z5075 u32 32) u96 96),(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106)⟩,⟨Z1372,Z6226,Z1372,Z1372⟩,⟨(R u42 Z2365 42),Z7217,(R u42 Z2365 42),(R u42 Z2365 42)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u15 Z726 15),(R (R Z5436 u32 32) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u15 Z1565 15),Z6542,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2601,(R Z7431 u111 111),Z2601,Z2601⟩,Z3500⟩,⟨⟨(R u68 Z1008 68),(R (R Z5642 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1859 68),(R Z6872 u104 104),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2754 53),(R Z7724 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u15 Z301 15),(R (R (R (R Z4833 u14 14) u32 32) u78 78) u96 96),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R Z1233 u96 96),Z6030,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2215,Z7071,Z2215,Z2215⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z554 4),(R (R Z5236 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1422,Z6310,Z1422,Z1422⟩,⟨Z2409,(R Z7259 u104 104),Z2409,Z2409⟩,(R u64 Z3266 64)⟩,⟨⟨(R u65 Z851 65),(R (R Z5512 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6622,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2667,(R Z7509 u111 111),Z2667,Z2667⟩,Z3583⟩,⟨⟨(R u117 Z1065 117),Z5685,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1919,Z6913,Z1919,Z1919⟩,⟨(R u117 Z2786 117),(R (R Z7784 u104 104) u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3885,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1118,Z5739,Z1118,Z1118⟩,⟨Z1983,Z6961,Z1983,Z1983⟩,⟨(R u117 Z2845 117),(R Z7846 u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4872 u14 14) u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1302,Z6110,Z1302,Z1302⟩,⟨Z2287,(R Z7142 u111 111),Z2287,Z2287⟩,(R u64 Z3057 64)⟩,⟨⟨Z644,Z5288,Z644,Z644⟩,⟨Z1476,Z6370,Z1476,Z1476⟩,⟨Z2467,(R Z7337 u104 104),Z2467,Z2467⟩,Z3355⟩,⟨⟨(R Z938 u3 3),(R (R Z5603 u32 32) u96 96),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1773,(R Z6702 u111 111),Z1773,Z1773⟩,⟨Z2718,Z7655,Z2718,Z2718⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4780 u14 14) u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1151,Z5824,Z1151,Z1151⟩,⟨Z2044,(R Z7003 u104 104),Z2044,Z2044⟩,(R Z2908 u104 104)⟩,⟨⟨(R u65 Z424 65),(R (R Z4892 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1339,Z6182,Z1339,Z1339⟩,⟨(R Z2344 u111 111),Z7184,(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u15 Z714 15),Z5356,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1531,(R Z6470 u104 104),Z1531,Z1531⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7374 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3460⟩,⟨⟨(R u4 Z978 4),(R (R Z5630 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1825 4),(R Z6803 u111 111),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2741 117),(R Z7682 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),(R (R Z4812 u14 14) u78 78),(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨Z1205,Z5982,Z1205,Z1205⟩,⟨(R u42 Z2147 42),(R Z7034 u111 111),(R u42 Z2147 42),(R u42 Z2147 42)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u15 Z512 15),(R (R Z5119 u32 32) u96 96),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1381,Z6242,Z1381,Z1381⟩,⟨Z2388,(R Z7232 u104 104),Z2388,Z2388⟩,Z3209⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5441 u32 32) u96 96),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u15 Z1569 15),Z6570,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2608,(R Z7455 u104 104),Z2608,Z2608⟩,Z3540⟩,⟨⟨(R u68 Z1015 68),(R (R Z5646 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1874 53),Z6889,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2758 53),Z7743,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3791⟩⟩,⟨⟨⟨Z317,(R (R (R (R Z4837 u14 14) u32 32) u78 78) u96 96),Z317,Z317⟩,⟨(R u57 Z1242 57),Z6042,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2230,(R Z7112 u104 104),Z2230,Z2230⟩,(R u121 Z2973 121)⟩,⟨⟨(R u4 Z561 4),(R (R Z5241 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1430,Z6322,Z1430,Z1430⟩,⟨Z2413,(R Z7275 u111 111),Z2413,Z2413⟩,(R u64 Z3272 64)⟩,⟨⟨(R Z885 u2 2),(R (R Z5518 u32 32) u96 96),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R u65 Z1692 65),Z6636,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2677,(R Z7528 u111 111),Z2677,Z2677⟩,Z3591⟩,⟨⟨Z1079,Z5700,Z1079,Z1079⟩,⟨Z1939,Z6920,Z1939,Z1939⟩,⟨Z2806,(R Z7800 u111 111),Z2806,Z2806⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z3891,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1124,Z5748,Z1124,Z1124⟩,⟨Z1998,(R Z6968 u111 111),Z1998,Z1998⟩,Z2857⟩,⟨⟨(R u68 Z366 68),(R (R Z4878 u14 14) u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1316,Z6126,Z1316,Z1316⟩,⟨(R Z2292 u106 106),(R (R Z7160 u104 104) u111 111),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3076⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z5314 u32 32) u96 96),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1485,(R Z6390 u111 111),Z1485,Z1485⟩,⟨(R u64 Z2471 64),Z7341,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3375⟩,⟨⟨Z954,(R (R Z5607 u32 32) u96 96),Z954,Z954⟩,⟨Z1796,(R Z6725 u104 104),Z1796,Z1796⟩,⟨(R u53 Z2726 53),(R Z7661 u104 104),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4788 u14 14) u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1160,Z5855,Z1160,Z1160⟩,⟨Z2055,(R Z7010 u104 104),Z2055,Z2055⟩,(R u57 Z2916 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z4896 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1347,Z6202,Z1347,Z1347⟩,⟨Z2348,Z7191,Z2348,Z2348⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u15 Z718 15),Z5399,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6497,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7386 u104 104),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3470⟩,⟨⟨(R u4 Z986 4),(R (R Z5634 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1833 4),Z6824,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2745 117),(R Z7691 u104 104),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3739⟩⟩,⟨⟨⟨Z264,(R (R Z4823 u14 14) u78 78),Z264,Z264⟩,⟨Z1212,Z5998,Z1212,Z1212⟩,⟨(R u42 Z2157 42),Z7042,(R u42 Z2157 42),(R u42 Z2157 42)⟩,(R u121 Z2944 121)⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R (R Z5123 u32 32) u96 96),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R Z1392 u123 123),(R Z6272 u104 104),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R (R Z2399 u78 78) u106 106),Z7236,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,(R u64 Z3221 64)⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z5463,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u15 Z1573 15),Z6594,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2635,(R Z7474 u104 104),Z2635,Z2635⟩,Z3547⟩,⟨⟨(R u53 Z1032 53),(R (R Z5650 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1903 117),Z6901,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2762 53),(R Z7751 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3805⟩⟩,⟨⟨⟨(R Z330 u67 67),(R (R Z4843 u14 14) u78 78),(R Z330 u67 67),(R Z330 u67 67)⟩,⟨(R u121 Z1270 121),Z6062,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z7122 u104 104),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z574 68),(R (R Z5245 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1442 u96 96),Z6330,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R u15 Z2417 15),(R Z7281 u104 104),(R u15 Z2417 15),(R u15 Z2417 15)⟩,(R u64 Z3281 64)⟩,⟨⟨Z901,(R (R Z5587 u32 32) u96 96),Z901,Z901⟩,⟨(R u65 Z1703 65),(R Z6654 u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2697,Z7574,Z2697,Z2697⟩,Z3596⟩,⟨⟨Z1090,Z5717,Z1090,Z1090⟩,⟨Z1949,Z6928,Z1949,Z1949⟩,⟨(R u53 Z2817 53),(R Z7812 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3877,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1105,Z5724,Z1105,Z1105⟩,⟨(R Z1972 u104 104),Z6936,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2822 53),(R Z7827 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4851 u14 14) u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1279 121),(R Z6078 u104 104),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2267,Z7129,Z2267,Z2267⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z586 68),Z5256,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1469,Z6350,Z1469,Z1469⟩,⟨Z2454,Z7298,Z2454,Z2454⟩,Z3331⟩,⟨⟨(R Z914 u66 66),(R (R Z5593 u32 32) u96 96),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1750,(R (R Z6662 u104 104) u111 111),Z1750,Z1750⟩,⟨Z2709,Z7601,Z2709,Z2709⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4760 u14 14) u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1129,Z5801,Z1129,Z1129⟩,⟨(R Z2026 u104 104),Z6978,(R Z2026 u104 104),(R Z2026 u104 104)⟩,Z2878⟩,⟨⟨Z387,(R (R Z4883 u14 14) u78 78),Z387,Z387⟩,⟨Z1329,(R Z6146 u104 104),Z1329,Z1329⟩,⟨Z2318,Z7177,Z2318,Z2318⟩,(R (R Z3099 u123 123) u128 128)⟩,⟨⟨(R u15 Z707 15),(R (R Z5346 u32 32) u96 96),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1498,Z6416,Z1498,Z1498⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z7353,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,Z3413⟩,⟨⟨(R Z966 u67 67),(R (R Z5621 u32 32) u96 96),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R Z1813 u67 67),Z6752,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u53 Z2732 53),(R Z7667 u104 104),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4796 u14 14) u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1177,Z5954,Z1177,Z1177⟩,⟨(R u57 Z2095 57),(R Z7019 u111 111),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2928 57)⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),(R (R Z4902 u14 14) u78 78),(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,⟨Z1368,Z6218,Z1368,Z1368⟩,⟨Z2356,Z7198,Z2356,Z2356⟩,Z3183⟩,⟨⟨(R u15 Z723 15),(R (R Z5432 u32 32) u96 96),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6526,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2582,Z7425,Z2582,Z2582⟩,Z3489⟩,⟨⟨(R u68 Z1002 68),(R (R Z5639 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1848 68),(R Z6853 u111 111),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),Z7707,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3776⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),(R (R (R (R Z4830 u14 14) u32 32) u78 78) u96 96),(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨(R Z1229 u96 96),Z6014,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2207,(R Z7062 u104 104),Z2207,Z2207⟩,(R u57 Z2950 57)⟩,⟨⟨Z546,(R (R Z5209 u32 32) u96 96),Z546,Z546⟩,⟨Z1418,Z6298,Z1418,Z1418⟩,⟨(R u15 Z2405 15),(R Z7251 u104 104),(R u15 Z2405 15),(R u15 Z2405 15)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R u65 Z843 65),Z5501,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6612,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R Z2661 u123 123),(R Z7480 u111 111),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3578⟩,⟨⟨(R u117 Z1059 117),Z5661,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1913 117),Z6908,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2783 117),(R Z7773 u111 111),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3882,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,Z5731,Z1114,Z1114⟩,⟨Z1977,Z6942,Z1977,Z1977⟩,⟨(R u117 Z2836 117),(R Z7838 u104 104),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4855 u14 14) u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1293,(R Z6090 u111 111),Z1293,Z1293⟩,⟨Z2276,(R Z7134 u111 111),Z2276,Z2276⟩,(R u57 Z3014 57)⟩,⟨⟨(R u68 Z592 68),Z5266,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1473,Z6364,Z1473,Z1473⟩,⟨(R u64 Z2462 64),(R Z7317 u111 111),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3351⟩,⟨⟨Z924,(R (R Z5597 u32 32) u96 96),Z924,Z924⟩,⟨(R (R Z1763 u66 66) u106 106),(R Z6678 u111 111),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨Z2715,(R Z7640 u111 111),Z2715,Z2715⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4767 u14 14) u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1137,Z5816,Z1137,Z1137⟩,⟨Z2033,(R Z6989 u111 111),Z2033,Z2033⟩,Z2898⟩,⟨⟨(R u65 Z418 65),(R (R Z4889 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1336,Z6170,Z1336,Z1336⟩,⟨Z2328,Z7181,Z2328,Z2328⟩,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u15 Z711 15),(R (R Z5350 u32 32) u96 96),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1507,Z6442,Z1507,Z1507⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),(R Z7364 u104 104),(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,Z3427⟩,⟨⟨Z970,(R (R Z5625 u32 32) u96 96),Z970,Z970⟩,⟨(R Z1817 u67 67),(R Z6776 u111 111),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u117 Z2738 117),(R Z7674 u104 104),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R (R (R Z4800 u14 14) u32 32) u78 78) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1182,Z5966,Z1182,Z1182⟩,⟨(R u121 Z2126 121),(R Z7025 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2933 121)⟩,⟨⟨Z493,(R (R Z5102 u32 32) u96 96),Z493,Z493⟩,⟨Z1373,Z6234,Z1373,Z1373⟩,⟨Z2376,Z7228,Z2376,Z2376⟩,(R Z3206 u128 128)⟩,⟨⟨(R u15 Z728 15),(R (R Z5438 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1566,(R Z6546 u104 104),Z1566,Z1566⟩,⟨Z2602,Z7432,Z2602,Z2602⟩,Z3505⟩,⟨⟨(R u68 Z1010 68),(R (R Z5643 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1860 68),(R Z6875 u111 111),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2755 53),(R Z7730 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3786⟩⟩,⟨⟨⟨(R Z304 u3 3),(R (R (R (R Z4834 u14 14) u32 32) u78 78) u96 96),(R Z304 u3 3),(R Z304 u3 3)⟩,⟨(R Z1234 u96 96),Z6034,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2217,(R Z7089 u104 104),Z2217,Z2217⟩,(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨(R u4 Z555 4),(R (R Z5238 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1423,Z6314,Z1423,Z1423⟩,⟨(R u15 Z2410 15),(R Z7262 u111 111),(R u15 Z2410 15),(R u15 Z2410 15)⟩,(R u64 Z3267 64)⟩,⟨⟨Z859,(R (R Z5514 u32 32) u96 96),Z859,Z859⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z6630 u104 104),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2668,(R Z7516 u104 104),Z2668,Z2668⟩,Z3585⟩,⟨⟨(R u117 Z1067 117),Z5691,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1924,(R Z6914 u111 111),Z1924,Z1924⟩,⟨(R u117 Z2787 117),(R Z7788 u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3886,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1119,Z5741,Z1119,Z1119⟩,⟨Z1984,Z6963,Z1984,Z1984⟩,⟨(R u117 Z2846 117),(R Z7849 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4874 u14 14) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1305,Z6114,Z1305,Z1305⟩,⟨(R Z2289 u106 106),(R Z7152 u104 104),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u64 Z3069 64)⟩,⟨⟨Z645,Z5294,Z645,Z645⟩,⟨Z1478,Z6374,Z1478,Z1478⟩,⟨(R u64 Z2468 64),Z7338,(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3357⟩,⟨⟨(R Z940 u3 3),(R (R Z5604 u32 32) u96 96),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1779,Z6713,Z1779,Z1779⟩,⟨(R u53 Z2721 53),Z7656,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4784 u14 14) u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1154,Z5827,Z1154,Z1154⟩,⟨Z2052,Z7005,Z2052,Z2052⟩,(R (R Z2909 u104 104) u128 128)⟩,⟨⟨(R u65 Z427 65),(R (R Z4893 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1340,Z6190,Z1340,Z1340⟩,⟨(R Z2345 u111 111),(R Z7185 u111 111),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u15 Z715 15),Z5366,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1533,Z6474,Z1533,Z1533⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7380 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3462⟩,⟨⟨(R u4 Z980 4),(R (R Z5631 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1827 4),Z6821,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2742 117),Z7683,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),(R (R (R (R Z4813 u14 14) u32 32) u78 78) u96 96),(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨(R Z1207 u32 32),Z5986,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u42 Z2149 42),Z7037,(R u42 Z2149 42),(R u42 Z2149 42)⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z517 u3 3),(R (R Z5120 u32 32) u96 96),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R Z1389 u123 123),Z6262,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R Z2395 u106 106),Z7233,(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3211⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z5442 u32 32) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u15 Z1570 15),(R Z6578 u104 104),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2611,Z7456,Z2611,Z2611⟩,Z3542⟩,⟨⟨(R u68 Z1016 68),(R (R Z5647 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1879 53),Z6893,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2759 53),Z7744,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3792⟩⟩,⟨⟨⟨Z323,(R (R Z4838 u14 14) u78 78),Z323,Z323⟩,⟨(R u57 Z1248 57),Z6044,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z7115 u111 111),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u4 Z563 4),(R (R Z5242 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1435,Z6324,Z1435,Z1435⟩,⟨(R u15 Z2414 15),(R Z7278 u104 104),(R u15 Z2414 15),(R u15 Z2414 15)⟩,(R u64 Z3275 64)⟩,⟨⟨(R Z888 u2 2),(R (R Z5519 u32 32) u96 96),(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R u65 Z1694 65),(R Z6642 u111 111),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2692,Z7529,Z2692,Z2692⟩,Z3593⟩,⟨⟨Z1081,Z5702,Z1081,Z1081⟩,⟨Z1942,Z6923,Z1942,Z1942⟩,⟨(R u53 Z2808 53),(R (R Z7805 u104 104) u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u4 Z155 4),(R (R (R (R Z4755 u14 14) u32 32) u78 78) u96 96),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1125,Z5752,Z1125,Z1125⟩,⟨Z2001,Z6973,Z2001,Z2001⟩,Z2859⟩,⟨⟨(R u68 Z371 68),(R (R Z4879 u14 14) u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1319,Z6130,Z1319,Z1319⟩,⟨(R Z2294 u106 106),(R Z7161 u104 104),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3092⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z5324,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1487,Z6394,Z1487,Z1487⟩,⟨Z2472,Z7345,Z2472,Z2472⟩,Z3380⟩,⟨⟨Z956,(R (R Z5617 u32 32) u96 96),Z956,Z956⟩,⟨Z1797,Z6726,Z1797,Z1797⟩,⟨(R u53 Z2727 53),Z7662,(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4790 u14 14) u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1161,Z5858,Z1161,Z1161⟩,⟨Z2056,Z7011,Z2056,Z2056⟩,(R u57 Z2920 57)⟩,⟨⟨Z436,(R (R Z4897 u14 14) u78 78),Z436,Z436⟩,⟨Z1349,Z6206,Z1349,Z1349⟩,⟨(R u42 Z2349 42),Z7192,(R u42 Z2349 42),(R u42 Z2349 42)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u15 Z719 15),(R (R Z5418 u32 32) u96 96),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1548 u96 96),Z6502,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7389 u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3471⟩,⟨⟨(R u4 Z987 4),(R (R Z5635 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1834 4),Z6825,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2747 117),(R Z7694 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3741⟩⟩,⟨⟨⟨Z270,(R (R Z4825 u14 14) u78 78),Z270,Z270⟩,⟨Z1215,Z6002,Z1215,Z1215⟩,⟨Z2189,(R Z7047 u104 104),Z2189,Z2189⟩,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R Z5124 u32 32) u96 96),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R Z1393 u123 123),Z6274,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R Z2400 u78 78) u106 106),Z7238,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3237⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5476,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1590,Z6602,Z1590,Z1590⟩,⟨Z2639,(R Z7475 u104 104),Z2639,Z2639⟩,Z3550⟩,⟨⟨(R u53 Z1038 53),(R (R Z5651 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1905 117),Z6902,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2763 53),(R (R Z7756 u104 104) u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3806⟩⟩,⟨⟨⟨(R (R Z332 u67 67) u79 79),(R (R Z4845 u14 14) u78 78),(R (R Z332 u67 67) u79 79),(R (R Z332 u67 67) u79 79)⟩,⟨(R u121 Z1271 121),Z6064,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2241 u111 111) u123 123),Z7123,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u68 Z577 68),(R (R Z5246 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1443 u96 96),Z6334,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2418,(R Z7284 u111 111),Z2418,Z2418⟩,(R u64 Z3285 64)⟩,⟨⟨Z905,(R (R Z5589 u32 32) u96 96),Z905,Z905⟩,⟨Z1706,(R Z6656 u104 104),Z1706,Z1706⟩,⟨Z2699,(R Z7575 u111 111),Z2699,Z2699⟩,Z3613⟩,⟨⟨Z1093,Z5718,Z1093,Z1093⟩,⟨Z1959,(R Z6929 u111 111),Z1959,Z1959⟩,⟨(R u53 Z2818 53),Z7813,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25028 ok25028)
