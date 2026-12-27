import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s32247 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342663) (lf 7969849220534656024624) (lf 155653)) (node (lf 12013854883) (lf 1144013269854748702) (lf 12013854883) (lf 12013854883)) (node (lf 34638307647519) (lf 9298113888429124780108) (lf 34638307647519) (lf 34638307647519)) (node (lf 130307766132901) (lf 693631313797922828) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1646761) (lf 3506559) (lf 1646761) (lf 1646761)) (node (lf 11611234443) (lf 117659287601196) (lf 11611234443) (lf 11611234443)) (node (lf 13490512069) (lf 9298167939321234718810) (lf 13490512069) (lf 13490512069)) (node (lf 7584194637) (lf 6936768483318561112078) (lf 7584194637) (lf 7584194637))) (node (node (lf 1543675923) (lf 17046683655) (lf 1543675923) (lf 1543675923)) (node (lf 97318524526737) (lf 139650057355316) (lf 97318524526737) (lf 97318524526737)) (node (lf 14698569923) (lf 1022401787874983958) (lf 14698569923) (lf 14698569923)) (node (lf 8121131097) (lf 5903651740395191353366) (lf 8121131097) (lf 8121131097))) (node (node (lf 50029859676187) (lf 14630469660) (lf 50029859676187) (lf 50029859676187)) (node (lf 66524279136309) (lf 13691125836) (lf 66524279136309) (lf 66524279136309)) (node (lf 14698569883) (lf 1022424879364341808) (lf 14698569883) (lf 14698569883)) (node (lf 3277077) (lf 972862187813601306) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1138823) (lf 3490135) (lf 7969876248729490063420) (lf 1138823)) (node (lf 1368103) (lf 14630469662) (lf 1368103) (lf 1368103)) (node (lf 14161584323) (lf 9298185946023162839116) (lf 14161584323) (lf 14161584323)) (node (lf 1071984270166999238) (lf 7010555458514021908492) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1155085) (lf 117656804573212) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 7822347323339725979692) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698504387) (lf 1144052852273938544) (lf 14698504387) (lf 14698504387)) (node (lf 7449927727) (lf 5903633724897170210836) (lf 7449927727) (lf 7449927727))) (node (node (lf 46732801187861) (lf 119855828041818) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388643) (lf 117659958689846) (lf 12282388643) (lf 12282388643)) (node (lf 117112082825364) (lf 1130491477735243802) (lf 117112082825364) (lf 117112082825364)) (node (lf 2089211) (lf 8560009908611962896406) (lf 2089211) (lf 2089211))) (node (node (lf 15944730714125) (lf 1135019264605519900) (lf 15944730714125) (lf 15944730714125)) (node (lf 1116994424628641944) (lf 138552693194836) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 8389402701) (lf 1022435875286089788) (lf 8389402701) (lf 8389402701)) (node (lf 3277089) (lf 8560081971703559094304) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1351813) (lf 3424613) (lf 1351813) (lf 1351813)) (node (lf 8486322024707362447494) (lf 113257214492702) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 125908377247941) (lf 1008919573745631310) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835915945) (lf 1044912086343876620) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 43433863667727) (lf 12080685108) (lf 43433863667727) (lf 43433863667727)) (node (lf 8707709976289488437388) (lf 8264979110216524578862) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695823) (lf 1022435872064864268) (lf 1695823) (lf 1695823)) (node (lf 111225344864161882050265136) (lf 6789122476433113088020) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 84023517438318590189256710) (lf 117653515780124) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103916265447589) (lf 117660227125306) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430036119) (lf 1022413883174158368) (lf 14430036119) (lf 14430036119)) (node (lf 8523849841) (lf 8560136009401529499670) (lf 8523849841) (lf 8523849841))) (node (node (lf 18144022454295) (lf 117655261069340) (lf 18144022454295) (lf 18144022454295)) (node (lf 9224227824150620029082) (lf 15033303136) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114521807) (lf 5682236762817187397644) (lf 17114521807) (lf 17114521807)) (node (lf 3522863) (lf 7305793446681575456800) (lf 3522863) (lf 3522863)))) (node (node (node (lf 598041) (lf 3482023) (lf 598041) (lf 598041)) (node (lf 15637749927) (lf 138546787516446) (lf 15637749927) (lf 15637749927)) (node (lf 7896134315035445444742) (lf 9150621005030519259220) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941731) (lf 5903651735997144842254) (lf 1941731) (lf 1941731))) (node (node (lf 3288473615) (lf 14362386518) (lf 3288473615) (lf 3288473615)) (node (lf 105015105904807) (lf 981880383795314734) (lf 105015105904807) (lf 105015105904807)) (node (lf 62128917192781) (lf 1022435872199081998) (lf 62128917192781) (lf 62128917192781)) (node (lf 137454121795762) (lf 7969786154746709934100) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 5972893717) (lf 12080021532) (lf 5972893717) (lf 5972893717)) (node (lf 93696104730988573316399126) (lf 981886980865081402) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136904298930389) (lf 124805576261668) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227913) (lf 720660608143589402) (lf 3227913) (lf 3227913))) (node (node (lf 53328528777241) (lf 1135033558256893980) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100906021045) (lf 138555109113976) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510223393) (lf 7305577262904345001996) (lf 6510223393) (lf 6510223393)) (node (lf 3359035) (lf 6789194543922755797030) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155655) (lf 3440975) (lf 8560172052492199690288) (lf 155655)) (node (lf 88253503491431971867082756) (lf 927841584031383582) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015911309487) (lf 8412697194487219961932) (lf 105015911309487) (lf 105015911309487)) (node (lf 1062977070778040484) (lf 6789122472035066576908) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1812062219) (lf 125353386082309) (lf 1812062219) (lf 1812062219)) (node (lf 12550758563) (lf 11543642156) (lf 12550758563) (lf 12550758563)) (node (lf 15638012101) (lf 9298276025712291807322) (lf 15638012101) (lf 15638012101)) (node (lf 16980484325) (lf 8560081961807954444302) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812127763) (lf 1026932874152804428) (lf 1812127763) (lf 1812127763)) (node (lf 97318457409680) (lf 9371864822732938641460) (lf 97318457409680) (lf 97318457409680)) (node (lf 5973385285) (lf 792716006044074006) (lf 5973385285) (lf 5973385285)) (node (lf 66527500640313) (lf 7231817313704694988822) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 120409073868947) (lf 917532) (lf 120409073868947) (lf 120409073868947)) (node (lf 11511308765289750265880) (lf 117661569302606) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510305357) (lf 1044959919931719728) (lf 6510305357) (lf 6510305357)) (node (lf 3211543) (lf 6936714450018637217824) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335435) (lf 3277145) (lf 1044939574134571070) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 16912449566) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8338874188302428700867) (lf 9298194953222417596492) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1908841) (lf 7969786150348663422988) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017446539126980612) (lf 136348368306204) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 9298122878036193493036) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436448837) (lf 1022399588180606988) (lf 5436448837) (lf 5436448837)) (node (lf 17114718439) (lf 7010438369321756573716) (lf 17114718439) (lf 17114718439))) (node (node (lf 83418980840616371656237060) (lf 123154228707424) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1482805) (lf 136351656640566) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 1022418280818081818) (lf 48934106488855) (lf 48934106488855)) (node (lf 1024117) (lf 747680006884605974) (lf 1024117) (lf 1024117))) (node (node (lf 1946378253) (lf 1035941170838618140) (lf 1946378253) (lf 1946378253)) (node (lf 94905178124558541550665754) (lf 14362214486) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5704884253) (lf 1044959920871243838) (lf 5704884253) (lf 5704884253)) (node (lf 3260709) (lf 7969822190140798730272) (lf 3260709) (lf 3260709)))) (node (node (node (lf 188423) (lf 3424615) (lf 188423) (lf 188423)) (node (lf 3288670247) (lf 116555749425182) (lf 3288670247) (lf 3288670247)) (node (lf 8412670172895966150788) (lf 9150548947436481200212) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1117020816129425576) (lf 6493920524759159963662) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 81605370723245044590043142) (lf 1008905281503756340) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 34637770711055) (lf 119858445107246) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322920481182758518798) (lf 1022399588314824718) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 958515) (lf 7305631310497920057364) (lf 958515) (lf 958515))) (node (node (lf 819738705199775878) (lf 136347495153692) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 846777897163571364) (lf 12483166266) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 66526963769431) (lf 1022424878290599968) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523751521) (lf 8560145016600784257046) (lf 8523751521) (lf 8523751521))) (node (node (lf 34636831121431) (lf 119854284357660) (lf 34636831121431) (lf 34636831121431)) (node (lf 1548349) (lf 126459138850916) (lf 1548349) (lf 1548349)) (node (lf 139653010866382) (lf 7010402336126691033100) (lf 139653010866382) (lf 139653010866382)) (node (lf 3309873) (lf 972865486348484640) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1253511) (lf 3506547) (lf 1253511) (lf 1253511)) (node (lf 12416589993) (lf 95669054717996) (lf 12416589993) (lf 12416589993)) (node (lf 8486466157489704943750) (lf 9298276022413756923988) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958115) (lf 7231817309306648477710) (lf 1958115) (lf 1958115))) (node (node (lf 5435957261) (lf 15033171975) (lf 5435957261) (lf 5435957261)) (node (lf 8781442908838841073806) (lf 1144009971320356910) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 101553901350691461164236816) (lf 1022405086275698708) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8389566517) (lf 7969822183543728963604) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893333) (lf 837769590141796380) (lf 10268893333) (lf 10268893333)) (node (lf 105015777091735) (lf 1008908578629353530) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930377) (lf 1022420480646676518) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195149) (lf 7010555466210603302938) (lf 3195149) (lf 3195149))) (node (node (lf 10625756950164884652048) (lf 1135043453861691420) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1135011022429913260) (lf 8043708269816829296716) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 827491) (lf 5682272791614206427148) (lf 827491) (lf 827491)) (node (lf 3506491) (lf 8560118003799113007142) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548875) (lf 3178833) (lf 8560136028093227171896) (lf 548875)) (node (lf 99517413531813) (lf 1035927976698888222) (lf 99517413531813) (lf 99517413531813)) (node (lf 105015844192430) (lf 8412724216084984234060) (lf 105015844192430) (lf 105015844192430)) (node (lf 1892455) (lf 7305631306099873546252) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 94566925828124) (lf 11476770955) (lf 11476770955)) (node (lf 26941055082509) (lf 7600977387255553949740) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107553867) (lf 1035951067114553440) (lf 6107553867) (lf 6107553867)) (node (lf 16980484269) (lf 8560136005003482988558) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161191059) (lf 1117004866700378188) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 1008905280094470196) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 1022424877619511318) (lf 64327135043605) (lf 64327135043605)) (node (lf 16711876792) (lf 6493974572352735019030) (lf 16711876792) (lf 16711876792))) (node (node (lf 119859250946194) (lf 927853678659469340) (lf 119859250946194) (lf 119859250946194)) (node (lf 136901614297257) (lf 136353267253326) (lf 136901614297257) (lf 136901614297257)) (node (lf 8389353557) (lf 1022425979412856888) (lf 8389353557) (lf 8389353557)) (node (lf 3408159) (lf 7010510433512864399392) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597603) (lf 3391835) (lf 8560262135479863541828) (lf 1597603)) (node (lf 127004935774371) (lf 981896874993221662) (lf 127004935774371) (lf 127004935774371)) (node (lf 55531042086981) (lf 9298276018015710412876) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273498665) (lf 7010609501709550452748) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 112711552868493) (lf 1105950) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460010125) (lf 1008900882047959084) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 1022408384273760268) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718383) (lf 6493947549655459119124) (lf 17114718383) (lf 17114718383))) (node (node (lf 810731505810817156) (lf 1135033558995271782) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538661720085) (lf 7822338321638029361206) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104419007622332438) (lf 1130507970409906202) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 139105000063164) (lf 792716003158392854) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 2214830101) (lf 1008922871206674460) (lf 2214830101) (lf 2214830101)) (node (lf 105016045559987) (lf 123159932829786) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101288655) (lf 1044959921273897028) (lf 15101288655) (lf 15101288655)) (node (lf 3309863) (lf 846764696245076000) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1237127) (lf 3211625) (lf 1237127) (lf 1237127)) (node (lf 3825541157) (lf 1135026961187029022) (lf 3825541157) (lf 3825541157)) (node (lf 47834057990211) (lf 8486511196778003169364) (lf 47834057990211) (lf 47834057990211)) (node (lf 1117020815994978472) (lf 6124994650483552600078) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 783705509597364358) (lf 12214902838) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 105015240155307) (lf 136351119769646) (lf 105015240155307) (lf 105015240155307)) (node (lf 16040714439) (lf 1022407284896333838) (lf 16040714439) (lf 16040714439)) (node (lf 811059) (lf 6493992585651732906004) (lf 811059) (lf 811059))) (node (node (lf 963870385950048390) (lf 918828887084204060) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 846777897163456660) (lf 7600977394952135344186) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 103972048137830297449857048) (lf 1044959918857977888) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8121098337) (lf 972859988790345750) (lf 8121098337) (lf 8121098337))) (node (node (lf 34636696870927) (lf 123152819290140) (lf 34636696870927) (lf 34636696870927)) (node (lf 33539064438813) (lf 139653278580836) (lf 33539064438813) (lf 33539064438813)) (node (lf 794713) (lf 5682263784414951669772) (lf 794713) (lf 794713)) (node (lf 3424567) (lf 7231916400593078714404) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1253509) (lf 3187075) (lf 1253509) (lf 1253509)) (node (lf 3154485291) (lf 7527091331768779194412) (lf 3154485291) (lf 3154485291)) (node (lf 5973286983) (lf 9298140915524447191126) (lf 5973286983) (lf 5973286983)) (node (lf 1859755) (lf 6789122473134578204686) (lf 1859755) (lf 1859755))) (node (node (lf 9731956877) (lf 15436144742) (lf 9731956877) (lf 9731956877)) (node (lf 1450033) (lf 112162266251316) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 1022418280415428628) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 846758099175309332) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805780629) (lf 12482723868) (lf 10805780629) (lf 10805780629)) (node (lf 855785096552530086) (lf 1144016568390123578) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 9150593986187843240088) (lf 124805710479398) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3162383) (lf 828746999200677914) (lf 3162383) (lf 3162383))) (node (node (lf 123156108083344) (lf 1008900880973791262) (lf 123156108083344) (lf 123156108083344)) (node (lf 138551150149804) (lf 9298086866831360507980) (lf 138551150149804) (lf 138551150149804)) (node (lf 1859779) (lf 7010438364923710062604) (lf 1859779) (lf 1859779)) (node (lf 3178821) (lf 7969822198936891752496) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293521) (lf 1044936275599687736) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 1135009369000722462) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1597507) (lf 9371954907919625748556) (lf 1597507) (lf 1597507)) (node (lf 108203214782563297027211302) (lf 6493992581253686394892) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13624270987) (lf 1105948) (lf 13624270987) (lf 13624270987)) (node (lf 90673421238059478307651596) (lf 8265060173910305767468) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698520779) (lf 9372081021903331885156) (lf 14698520779) (lf 14698520779)) (node (lf 8523751535) (lf 8560145012202737745934) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013756563) (lf 1026937272199315540) (lf 12013756563) (lf 12013756563)) (node (lf 12550840499) (lf 102266795671606) (lf 12550840499) (lf 12550840499)) (node (lf 119311307415701) (lf 972859989528608790) (lf 119311307415701) (lf 119311307415701)) (node (lf 1040507) (lf 7231844335302459260950) (lf 1040507) (lf 1040507))) (node (node (lf 18143888236565) (lf 1026932871938015260) (lf 18143888236565) (lf 18143888236565)) (node (lf 833265998702641304) (lf 119860995244116) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8389353501) (lf 1022421581634715708) (lf 8389353501) (lf 8389353501)) (node (lf 3522847) (lf 7010555469509138186272) (lf 3522847) (lf 3522847)))) (node (node (node (lf 303109) (lf 3539291) (lf 303109) (lf 303109)) (node (lf 127005875364007) (lf 1135019264605519902) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115943860034904068) (lf 9150548944137946316878) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500738633) (lf 882782498147827724) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 918828891447050372) (lf 1008900883457245228) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707709976289488486564) (lf 98967723868206) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062962225558880396) (lf 1022421578413490188) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584161873) (lf 693635711844433940) (lf 7584161873) (lf 7584161873))) (node (node (lf 954862087250813060) (lf 245788) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101716973740181) (lf 9372080996614564446262) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564384919) (lf 1022435873004388378) (lf 14564384919) (lf 14564384919)) (node (lf 14093884496544902529086) (lf 7969822184643240591382) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 33537050976269) (lf 1117009263874179100) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399583387) (lf 138553095848026) (lf 103916399583387) (lf 103916399583387)) (node (lf 17114603727) (lf 124809065988176) (lf 17114603727) (lf 17114603727)) (node (lf 3522861) (lf 7305766425083811184672) (lf 3522861) (lf 3522861)))) (node (node (node (lf 204817) (lf 3539307) (lf 204817) (lf 204817)) (node (lf 7046897705) (lf 1035953265466703902) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821732469624815622) (lf 8486529211176512684116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811051) (lf 7231799294908138962958) (lf 811051) (lf 811051))) (node (node (lf 927837190347636870) (lf 13825515598) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 131403519221927) (lf 8265060175009817395246) (lf 131403519221927) (lf 131403519221927)) (node (lf 53331750412365) (lf 1022420479036063758) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056403) (lf 6789194534027151147028) (lf 2056403) (lf 2056403))) (node (node (lf 3825410071) (lf 11677319196) (lf 3825410071) (lf 3825410071)) (node (lf 31339772698647) (lf 9371864826031473524794) (lf 31339772698647) (lf 31339772698647)) (node (lf 136904298930391) (lf 1022420480512458788) (lf 136904298930391) (lf 136904298930391)) (node (lf 3547567) (lf 6936696432321592819738) (lf 3547567) (lf 3547567))) (node (node (lf 10551816850933027094542) (lf 125351842578460) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 68723570810925) (lf 139653412798566) (lf 68723570810925) (lf 68723570810925)) (node (lf 794657) (lf 6789068428839538032652) (lf 794657) (lf 794657)) (node (lf 3227961) (lf 8560118002699601379364) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1384593) (lf 3383707) (lf 1384593) (lf 1384593)) (node (lf 3959775243) (lf 8264979109117012951084) (lf 3959775243) (lf 3959775243)) (node (lf 7047028805) (lf 1135024762163953750) (lf 7047028805) (lf 7047028805)) (node (lf 9224444023323630321834) (lf 7305631307199385174030) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879456909) (lf 16912523388) (lf 11879456909) (lf 11879456909)) (node (lf 11216124826914795126800) (lf 125356405981236) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916691) (lf 1022425976996937748) (lf 14295916691) (lf 14295916691)) (node (lf 7986798679) (lf 8560172037099036901396) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563942553) (lf 13690830876) (lf 14563942553) (lf 14563942553)) (node (lf 855784546461073558) (lf 117661435084876) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1794139) (lf 846773493613166640) (lf 1794139) (lf 1794139)) (node (lf 3326223) (lf 855768596964950042) (lf 3326223) (lf 3326223))) (node (node (lf 123156108083344) (lf 95665028186142) (lf 123156108083344) (lf 123156108083344)) (node (lf 69823216705591) (lf 8412670172889455689804) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678076773038304280644) (lf 6493947545257412608012) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3342661) (lf 7305757426680649449520) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 7305793455477668479024) (lf 286725)) (node (lf 8338730055520019054755) (lf 837769590141796382) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 69823216672815) (lf 963882477960216652) (lf 69823216672815) (lf 69823216672815)) (node (lf 128108474179749) (lf 7969687071156861091852) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7379454317793767374980) (lf 3539327) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11745452195) (lf 119858310889516) (lf 11745452195) (lf 11745452195)) (node (lf 14564270279) (lf 1035947768579670106) (lf 14564270279) (lf 14564270279)) (node (lf 7584194605) (lf 7010555459613533536270) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812111379) (lf 17046757502) (lf 1812111379) (lf 1812111379)) (node (lf 797232803100295312) (lf 7600977391653600460852) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698569875) (lf 1022405086409916438) (lf 14698569875) (lf 14698569875)) (node (lf 8121032793) (lf 6493947550754970746902) (lf 8121032793) (lf 8121032793))) (node (node (lf 50031738724379) (lf 15033171996) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524279119913) (lf 136353133035596) (lf 66524279119913) (lf 66524279119913)) (node (lf 14698504347) (lf 1022425978875985968) (lf 14698504347) (lf 14698504347)) (node (lf 3293461) (lf 1044919782925271066) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1204359) (lf 3178841) (lf 8560181066288524214332) (lf 1204359)) (node (lf 30239724216359) (lf 15033171998) (lf 30239724216359) (lf 30239724216359)) (node (lf 13624729795) (lf 9371972922318135263308) (lf 13624729795) (lf 13624729795)) (node (lf 1071984270166999206) (lf 7231916387398939181068) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 42334217805837) (lf 125353251864604) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460059277) (lf 9298086849239174463532) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698504331) (lf 15234719824) (lf 14698504331) (lf 14698504331)) (node (lf 8523735119) (lf 6493929535256949604372) (lf 8523735119) (lf 8523735119))) (node (node (lf 83417800140907063963435012) (lf 1026943869269082208) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388627) (lf 119858981978166) (lf 12282388627) (lf 12282388627)) (node (lf 118761551593620) (lf 1022407285701640218) (lf 118761551593620) (lf 118761551593620)) (node (lf 2056411) (lf 7010501420816051503126) (lf 2056411) (lf 2056411))) (node (node (lf 33537051025429) (lf 1144026463994478620) (lf 33537051025429) (lf 33537051025429)) (node (lf 1116994424494424216) (lf 139652204838996) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 6510190621) (lf 1044959920737026108) (lf 6510190621) (lf 6510190621)) (node (lf 3326241) (lf 6936804522011184791584) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1613957) (lf 3457381) (lf 1613957) (lf 1613957)) (node (lf 8486322024707295297670) (lf 1117005965339246622) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7822338331541218279556) (lf 1135020364117442638) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136904835899593) (lf 5534689832924518449166) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 81604190059559036492267526) (lf 918833288956182580) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1433647) (lf 112161863598126) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 1044959917515800588) (lf 44535523106831) (lf 44535523106831)) (node (lf 974965) (lf 6936696429023057936404) (lf 974965) (lf 974965))) (node (node (lf 84023517546404981246148614) (lf 119852807471132) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447573) (lf 119859250413626) (lf 103916265447573) (lf 103916265447573)) (node (lf 972895731106496662) (lf 1022418281220735008) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8523849825) (lf 7305766419586253045782) (lf 8523849825) (lf 8523849825))) (node (node (lf 18144022454287) (lf 1135024762163740700) (lf 18144022454287) (lf 18144022454287)) (node (lf 9224227824150619963546) (lf 136354475212896) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123159933796558) (lf 5903597691702104670220) (lf 123159933796558) (lf 123159933796558)) (node (lf 3178801) (lf 882793493264105504) (lf 3178801) (lf 3178801)))) (node (node (node (lf 598057) (lf 3359091) (lf 598057) (lf 598057)) (node (lf 11879653541) (lf 139646433361950) (lf 11879653541) (lf 11879653541)) (node (lf 8486430125394151096454) (lf 1117009263874408532) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056429) (lf 6493947546356924235790) (lf 2056429) (lf 2056429))) (node (node (lf 5435957263) (lf 14362402902) (lf 5435957263) (lf 5435957263)) (node (lf 105015105872015) (lf 1008901981559586862) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843418129) (lf 1044959917650018318) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121131109) (lf 8560081965106489327636) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825475609) (lf 918833285130780700) (lf 3825475609) (lf 3825475609)) (node (lf 105015777091763) (lf 9150566947541339553850) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709622493337) (lf 1022435873675477028) (lf 123709622493337) (lf 123709622493337)) (node (lf 3260681) (lf 7969714100451206758426) (lf 3260681) (lf 3260681))) (node (node (lf 10625473221738958618640) (lf 136347495825436) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 139100906021037) (lf 139654620758136) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101272225) (lf 666609716033650700) (lf 15101272225) (lf 15101272225)) (node (lf 3391803) (lf 6936768496512700645414) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548871) (lf 3457359) (lf 891809488611885104) (lf 548871)) (node (lf 88255274414891845003001860) (lf 963870381587218462) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200551866551) (lf 981896876469731404) (lf 140200551866551) (lf 140200551866551)) (node (lf 8707908163813707907236) (lf 6936696424625011425292) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 5033287691) (lf 126452897726469) (lf 5033287691) (lf 5033287691)) (node (lf 12550758539) (lf 136350985551916) (lf 12550758539) (lf 12550758539)) (node (lf 15638143177) (lf 9372063002007264231514) (lf 15638143177) (lf 15638143177)) (node (lf 15906676941) (lf 8560117990604973473806) (lf 15906676941) (lf 15906676941))) (node (node (lf 10134659219) (lf 1026932874287022156) (lf 10134659219) (lf 10134659219)) (node (lf 97318457376912) (lf 8265069185507607035956) (lf 97318457376912) (lf 97318457376912)) (node (lf 5973385237) (lf 1022420479572934678) (lf 5973385237) (lf 5973385237)) (node (lf 136904835801273) (lf 7305604289999667413014) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 120409073868939) (lf 16643981340) (lf 120409073868939) (lf 120409073868939)) (node (lf 11511308765289616048152) (lf 119860592590926) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8389402715) (lf 1022420481854636088) (lf 8389402715) (lf 8389402715)) (node (lf 3227927) (lf 7010501426313609642016) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597579) (lf 3293529) (lf 891820483728162884) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 17046683678) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 1117004865827897420) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 8560081960708442816524) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81000834017453136398098436) (lf 136347495137287) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 103915728511117) (lf 9150566939844758159404) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388872717) (lf 1022401787203895308) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 675621313334919188) (lf 16040911055) (lf 16040911055))) (node (node (lf 117108257235091) (lf 1035953267681312868) (lf 117108257235091) (lf 117108257235091)) (node (lf 33538930286629) (lf 138550679928886) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104419557713788998) (lf 1022420479841370138) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1024109) (lf 6936768487716607623190) (lf 1024109) (lf 1024109))) (node (node (lf 4093878299) (lf 113257214492700) (lf 4093878299) (lf 4093878299)) (node (lf 94905178124558541550600218) (lf 136353804124246) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389304349) (lf 1022425980218163268) (lf 8389304349) (lf 8389304349)) (node (lf 3309861) (lf 7010609512704666730528) (lf 3309861) (lf 3309861)))) (node (node (node (lf 319495) (lf 3457383) (lf 319495) (lf 319495)) (node (lf 3825541159) (lf 1008926169741606942) (lf 3825541159) (lf 3825541159)) (node (lf 8412670172896167501956) (lf 8265123246295321624660) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1049465172316979368) (lf 7010429358823966933006) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 113809185431691) (lf 1026919680013271092) (lf 113809185431691) (lf 113809185431691)) (node (lf 91277957943850287122169894) (lf 123156980039726) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322920480632667160590) (lf 675618017685717006) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 974947) (lf 720657309608706068) (lf 974947) (lf 974947))) (node (node (lf 963853893275631750) (lf 138546786844700) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 846777897163571348) (lf 136351925076026) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 103971162662587912732344344) (lf 1022425977802244128) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8389599345) (lf 882787995705966614) (lf 8389599345) (lf 8389599345))) (node (node (lf 34636831121423) (lf 1117012562409111580) (lf 34636831121423) (lf 34636831121423)) (node (lf 33539064504365) (lf 15301738596) (lf 33539064504365) (lf 33539064504365)) (node (lf 139652608213198) (lf 7231763265011608305676) (lf 139652608213198) (lf 139652608213198)) (node (lf 3473717) (lf 1044923081460154400) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1384583) (lf 3539315) (lf 1384583) (lf 1384583)) (node (lf 15637815465) (lf 7527055302971760164908) (lf 15637815465) (lf 15637815465)) (node (lf 1646665) (lf 8265123247394833252438) (lf 1646665) (lf 1646665)) (node (lf 1958091) (lf 7305604285601620901902) (lf 1958091) (lf 1958091))) (node (node (lf 3288604689) (lf 15033491552) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651726) (lf 7822239241346715402292) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728595) (lf 1022407285298987028) (lf 1728595) (lf 1728595)) (node (lf 7852564565) (lf 8560117993903508357140) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805780631) (lf 12214255644) (lf 10805780631) (lf 10805780631)) (node (lf 101717107859607) (lf 9298167921729048674362) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930329) (lf 1022421580158320678) (lf 136904298930329) (lf 136904298930329)) (node (lf 3244301) (lf 7231916395095520575514) (lf 3244301) (lf 3244301))) (node (node (lf 10625756950164884619280) (lf 1144052852273938460) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 138551150198964) (lf 8412643151291691417676) (lf 138551150198964) (lf 138551150198964)) (node (lf 843875) (lf 5903633720499123699724) (lf 843875) (lf 843875)) (node (lf 3522875) (lf 855775194034716710) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286739) (lf 3211601) (lf 855785089639366712) (lf 286739)) (node (lf 125905692598437) (lf 12482723870) (lf 125905692598437) (lf 125905692598437)) (node (lf 139650796044470) (lf 8486511192379956658252) (lf 139650796044470) (lf 139650796044470)) (node (lf 57731273252903) (lf 720652911562194956) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13624254603) (lf 98964972404764) (lf 13624254603) (lf 13624254603)) (node (lf 33538393350157) (lf 7822338316140471222316) (lf 33538393350157) (lf 33538393350157)) (node (lf 99739700883462732043010058) (lf 9298194966416557129828) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906480301) (lf 7231979438893234110478) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 1117004866834595916) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 9371972909123995729972) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530437) (lf 1022425977131155478) (lf 119311307530437) (lf 119311307530437)) (node (lf 136904768684216) (lf 6789122477532624715798) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 119859250946186) (lf 954875276826345500) (lf 119859250946186) (lf 119859250946186)) (node (lf 136901614297241) (lf 138552290541646) (lf 136901614297241) (lf 136901614297241)) (node (lf 6107602973) (lf 124806918438968) (lf 6107602973) (lf 6107602973)) (node (lf 3440927) (lf 747685504442744864) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059360931) (lf 1008918473160097822) (lf 100617059360931) (lf 100617059360931)) (node (lf 97926090784102505085681668) (lf 9372081008709192351820) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66528037642343) (lf 846753701128798220) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 774698310208405636) (lf 11543814188) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739076749) (lf 9298167914032467279916) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 1022413881831981068) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040714415) (lf 6789095454835348815892) (lf 16040714415) (lf 16040714415))) (node (node (lf 954846693886673028) (lf 138547525812336) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93091568025198314593337380) (lf 9371954895824997842998) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564384979) (lf 1022424877887946778) (lf 14564384979) (lf 14564384979)) (node (lf 16980590780) (lf 7969786155846221561878) (lf 16980590780) (lf 16980590780))) (node (node (lf 33537319477261) (lf 1026937269984591900) (lf 33537319477261) (lf 33537319477261)) (node (lf 105016045559979) (lf 126458467762266) (lf 105016045559979) (lf 105016045559979)) (node (lf 17114603739) (lf 124807857963078) (lf 17114603739) (lf 17114603739)) (node (lf 3375405) (lf 7969840204539308245024) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1368199) (lf 3391851) (lf 1368199) (lf 1368199)) (node (lf 7046766629) (lf 1144034160575987742) (lf 7046766629) (lf 7046766629)) (node (lf 56630687948871) (lf 1008922872280514644) (lf 56630687948871) (lf 56630687948871)) (node (lf 909387) (lf 6493929531958414721038) (lf 909387) (lf 909387))) (node (node (lf 927820697673220230) (lf 12214919222) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 97318524510351) (lf 138550143057966) (lf 97318524510351) (lf 97318524510351)) (node (lf 13893165199) (lf 1022408384407977998) (lf 13893165199) (lf 13893165199)) (node (lf 679987) (lf 7231862348601457147924) (lf 679987) (lf 679987))) (node (node (lf 1253401) (lf 981879282806915100) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 8265060181606887161914) (lf 1499191) (lf 1499191)) (node (lf 123709622509781) (lf 1022408385884373028) (lf 123709622509781) (lf 123709622509781)) (node (lf 14167666970339759226976) (lf 1044917583902015510) (lf 14167666970339759226976) (lf 14167666970339759226976))) (node (node (lf 34636696838159) (lf 1135030259721961500) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723570860077) (lf 15435956326) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510288929) (lf 5903624713299868942348) (lf 6510288929) (lf 6510288929)) (node (lf 3473719) (lf 792723699739787300) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1384581) (lf 3219847) (lf 1384581) (lf 1384581)) (node (lf 3959791659) (lf 8264961094718503436332) (lf 3959791659) (lf 3959791659)) (node (lf 7047028807) (lf 1008923971792142422) (lf 7047028807) (lf 7047028807)) (node (lf 2056395) (lf 6936696425724523053070) (lf 2056395) (lf 2056395))) (node (node (lf 10805715087) (lf 1089648) (lf 10805715087) (lf 10805715087)) (node (lf 62125695688749) (lf 116560312827956) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430150867) (lf 1022420479438716948) (lf 14430150867) (lf 14430150867)) (node (lf 8121147447) (lf 7969840197942238478356) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416393365) (lf 1008908577555300380) (lf 12416393365) (lf 12416393365)) (node (lf 855785096552530070) (lf 9372062984415078187066) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 9150562459341049888920) (lf 1022435873809694758) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3211535) (lf 8560117997202043240474) (lf 3211535) (lf 3211535))) (node (node (lf 15033704600) (lf 1135001672419213342) (lf 15033704600) (lf 15033704600)) (node (lf 1564735) (lf 7896161338824648720460) (lf 1564735) (lf 1564735)) (node (lf 1859747) (lf 675616915288408076) (lf 1859747) (lf 1859747)) (node (lf 3195205) (lf 8560118009296671146032) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 7231979464182001549372) (lf 1138821)) (node (lf 8412526037914533249156) (lf 1144016568389681182) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4765294659) (lf 8486529206778466173004) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777095) (lf 7231862344203410636812) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11476885643) (lf 112159112134684) (lf 11476885643) (lf 11476885643)) (node (lf 97318390292645) (lf 918828889500385324) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980235) (lf 1135033558256975974) (lf 13758980235) (lf 13758980235)) (node (lf 7584211023) (lf 882783597659455502) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161240211) (lf 116557293158484) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 8264979114614571089974) (lf 12148170915) (lf 12148170915)) (node (lf 118761551708356) (lf 1022435872735952918) (lf 118761551708356) (lf 118761551708356)) (node (lf 1007707) (lf 7305631311597431685142) (lf 1007707) (lf 1007707))) (node (node (lf 18143888236557) (lf 1035940071326973980) (lf 18143888236557) (lf 18143888236557)) (node (lf 1116994424628740264) (lf 123159530176596) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 6510256205) (lf 1022424880169648188) (lf 6510256205) (lf 6510256205)) (node (lf 3178785) (lf 7231916398394055458848) (lf 3178785) (lf 3178785)))) (node (node (node (lf 565253) (lf 3318163) (lf 565253) (lf 565253)) (node (lf 6715398561535624495238) (lf 1144026463994478622) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 117111747289283) (lf 981897975981359182) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500738601) (lf 891789697402585100) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 918828891648401540) (lf 1116987274514333740) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707655931444491223180) (lf 100067235512366) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129756131049612) (lf 1022424876948422668) (lf 129756131049612) (lf 129756131049612)) (node (lf 7584161841) (lf 7969687075554907602964) (lf 7584161841) (lf 7584161841))) (node (node (lf 1237015) (lf 112155286552604) (lf 1237015) (lf 1237015)) (node (lf 103915996995749) (lf 112162668904506) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441649815) (lf 1044959918455324698) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114718399) (lf 8560117995003019984918) (lf 17114718399) (lf 17114718399))) (node (node (lf 1946329101) (lf 1135023662652096540) (lf 1946329101) (lf 1946329101)) (node (lf 105015911276699) (lf 139652607492186) (lf 105015911276699) (lf 105015911276699)) (node (lf 14698602703) (lf 127558583386192) (lf 14698602703) (lf 14698602703)) (node (lf 3440943) (lf 855771895499833376) (lf 3440943) (lf 3440943)))) (node (node (node (lf 335889) (lf 3285391) (lf 335889) (lf 335889)) (node (lf 11342766245) (lf 1117018059967332382) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821735768226848774) (lf 1026937270790029396) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 614443) (lf 7305586271203111387150) (lf 614443) (lf 614443))) (node (node (lf 1187857) (lf 13825531982) (lf 1187857) (lf 1187857)) (node (lf 105015240155279) (lf 9371864819434403758126) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843434573) (lf 1022424877082640398) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859795) (lf 6936768486617095995412) (lf 1859795) (lf 1859795))) (node (node (lf 5972893719) (lf 927837185984806940) (lf 5972893719) (lf 5972893719)) (node (lf 34638307581975) (lf 8265069188806141919290) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762043081) (lf 1022421580024102948) (lf 136903762043081) (lf 136903762043081)) (node (lf 3383707) (lf 7010483408616565243930) (lf 3383707) (lf 3383707))) (node (node (lf 10551816850382935736334) (lf 1117018059967332380) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 68723570810909) (lf 16643981424) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510288977) (lf 6936642381429482881036) (lf 6510288977) (lf 6510288977)) (node (lf 3277113) (lf 7010609514903689986084) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1646737) (lf 3408255) (lf 1646737) (lf 1646737)) (node (lf 11745468587) (lf 112161729380396) (lf 11745468587) (lf 11745468587)) (node (lf 5973352521) (lf 1144031961552912470) (lf 5973352521) (lf 5973352521)) (node (lf 1941613) (lf 720654011073822734) (lf 1941613) (lf 1941613))) (node (node (lf 11879587985) (lf 16912539772) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914795094032) (lf 12080513076) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698602707) (lf 124804502519828) (lf 14698602707) (lf 14698602707)) (node (lf 7986798647) (lf 972858889278717972) (lf 7986798647) (lf 7986798647))) (node (node (lf 14564139161) (lf 13825064988) (lf 14564139161) (lf 14564139161)) (node (lf 1515577) (lf 119860458373196) (lf 1515577) (lf 1515577)) (node (lf 6107586587) (lf 1022420481317765168) (lf 6107586587) (lf 6107586587)) (node (lf 3178773) (lf 8560145018799807512602) (lf 3178773) (lf 3178773))) (node (node (lf 2617548835) (lf 1135002771930857502) (lf 2617548835) (lf 2617548835)) (node (lf 34638576082975) (lf 8486457149184428113996) (lf 34638576082975) (lf 34638576082975)) (node (lf 107598678076773038304280612) (lf 6789095450437302304780) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162439) (lf 846773492338098224) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 548869) (lf 3359055) (lf 882802289357127728) (lf 548869)) (node (lf 55528894308389) (lf 12214255646) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823216672799) (lf 9150548943038434689100) (lf 69823216672799) (lf 69823216672799)) (node (lf 130307497435301) (lf 8559982881516640485388) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1006739467) (lf 3277185) (lf 1006739467) (lf 1006739467)) (node (lf 12550791339) (lf 123156845821996) (lf 12550791339) (lf 12550791339)) (node (lf 15638012103) (lf 1135026961187209306) (lf 15638012103) (lf 15638012103)) (node (lf 7315693613) (lf 7231916388498450808846) (lf 7315693613) (lf 7315693613))) (node (node (lf 3422724115) (lf 954875280114745420) (lf 3422724115) (lf 3422724115)) (node (lf 97318457409704) (lf 8265060178308352278580) (lf 97318457409704) (lf 97318457409704)) (node (lf 8043744303020015894674) (lf 1022407285433204758) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121032761) (lf 6936669408524805292054) (lf 8121032761) (lf 8121032761))) (node (node (lf 32437673615379) (lf 15301640220) (lf 32437673615379) (lf 32437673615379)) (node (lf 11511025036863824265240) (lf 138552156323916) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1126020317460381850) (lf 124806381568048) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326229) (lf 6493992592248802672672) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597575) (lf 3211609) (lf 972880879511273532) (lf 1597575)) (node (lf 56628540153895) (lf 917534) (lf 56628540153895) (lf 56628540153895)) (node (lf 14161600707) (lf 1035940071998275660) (lf 14161600707) (lf 14161600707)) (node (lf 1044962122311188646) (lf 7305703363693911605260) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 80999653353768227677749252) (lf 125353386082332) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511141) (lf 954857686519414828) (lf 103915728511141) (lf 103915728511141)) (node (lf 8043708269824413548682) (lf 1022395190134030348) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523735087) (lf 6789077440436839301140) (lf 8523735087) (lf 8523735087))) (node (node (lf 83418980732527781374738436) (lf 1026943869403299936) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550824099) (lf 123157516910646) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 1022408385213284378) (lf 1761367) (lf 1761367)) (node (lf 2056379) (lf 738672807629848598) (lf 2056379) (lf 2056379))) (node (node (lf 1946378261) (lf 1008919572671741980) (lf 1946378261) (lf 1946378261)) (node (lf 34638710399003) (lf 119861129461846) (lf 34638710399003) (lf 34638710399003)) (node (lf 8389402653) (lf 1022424880303865918) (lf 8389402653) (lf 8389402653)) (node (lf 3178789) (lf 7010591498306157215776) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3539301) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 1135020364117164062) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 8412679184486756958292) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835899561) (lf 5682263785514463297550) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 81605370651179753903570950) (lf 927840488345157684) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 34637904994343) (lf 113261375242286) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920481182758551622) (lf 1022398488803180558) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 958563) (lf 7010483405318030360596) (lf 958563) (lf 958563))) (node (node (lf 84023517546408279848181766) (lf 123151745007644) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101716973625493) (lf 123157785346106) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 1022420480244023328) (lf 1777753) (lf 1777753)) (node (lf 8523817073) (lf 855766397941694486) (lf 8523817073) (lf 8523817073))) (node (node (lf 34636831121435) (lf 1008926169741606940) (lf 34636831121435) (lf 34636831121435)) (node (lf 9224218816401005428890) (lf 138553498501216) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 139653010899158) (lf 6493893502061884063756) (lf 139653010899158) (lf 139653010899158)) (node (lf 3211569) (lf 7969876233336327274528) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79791760605869320014184452) (lf 3391859) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12416524453) (lf 1144050653250650142) (lf 12416524453) (lf 12416524453)) (node (lf 8486466154191170060422) (lf 1135023662652325972) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941707) (lf 6936669404126758780942) (lf 1941707) (lf 1941707))) (node (node (lf 2214731789) (lf 14630821978) (lf 2214731789) (lf 2214731789)) (node (lf 7010555477762724118670) (lf 9371954891426951331886) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 101553310987325458780586000) (lf 1022399588717477908) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121131093) (lf 7231952420594004721684) (lf 8121131093) (lf 8121131093))) (node (node (lf 5972959257) (lf 954862082686615580) (lf 5972959257) (lf 5972959257)) (node (lf 101717107957911) (lf 9298140900131284402234) (lf 101717107957911) (lf 101717107957911)) (node (lf 136903762026697) (lf 1044959919126413348) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293449) (lf 8560009910810986151962) (lf 3293449) (lf 3293449))) (node (node (lf 87046200935750735069642768) (lf 138546787516444) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 139100905971885) (lf 139654889193596) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101264032) (lf 7969660049559096819724) (lf 15101264032) (lf 15101264032)) (node (lf 3440955) (lf 8560081975002093977638) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 155659) (lf 3490127) (lf 1044931877553176624) (lf 155659)) (node (lf 125905692565667) (lf 981884780365135902) (lf 125905692565667) (lf 125905692565667)) (node (lf 140200551866543) (lf 9150566957436944203852) (lf 140200551866543) (lf 140200551866543)) (node (lf 1044961022799544484) (lf 7010483400919983849484) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 9597722763) (lf 9060614149) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 138550008840236) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 8486529217773582450784) (lf 5302231115) (lf 5302231115)) (node (lf 15906676909) (lf 7010609502809062080526) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403094675) (lf 1035940073541779532) (lf 10403094675) (lf 10403094675)) (node (lf 97318323159184) (lf 8486430114392524308532) (lf 97318323159184) (lf 97318323159184)) (node (lf 48933972254741) (lf 855766399216762902) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712007896) (lf 693636811356061718) (lf 16712007896) (lf 16712007896))) (node (node (lf 102264984453258) (lf 16912449564) (lf 102264984453258) (lf 102264984453258)) (node (lf 101717107974297) (lf 123159127523406) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510305309) (lf 1022421581366280248) (lf 6510305309) (lf 6510305309)) (node (lf 3277079) (lf 738678305187987488) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3342681) (lf 972885277557784644) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 927853678659469342) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 55530505183301) (lf 1135019264605814860) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500755045) (lf 7305739392490930634764) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112709673787531) (lf 136348502523932) (lf 112709673787531) (lf 112709673787531)) (node (lf 130304812916909) (lf 9298140892434703007788) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436448781) (lf 1022405085738827788) (lf 5436448781) (lf 5436448781)) (node (lf 16040911023) (lf 7969669061156398088212) (lf 16040911023) (lf 16040911023))) (node (node (lf 117110136283283) (lf 125353386180708) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538930286613) (lf 139650191573046) (lf 33538930286613) (lf 33538930286613)) (node (lf 12618104419557713788950) (lf 1130506870898262042) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1024061) (lf 7010555464011580047382) (lf 1024061) (lf 1024061))) (node (node (lf 18143888187405) (lf 1135020364117164060) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178115550791936065562) (lf 138552827412566) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8389238813) (lf 124807723745348) (lf 8389238813) (lf 8389238813)) (node (lf 3162407) (lf 7231970441589584003104) (lf 3162407) (lf 3162407)))) (node (node (node (lf 581639) (lf 3506535) (lf 581639) (lf 581639)) (node (lf 7046766631) (lf 119854284357662) (lf 7046766631) (lf 7046766631)) (node (lf 1630279) (lf 9298140914424935563348) (lf 1630279) (lf 1630279)) (node (lf 9150634525732254580904) (lf 5682272792713718054926) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113811198713999) (lf 1035926879402246196) (lf 113811198713999) (lf 113811198713999)) (node (lf 91277957943850287122169870) (lf 126455514972206) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13893198023) (lf 1022401787338113038) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 7969714097152671875092) (lf 974899) (lf 974899))) (node (node (lf 7896026202252887867526) (lf 139646432690204) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 828761849185206420) (lf 138550948364346) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 103972048106303450790821912) (lf 124805307826208) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8389599329) (lf 7969876227838769135638) (lf 8389599329) (lf 8389599329))) (node (node (lf 17044242358287) (lf 1135026961187029020) (lf 17044242358287) (lf 17044242358287)) (node (lf 33539064504349) (lf 136354743648356) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843297) (lf 639588118269378572) (lf 1843297) (lf 1843297)) (node (lf 3522869) (lf 6789194542823244169252) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1646727) (lf 3252619) (lf 1646727) (lf 1646727)) (node (lf 15637881001) (lf 8264925065921484406828) (lf 15637881001) (lf 15637881001)) (node (lf 4899528773) (lf 981902374027870294) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 693632413309550606) (lf 1958059) (lf 1958059))) (node (node (lf 5436088337) (lf 15301910628) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715618958) (lf 9150404814656219037748) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839167571) (lf 1022408384810631188) (lf 5839167571) (lf 5839167571)) (node (lf 7852564533) (lf 7010609506107596963860) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393367) (lf 1008906378532012060) (lf 12416393367) (lf 12416393367)) (node (lf 105015642841255) (lf 9371954898024021098554) (lf 105015642841255) (lf 105015642841255)) (node (lf 9150593986187843240136) (lf 1022424878693253158) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3260685) (lf 792718202181648410) (lf 3260685) (lf 3260685))) (node (node (lf 10625756950164750401552) (lf 11543085086) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 138551150198956) (lf 927853680941187148) (lf 138551150198956) (lf 138551150198956)) (node (lf 1876195) (lf 6493929530858903093260) (lf 1876195) (lf 1876195)) (node (lf 3350935) (lf 6936804530807277813808) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3244369) (lf 7969876246530466807864) (lf 548883)) (node (lf 125906229502117) (lf 1008908577555300382) (lf 125906229502117) (lf 125906229502117)) (node (lf 139650796044462) (lf 1008918474234003532) (lf 139650796044462) (lf 139650796044462)) (node (lf 108203214782563847118798918) (lf 7969714092754625363980) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10403045515) (lf 98959536390151) (lf 10403045515) (lf 10403045515)) (node (lf 33538124849165) (lf 7896125292435443646508) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893214411) (lf 1135032458745348196) (lf 13893214411) (lf 13893214411)) (node (lf 1135037413527748780) (lf 7305766415188206534670) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12013723795) (lf 963883579015348302) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 9371981916323250487348) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530389) (lf 124804636737558) (lf 119311307530389) (lf 119311307530389)) (node (lf 136904768684216) (lf 6936696430122569564182) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 981886983751221386) (lf 981896874993221660) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 136901614280873) (lf 139651802185806) (lf 136901614280873) (lf 136901614280873)) (node (lf 8389353549) (lf 1022435875017654328) (lf 8389353549) (lf 8389353549)) (node (lf 3473695) (lf 6789194540624220913696) (lf 3473695) (lf 3473695)))) (node (node (node (lf 106501) (lf 3473755) (lf 106501) (lf 106501)) (node (lf 127005338427555) (lf 112157702848542) (lf 127005338427555) (lf 127005338427555)) (node (lf 97926681079912863791333380) (lf 8412679181188222074958) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500754985) (lf 8560136003903971360780) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 918813498284261508) (lf 918828890909671468) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130304812884109) (lf 9298194935630231552044) (lf 130304812884109) (lf 130304812884109)) (node (lf 129756131049668) (lf 1022418279878557708) (lf 129756131049668) (lf 129756131049668)) (node (lf 7584211025) (lf 6936669407425293664276) (lf 7584211025) (lf 7584211025))) (node (node (lf 7822230218758660702340) (lf 139646433361925) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916265447603) (lf 9150611981338590085174) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441748119) (lf 1022425977399590938) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105000063164) (lf 8560081966206000955414) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 2214830093) (lf 1035944469373550620) (lf 2214830093) (lf 2214830093)) (node (lf 105016045559963) (lf 14630649946) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101255887) (lf 1022435875957178438) (lf 15101255887) (lf 15101255887)) (node (lf 3440941) (lf 8560136014899087638560) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1630343) (lf 3441003) (lf 1630343) (lf 1630343)) (node (lf 3825606697) (lf 123152819290142) (lf 3825606697) (lf 3825606697)) (node (lf 98530627489893313900199942) (lf 9298167936022699835476) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909355) (lf 6936651389728249266190) (lf 909355) (lf 909355))) (node (node (lf 7600842263877932630150) (lf 12483338298) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015240155303) (lf 139649654702126) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040714383) (lf 1022413881966198798) (lf 16040714383) (lf 16040714383)) (node (lf 111830139851395718072385586) (lf 738671708118220820) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1677910037) (lf 1008900880973791260) (lf 1677910037) (lf 1677910037)) (node (lf 34638441930791) (lf 918836586081779770) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441764553) (lf 1022413883442593828) (lf 119311441764553) (lf 119311441764553)) (node (lf 3293443) (lf 6493974574551758274586) (lf 3293443) (lf 3293443))) (node (node (lf 10551816850933027127318) (lf 1144037459110920220) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 68723570860061) (lf 136354877866086) (lf 68723570860061) (lf 68723570860061)) (node (lf 794705) (lf 6051198665889813790732) (lf 794705) (lf 794705)) (node (lf 3522871) (lf 8560081973902582349860) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1646725) (lf 3416479) (lf 1646725) (lf 1646725)) (node (lf 3959808043) (lf 102266124582956) (lf 3959808043) (lf 3959808043)) (node (lf 5436416069) (lf 9298185951520720978006) (lf 5436416069) (lf 5436416069)) (node (lf 2056363) (lf 7010483402019495477262) (lf 2056363) (lf 2056363))) (node (node (lf 11879456911) (lf 1106032) (lf 11879456911) (lf 11879456911)) (node (lf 62125695688721) (lf 119858847760436) (lf 62125695688721) (lf 62125695688721)) (node (lf 14698586323) (lf 1022421578950361108) (lf 14698586323) (lf 14698586323)) (node (lf 8523800663) (lf 8560136008302017871892) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563877013) (lf 102262098051100) (lf 14563877013) (lf 14563877013)) (node (lf 828762948696850582) (lf 113263388508236) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9150593986187843141784) (lf 1044959919260631078) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3244303) (lf 846761397710192666) (lf 3244303) (lf 3244303))) (node (node (lf 15033704592) (lf 11677319198) (lf 15033704592) (lf 15033704592)) (node (lf 34638576148527) (lf 8043735291414593568844) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876069) (lf 7969669056758351577100) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 7010609521500759752752) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 855787288662622268) (lf 1204357)) (node (lf 8412526040113556504708) (lf 13690830878) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13356277955) (lf 1026932872743518284) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 738667310071709708) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13624369291) (lf 112159246352412) (lf 13624369291) (lf 13624369291)) (node (lf 103915728511147) (lf 9298077842039919706156) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698537163) (lf 9298276032309361573990) (lf 14698537163) (lf 14698537163)) (node (lf 7584210991) (lf 1044913185855504398) (lf 7584210991) (lf 7584210991))) (node (node (lf 7748434236364146507923) (lf 117656804786262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 112162400469046) (lf 12148170899) (lf 12148170899)) (node (lf 118761551708308) (lf 1044959918186889238) (lf 118761551708308) (lf 118761551708308)) (node (lf 1007675) (lf 720658409120333846) (lf 1007675) (lf 1007675))) (node (node (lf 33537319477275) (lf 112157702848540) (lf 33537319477275) (lf 33537319477275)) (node (lf 1116994424628740248) (lf 125358553464916) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 8389402709) (lf 1022425979681292348) (lf 8389402709) (lf 8389402709)) (node (lf 3211553) (lf 792721500716531744) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1155205) (lf 3514795) (lf 1155205) (lf 1155205)) (node (lf 8486285992611741450374) (lf 954876376337989662) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907840311491) (lf 9298140911126400680014) (lf 125907840311491) (lf 125907840311491)) (node (lf 108807751488355205487591464) (lf 7969885229540465754124) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1171471) (lf 11678031918) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488486540) (lf 8264961095818015064110) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062962225558880396) (lf 1022425976460066828) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129454063665) (lf 8559982885914686996500) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 47832447049751) (lf 113254932398108) (lf 47832447049751) (lf 47832447049751)) (node (lf 103915996995733) (lf 113262180548666) (lf 103915996995733) (lf 103915996995733)) (node (lf 14430134471) (lf 1022407286104293408) (lf 14430134471) (lf 14430134471)) (node (lf 140204511707326) (lf 7010609507207108591638) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 4093878293) (lf 981902372551442460) (lf 4093878293) (lf 4093878293)) (node (lf 105015911211163) (lf 125359358771296) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114554583) (lf 1044959922616074328) (lf 17114554583) (lf 17114554583)) (node (lf 3457327) (lf 7969849211738563002400) (lf 3457327) (lf 3457327)))) (node (node (node (lf 598033) (lf 3375473) (lf 598033) (lf 598033)) (node (lf 11879653543) (lf 1117019159478976542) (lf 11879653543) (lf 11879653543)) (node (lf 127008023060679) (lf 9150611997831264501844) (lf 127008023060679) (lf 127008023060679)) (node (lf 109412288176133264657432618) (lf 675618014800035854) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1140973581) (lf 14228168788) (lf 1140973581) (lf 1140973581)) (node (lf 131404458762415) (lf 8265069182209072152622) (lf 131404458762415) (lf 131404458762415)) (node (lf 62128917192783) (lf 1022425976594284558) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859763) (lf 7010555462912068419604) (lf 1859763) (lf 1859763))) (node (node (lf 2214797333) (lf 1008901980485435420) (lf 2214797333) (lf 2214797333)) (node (lf 93696104730989123407855654) (lf 927843785336537146) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136903762043033) (lf 1022424878559035428) (lf 136903762043033) (lf 136903762043033)) (node (lf 3178761) (lf 7231844337501482516506) (lf 3178761) (lf 3178761))) (node (node (lf 1318945) (lf 126451354222620) (lf 1318945) (lf 1318945)) (node (lf 68723570745373) (lf 16912449648) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332287299617) (lf 7010429357724455305228) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309881) (lf 846766895268331556) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1384601) (lf 3441023) (lf 1384601) (lf 1384601)) (node (lf 11611234467) (lf 113261241024556) (lf 11611234467) (lf 11611234467)) (node (lf 7047094345) (lf 9372081014206750490710) (lf 7047094345) (lf 7047094345)) (node (lf 7584194661) (lf 7969714093854136991758) (lf 7584194661) (lf 7584194661))) (node (node (lf 792721505079378060) (lf 17046683653) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 11216124826914660876304) (lf 136351522422836) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134467) (lf 1022435872601735188) (lf 14430134467) (lf 14430134467)) (node (lf 7986667575) (lf 1044916484390387732) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 14227767324) (lf 1269787) (lf 1269787)) (node (lf 31339772813353) (lf 123158993305676) (lf 31339772813353) (lf 31339772813353)) (node (lf 12765696388194831515674) (lf 846773495223779376) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195157) (lf 882790194729222170) (lf 3195157) (lf 3195157))) (node (node (lf 11208532131) (lf 837768490630152222) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705583) (lf 954875278705459276) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076771388835266596) (lf 6936669403027247153164) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211591) (lf 7969840213335401267248) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90119) (lf 3408207) (lf 7969876242132420296752) (lf 90119)) (node (lf 55528894341157) (lf 918834384642424862) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216607263) (lf 8265123241897275113548) (lf 69823216607263) (lf 69823216607263)) (node (lf 1062977070778040516) (lf 6493974566855176880140) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1812045835) (lf 113258757996549) (lf 1812045835) (lf 1812045835)) (node (lf 11745452171) (lf 125355869110316) (lf 11745452171) (lf 11745452171)) (node (lf 14564270277) (lf 1144034160576168026) (lf 14564270277) (lf 14564270277)) (node (lf 7315497005) (lf 792711605111881742) (lf 7315497005) (lf 7315497005))) (node (node (lf 5570207763) (lf 1008918475643289676) (lf 5570207763) (lf 5570207763)) (node (lf 797232803100295312) (lf 9298077846437966217268) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1744981) (lf 792716004433461270) (lf 1744981) (lf 1744981)) (node (lf 8120901689) (lf 7010456384819777716246) (lf 8120901689) (lf 8120901689))) (node (node (lf 50031738740763) (lf 15435874332) (lf 50031738740763) (lf 50031738740763)) (node (lf 94300641405253634983526424) (lf 139651667968076) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6510305365) (lf 1022435874480783408) (lf 6510305365) (lf 6510305365)) (node (lf 3162391) (lf 6789140497428692369440) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204363) (lf 3227993) (lf 1044938474622943292) (lf 1204363)) (node (lf 56628540203047) (lf 16643981342) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161633475) (lf 9150621000632472748108) (lf 14161633475) (lf 14161633475)) (node (lf 1071983720075411622) (lf 792710505600253964) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 81000833945388945089052676) (lf 126452897726492) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 8265105209906579554348) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 1022398488668962828) (lf 1679437) (lf 1679437)) (node (lf 7449731119) (lf 6936651393026784149524) (lf 7449731119) (lf 7449731119))) (node (node (lf 83418980840614172431630340) (lf 1035951068658057312) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550824083) (lf 12214730806) (lf 12550824083) (lf 12550824083)) (node (lf 48934106587207) (lf 1022413882771505178) (lf 48934106587207) (lf 48934106587207)) (node (lf 2072701) (lf 7305658333195195957270) (lf 2072701) (lf 2072701))) (node (node (lf 33537051025421) (lf 1026933971449659420) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178124558541550665770) (lf 123159664394326) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389304397) (lf 124807321092158) (lf 8389304397) (lf 8389304397)) (node (lf 3195173) (lf 828750297735561248) (lf 3195173) (lf 3195173)))) (node (node (node (lf 122887) (lf 3408231) (lf 122887) (lf 122887)) (node (lf 2751782949) (lf 1144027563506122782) (lf 2751782949) (lf 2751782949)) (node (lf 8412670170696942895236) (lf 8486466160781729382484) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1117020816129425608) (lf 5903624714399380570126) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 81605370723237347941498886) (lf 954862085975212084) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 26941189316623) (lf 117659421818926) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920481182758551566) (lf 675618016075104270) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 958547) (lf 7231844334202947633172) (lf 958547) (lf 958547))) (node (node (lf 118209782145171) (lf 126450682544156) (lf 118209782145171) (lf 118209782145171)) (node (lf 103915996881045) (lf 126456320278586) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348821) (lf 1130506871300915232) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523817057) (lf 7969849206241004863510) (lf 8523817057) (lf 8523817057))) (node (node (lf 18144022421519) (lf 1035947767908483100) (lf 18144022421519) (lf 18144022421519)) (node (lf 9224227823600260169882) (lf 139653010145376) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139653010899150) (lf 6789041407241773760524) (lf 139653010899150) (lf 139653010899150)) (node (lf 3244337) (lf 891800692518862880) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1187975) (lf 3424627) (lf 1187975) (lf 1187975)) (node (lf 15637749925) (lf 1144052852273938462) (lf 15637749925) (lf 15637749925)) (node (lf 8486466157489772093574) (lf 1144030862041284692) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941675) (lf 7010456380421731205134) (lf 1941675) (lf 1941675))) (node (node (lf 3288473613) (lf 15033475168) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 1135002771931398190) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901350691461298454544) (lf 1022401787740766228) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121131061) (lf 828743700665794580) (lf 8121131061) (lf 8121131061))) (node (node (lf 5973155865) (lf 1035926877187244060) (lf 5973155865) (lf 5973155865)) (node (lf 105015777091751) (lf 9371927876426256826426) (lf 105015777091751) (lf 105015777091751)) (node (lf 136903762026649) (lf 1022413883576811558) (lf 136903762026649) (lf 136903762026649)) (node (lf 3326217) (lf 6936768489915630878746) (lf 3326217) (lf 3326217))) (node (node (lf 10625756950164884652056) (lf 139646433361948) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 103916332548268) (lf 7896134317226884448332) (lf 103916332548268) (lf 103916332548268)) (node (lf 1859683) (lf 8559955859918876213260) (lf 1859683) (lf 1859683)) (node (lf 3473723) (lf 828753596270444582) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 286731) (lf 3539279) (lf 846777890384609336) (lf 286731)) (node (lf 125906229436579) (lf 1008906378532012062) (lf 125906229436579) (lf 125906229436579)) (node (lf 140200551833775) (lf 9298140910026889052236) (lf 140200551833775) (lf 140200551833775)) (node (lf 1062975421309026468) (lf 7231844329804901122060) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 10403029131) (lf 9059942428) (lf 10403029131) (lf 10403029131)) (node (lf 33538393350181) (lf 139649520484396) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107537483) (lf 1026943867859796064) (lf 6107537483) (lf 6107537483)) (node (lf 16980484301) (lf 846754800640425998) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013707411) (lf 112159246647372) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 9150566944242804670516) (lf 1466419) (lf 1466419)) (node (lf 5704818709) (lf 1022421579084578838) (lf 5704818709) (lf 5704818709)) (node (lf 16712007864) (lf 8559982887014198624278) (lf 16712007864) (lf 16712007864))) (node (node (lf 119857170497674) (lf 17046683676) (lf 119857170497674) (lf 119857170497674)) (node (lf 136901614297269) (lf 13825343566) (lf 136901614297269) (lf 136901614297269)) (node (lf 6107603021) (lf 1022424879901212728) (lf 6107603021) (lf 6107603021)) (node (lf 3326231) (lf 6936723457217891975200) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597587) (lf 3359067) (lf 1044942872669454404) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 954875276826345502) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 55531042054213) (lf 1144026463994773580) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273498697) (lf 8560117989505461846028) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 112711552835723) (lf 1089566) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304007577741) (lf 8486511174787770613804) (lf 130304007577741) (lf 130304007577741)) (node (lf 5167947789) (lf 1022407284762116108) (lf 5167947789) (lf 5167947789)) (node (lf 17114718415) (lf 5903651739295679725588) (lf 17114718415) (lf 17114718415))) (node (node (lf 117110136316053) (lf 1117018060839911524) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638464533) (lf 7600977392753112088630) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419557713690646) (lf 1022421579353014298) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16980590828) (lf 7231916392896497319958) (lf 16980590828) (lf 16980590828))) (node (node (lf 33537319477269) (lf 981901273039798300) (lf 33537319477269) (lf 33537319477269)) (node (lf 94905178124557991190806554) (lf 139652339056726) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101288663) (lf 1022435875822960708) (lf 15101288663) (lf 15101288663)) (node (lf 3211559) (lf 7305757417884556427296) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1171591) (lf 3539303) (lf 1171591) (lf 1171591)) (node (lf 3288670245) (lf 1117012562409111582) (lf 3288670245) (lf 3288670245)) (node (lf 47834058006599) (lf 8412724220483030745172) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117020816129196200) (lf 5903633721598635327502) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 113811198697611) (lf 1116991672560844852) (lf 113811198697611) (lf 113811198697611)) (node (lf 91277957943849737030778894) (lf 11677859886) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13893197967) (lf 1022405085873045518) (lf 13893197967) (lf 13893197967)) (node (lf 811091) (lf 8560009907512451268628) (lf 811091) (lf 811091))) (node (node (lf 963870386017198214) (lf 11543085084) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 846776247694688404) (lf 139650460008506) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 103972048137830297584074776) (lf 1022435873407041568) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8389533793) (lf 891795194960723990) (lf 8389533793) (lf 8389533793))) (node (node (lf 34636696870935) (lf 1144034160575987740) (lf 34636696870935) (lf 34636696870935)) (node (lf 68723570860085) (lf 138553766936676) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510288977) (lf 5534689831825006821388) (lf 6510288977) (lf 6510288977)) (node (lf 3408183) (lf 6936768495413189017636) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1187973) (lf 3449251) (lf 1187973) (lf 1187973)) (node (lf 1400875) (lf 98967589650476) (lf 1400875) (lf 1400875)) (node (lf 5436416071) (lf 9150566962934502342742) (lf 5436416071) (lf 5436416071)) (node (lf 1859787) (lf 6493974567954688507918) (lf 1859787) (lf 1859787))) (node (node (lf 5436219409) (lf 15436128358) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959233624260750) (lf 102266661453876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107603027) (lf 1022413882368851988) (lf 6107603027) (lf 6107603027)) (node (lf 7852433461) (lf 7231970434992514236436) (lf 7852433461) (lf 7852433461))) (node (node (lf 14563877015) (lf 1135007169977434140) (lf 14563877015) (lf 14563877015)) (node (lf 105015642841239) (lf 1135009369001164858) (lf 105015642841239) (lf 105015642841239)) (node (lf 8265118743802991411352) (lf 1022425978204897318) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3326221) (lf 8560081968405024210970) (lf 3326221) (lf 3326221))) (node (node (lf 10805772432) (lf 918828887084204062) (lf 10805772432) (lf 10805772432)) (node (lf 1135011022429913260) (lf 9150512914241415659596) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1892579) (lf 6789077436038792790028) (lf 1892579) (lf 1892579)) (node (lf 3547567) (lf 828759093828583472) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3260753) (lf 8560181064089500958776) (lf 548899)) (node (lf 6641602578041397330052) (lf 102262098051102) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139650796011694) (lf 9298167931624653324364) (lf 139650796011694) (lf 139650796011694)) (node (lf 108203214782563847118798886) (lf 8560009903114404757516) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11476787339) (lf 1089564) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238059478307651620) (lf 8043699245025388494892) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980291) (lf 9298276031209849946212) (lf 13758980291) (lf 13758980291)) (node (lf 7584211047) (lf 855761999895183374) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161207443) (lf 1008922873824018516) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 9372062981116543303732) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 82471627128854) (lf 117112149942421) (lf 117112149942421)) (node (lf 1024123) (lf 7010483406417541988374) (lf 1024123) (lf 1024123))) (node (node (lf 981886983751221386) (lf 1008918473160097820) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 136901614280857) (lf 117661971955796) (lf 136901614280857) (lf 136901614280857)) (node (lf 6107537437) (lf 1044959920468590648) (lf 6107537437) (lf 6107537437)) (node (lf 3490079) (lf 6936768493214165762080) (lf 3490079) (lf 3490079)))) (node (node (node (lf 172037) (lf 3490139) (lf 172037) (lf 172037)) (node (lf 127005875298467) (lf 1117004865827602462) (lf 127005875298467) (lf 127005875298467)) (node (lf 97926681115941660810297348) (lf 8486466157483194499150) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642341) (lf 7305793435686459179020) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7527046280383705464964) (lf 954857687928700972) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6936768500368374268044) (lf 9372080991117006307372) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713499443340) (lf 1022420478901846028) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584210993) (lf 7010456383720266088468) (lf 7584210993) (lf 7584210993))) (node (node (lf 954862087049461892) (lf 100059182252060) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973740197) (lf 9150620988537844842550) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564384967) (lf 124804905173018) (lf 14564384967) (lf 14564384967)) (node (lf 2089087) (lf 828744800177422358) (lf 2089087) (lf 2089087))) (node (node (lf 4093911069) (lf 116555749425180) (lf 4093911069) (lf 4093911069)) (node (lf 103916399648923) (lf 136354072559706) (lf 103916399648923) (lf 103916399648923)) (node (lf 17114603735) (lf 1044959921408114758) (lf 17114603735) (lf 17114603735)) (node (lf 3457325) (lf 7231979448788838760480) (lf 3457325) (lf 3457325)))) (node (node (node (lf 335877) (lf 3457387) (lf 335877) (lf 335877)) (node (lf 7046832169) (lf 1135030259721961502) (lf 7046832169) (lf 7046832169)) (node (lf 98531217785703672605851654) (lf 9371954912317672259668) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811083) (lf 7010438366023221690382) (lf 811083) (lf 811083))) (node (node (lf 927837190414786694) (lf 13691297868) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 97318524477583) (lf 7600977388355065577518) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071970524325265550) (lf 1022418280012775438) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2056419) (lf 6494001592850987663380) (lf 2056419) (lf 2056419))) (node (node (lf 2214797335) (lf 94565516541980) (lf 2214797335) (lf 2214797335)) (node (lf 34638441930775) (lf 9150503897146556252218) (lf 34638441930775) (lf 34638441930775)) (node (lf 136903762043093) (lf 1022418281489170468) (lf 136903762043093) (lf 136903762043093)) (node (lf 3514795) (lf 6789122479731647971354) (lf 3514795) (lf 3514795))) (node (node (lf 10551816850933027127310) (lf 1035953265466703900) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 33538661785629) (lf 138553901154406) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510223393) (lf 6493920523659648335884) (lf 6510223393) (lf 6510223393)) (node (lf 3178809) (lf 828752496758816804) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1253521) (lf 3359103) (lf 1253521) (lf 1253521)) (node (lf 3959775267) (lf 7527109346167288709164) (lf 3959775267) (lf 3959775267)) (node (lf 5973286981) (lf 9298194958719975735382) (lf 5973286981) (lf 5973286981)) (node (lf 1663147) (lf 7231844330904412749838) (lf 1663147) (lf 1663147))) (node (node (lf 10805715085) (lf 16644087928) (lf 10805715085) (lf 10805715085)) (node (lf 91882494582086001678942224) (lf 123157382692916) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14295916739) (lf 1022424877485293588) (lf 14295916739) (lf 14295916739)) (node (lf 8523800631) (lf 882786896194338836) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416458905) (lf 1144016568389681180) (lf 12416458905) (lf 12416458905)) (node (lf 855785096552431766) (lf 116561923440716) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 9150593986187708924056) (lf 1022418282294476848) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3260687) (lf 8560136011600552755226) (lf 3260687) (lf 3260687))) (node (node (lf 123156108083344) (lf 1008901980485435422) (lf 123156108083344) (lf 123156108083344)) (node (lf 34638576148511) (lf 8265096220299510841420) (lf 34638576148511) (lf 34638576148511)) (node (lf 57731139018789) (lf 5903651734897633214476) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260741) (lf 7231970450385677025328) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3473751) (lf 8560145037491505184828) (lf 1335429)) (node (lf 8412526040113757855876) (lf 14227767326) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13624713411) (lf 9150611993433217990732) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 6936768482219049484300) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7453250302387237781643) (lf 116557158711324) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390292621) (lf 9371864818334892130348) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893197963) (lf 1135043453861691504) (lf 13893197963) (lf 13893197963)) (node (lf 7449927759) (lf 5682272796012252938260) (lf 7449927759) (lf 7449927759))) (node (node (lf 1220629) (lf 1135024762163740677) (lf 1220629) (lf 1220629)) (node (lf 12550856883) (lf 113261912113206) (lf 12550856883) (lf 12550856883)) (node (lf 972894631594852500) (lf 1022405086678351898) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2072827) (lf 7969714098252183502870) (lf 2072827) (lf 2072827))) (node (node (lf 2214830107) (lf 1117004865827602460) (lf 2214830107) (lf 2214830107)) (node (lf 9150418326558640242840) (lf 14227996756) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 6510256157) (lf 124807186874428) (lf 6510256157) (lf 6510256157)) (node (lf 3244321) (lf 7969786161343779700768) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1220741) (lf 3375461) (lf 1220741) (lf 1220741)) (node (lf 8486322021408760414342) (lf 1008919572671741982) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111747322053) (lf 8412724217184495861838) (lf 117111747322053) (lf 117111747322053)) (node (lf 136904835916005) (lf 972854491232206860) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 43432789811215) (lf 1008901982968873006) (lf 43432789811215) (lf 43432789811215)) (node (lf 8707709974640019669132) (lf 102266258800686) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 129756131000460) (lf 124803965648908) (lf 129756131000460) (lf 129756131000460)) (node (lf 7583965233) (lf 6493974571253223391252) (lf 7583965233) (lf 7583965233))) (node (node (lf 84022336846697872777953286) (lf 116553869934620) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 99517816152213) (lf 116560715481146) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134423) (lf 1022408385615937568) (lf 14430134423) (lf 14430134423)) (node (lf 8523849849) (lf 846759198686937110) (lf 8523849849) (lf 8523849849))) (node (node (lf 4093878285) (lf 1008923970718318620) (lf 4093878285) (lf 4093878285)) (node (lf 9224227824150620029098) (lf 126458870415456) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17114554575) (lf 5460875833932270125068) (lf 17114554575) (lf 17114554575)) (node (lf 3506479) (lf 8560145022098342395936) (lf 3506479) (lf 3506479)))) (node (node (node (lf 335897) (lf 3457393) (lf 335897) (lf 335897)) (node (lf 12416524455) (lf 136347495825438) (lf 12416524455) (lf 12416524455)) (node (lf 127007486173379) (lf 1035944470044786772) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958125) (lf 8559964868217642598414) (lf 1958125) (lf 1958125))) (node (node (lf 2214731791) (lf 14228185172) (lf 2214731791) (lf 2214731791)) (node (lf 131403519221903) (lf 8486430111093989425198) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843418185) (lf 124804099866638) (lf 62127843418185) (lf 62127843418185)) (node (lf 1728691) (lf 792714903646765076) (lf 1728691) (lf 1728691))) (node (node (lf 3825410069) (lf 95665028186140) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730989123407855638) (lf 8265123232001670463546) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622493385) (lf 1022425978070679588) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211529) (lf 7305631313796454940698) (lf 3211529) (lf 3211529))) (node (node (lf 53328528793629) (lf 1117019159478976540) (lf 53328528793629) (lf 53328528793629)) (node (lf 103916399665325) (lf 17046683760) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510288929) (lf 7231790286609372577804) (lf 6510288929) (lf 6510288929)) (node (lf 3326265) (lf 1044925280483409956) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1646745) (lf 3473791) (lf 1646745) (lf 1646745)) (node (lf 12550774955) (lf 116559775957036) (lf 12550774955) (lf 12550774955)) (node (lf 7047159881) (lf 1008926170815397978) (lf 7047159881) (lf 7047159881)) (node (lf 8389533805) (lf 8560009904213916385294) (lf 8389533805) (lf 8389533805))) (node (node (lf 1204243) (lf 17046741118) (lf 1204243) (lf 1204243)) (node (lf 97318524526761) (lf 138550545711156) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134419) (lf 1044959918052671508) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 8560262109091584475156) (lf 2039929) (lf 2039929))) (node (node (lf 32437673631771) (lf 14362001436) (lf 32437673631771) (lf 32437673631771)) (node (lf 31339772813337) (lf 125358016593996) (lf 31339772813337) (lf 31339772813337)) (node (lf 14698569931) (lf 1130506872374657072) (lf 14698569931) (lf 14698569931)) (node (lf 3227925) (lf 8560181047596826542106) (lf 3227925) (lf 3227925))) (node (node (lf 12013838499) (lf 12080021534) (lf 12013838499) (lf 12013838499)) (node (lf 69823216705567) (lf 9150539935839179931724) (lf 69823216705567) (lf 69823216705567)) (node (lf 130307766132933) (lf 7010456379322219577356) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260743) (lf 8560136023695180660784) (lf 3260743) (lf 3260743)))))))
set_option maxRecDepth 524288 in
private def p32247 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb4089823d06f1462e1c88082a31338340dd8ec49ebb014402983789e3339dc78c81cd1eb9461e0108023031d46168c285a90b2e31328c2c9bb0b1e27328c1ca29178a077c4c651818aca1c328bfc5eb0d421bec1138616a2f7057c85f47e1807e010c8bd475b8eb61f828bec8e50b66239a3dbc8610f6d45ee2b08522a2f3068468f51778bc607da8bac03f008233cc6ac832f1b1545ce01f804120a145c67aa8ebf0342381a81dc2752075406e80d901e90172184405501b8bee406a8b7d16d1c1606847ac516d833206b46fe51458a1a4512421c71d04ea0fd41d347cb8666210c43087ca8f6b210443787b4a2d71ef43f3516987d60afa82cd0590da9459e01f804122cb0c5c1c7834ca2c7091c6ba513fa27e01928b0c06f00e60c0a8afc5590e192126424886f1011457618f8370a2b71d0c473515990c2210a8abc5610a3d1dc602388710ee203128aac40516311d86436876100c9454e40d81e50fda1e8a88cc4e7223201928a8c9f507fa284a890c065224208228a7c2d50479449689291230e214536411878790e21e1a8a5c56b0105448e0bb912290cb21d443286d4a293130c2948914a28f0794894d1290f1545168a08125228720943bec8730ef9450623b8550a27f449c3af513d8f3e07b289cc58b227144ee62585a7180d44e62ca859117ed44de0808140a26b44d489b8c170b1e315289bc5870b12300289acc81181e166c62650ad82de05223b4d0ad0ed11f4643787d0a2671c941f651318dda219e43788670da9209e4368826a25f1e6c896c8710ee144ae413912990da1e7a863c6f90a56431c30a48139026449e4398768a24b05e4891c0fb010544863d3875ea23f15443b1c0650ec620a288cd1190ec1447623d81650bba1544274911b904e44664368814832705ec04141918326009c0c8511785560fb23c9c3ab0f2615f288ac4fb084a1182889c37906e2044c0b6814aa22343f42c286790a061404140827d00654386212841d0a352076193832521ad1e5639086b121c11e4e3f587ef107114be3ca84c90bb6178429781d9103a21bc3c947959012202c4378861103a1e5429785df03b1443e39086a90e7943ee37e90fa8e5f1c8c397510d8e3e1cba885c86f1039214e34d84db0cba214c262480d907a2032884c7ef0fd5441e3e9884b90c2212a861c71d07f2430a882c71d062a0fdc1d3510381020c32880d0cf0cf1201643c8804a1ff03d406950fd8cde1b6c2c250fb827a0d8287cc4530c2943de0cf81b11d6d43d624a84b4a1e7122404150d9893213d42c250378e4a07d41e29037064a0c9c86c50f18ec601920fac7250cee0a2414581f4a1df1e7c3ecc86d0fb1214e4298875100d20ae41587dd90761f72876c4f10a591ece30e864c8eb71d6c3d9485790ae1972875c2850cf143a622084b4a1cf1b7c28e482f90f220ba872c07b00fe07c22b8c11302a115b62b6807f0ae10c2627b84f900650c161848079060942c60cc90b08c3317ac30c50e3892a4332870c40d0e79437e207873ca1bb098412d8608906f17bc2f9823c8eaf1d5c41b50db90ea20c286cc4a3094200ca86bc49b092e00ca86ac02f031d434e04e8427023600ca868c3e30d220ae2867c5f10be600ca866c69321211f062f6868d21211d663ac87c0a1971eec864c86f10910e761ce865ca18f212c430881ea18b03e418550c3862a0e9a3dec8610f79430611d86ad047d42fe1c480650fb61d8e42d8762a17b0c8c370811706e542ee20e8462a173010412d81fd043542de1b48398a16b03ec0fc50b380a6097416a823a816700f415580b2a1630574081812303ce42be3be90ad90e61e72855c111021e1b82854c319077d429e18b8372a14b00fc18b83230261428e29986e0a143046c28985810a09427e01f81730105427630e84852101187e2f7861f0cf1426e0fe8218a1330154211849508c1425e029827b04fa08f284ac5ed0be211127e0cfc108de11b47e14fc19f8e11d47e050939a9611bc6a644cd899a108c2305035a06a424c232841d0969424e24084b4a06b133481a50918e4a09fc33c508f82f6122c845508d892a19e2840c0532101422e029825f010542260868130a10f06340c783bd0b0619e2842c10d02e604c2841c27b0d26126433c5081847e00c4232453d8a7a1b8283fc17703dd41f602a8485010541ee1cf863f043541e635d86bf1f9541de155830ca0eb046c01e813320e713d40c750718bde41be39086e0a0db0ac4831506b869e0e62834c3410731419e83180b50d260ae2832c0f703dd418e01e80b28f4f21cc3d3505f84b6417a830c17703ed417e02981fd047d417607c8f9c8ff70b54029825d04811f8e43887fa8f231f8c43a8790a0b70fec06081d68def1c6437b84050e714166433886f0fc9415e38c83ff209240fc39c505580ee15ba829c8790fc117f62f486ed0d0a17f2828c319069d413e2f68606a09b1e2c4368774a0971c8c24c85848e6b1c7c3478734a0931c641ff817f07a209cc1d55047890e1c32822c187075d410e09e81d4a08317b4220860ea07f21ec81ec8750fc540ee18983a68bfb081c2fe50398ee221c4408439d90ea214a1cdc39d00fa0e6a43bc87910ed40de2c286df078907d62c285010a0600ca0f9c1f300ee07d281ac42308d140ce24684530989192603b807d0619191e32380810c91) (ReplayFast.packedGroup 6 0x234019521f82d20522883d10706b92dc61fb8b70a43b030435382cca4371d843ba5219862a43ea8d0c0c10d4e468290bc7eb0a59485624880c10d4e131a909c315075148460b7814ea41f12542e1520d84be0902905c07900fa07c2904c6b10e7944060c58189077a4402903c07b03ed4816279851ca40705dc1d052018876146a8ffc17f075147f61da8190a3f708548fcc68d0c1d47de03b8576a3eb1a2c22351f38d6619e28f8c3190dc147be1e28285082d47b604b80d8a3d709fc85451e98512479e1458308a3cb024483151e382ee020a8f0c42108851e4e24781870f25477e31f91dea1d3126487451df8c42189432f86ad23b343748ec823aa3bb13d428d51db83fe085a8ecc1fd0c11475e22686269043107423047eb90421faa8eac6a90906122c31051d38d52189c31082610ca14746279851aa39f111428d51cd84c208ea8e5d0ab067204c28e4c4330fda01928e3c483090a1c32303c6430c0d471604a80d0a3871c3c8e0c48b0e2146fe0858148a37b0f8420851bb822646e60b68148a31f09b4325484d84d20e62423c49109e2211c42690db101a20842be84cb039a14c28c6c17302611c6614283be8d9b0ffc38c86cca2db025406c514fa15604c289bc75f0f920bea891c1430f0e1d5288ec49521d31a2c8745119812a43fa889c09501a51e4e1398792a2231a2c220904e90d7136443550f98d12443286fc80b1069431e347910ca16f14dc2ba50a184d6192a17ec75f0f920bf283dc275075d41de135864ea0eb2024885852aa0d303d406b5067883a1192822c04d223140ee39191108f271c743c94853891a214a81ac26520f540ce191918c9ebb17ac86348799eba444a43ac03d20cd181e2f6860690e703b488e48718df243e2437c055206921b638e904490d71a7c81948698e46463a431c72121bd21860d7916c90bf1c7481d485b809244da42cc053229d215e134912290ab05b485b48418a66428241ec26520d120ee0479074902f03e483b43ab8e3a0eaa2fcc5e90bf1048e01b81228c2b17ac30a420b8072082a104c039041110d601d8434886700ec2194437807610da054c0350151029601a80a4814f00d405340ab806a02aa0a1c049028505060248140828b01240a2413f809204fa093c037024d030e02380c2818f011c06340c5808e0312064c047019108ae025822a845b012c1164229809608a2094c037025110e601d8438845f012c1174125806e049222bc04d08ad1166026845888ab013422a445b809a116a30bc5eb0c2d1d9e43c87668fef216c3fb47a990b61ea23b6c85b0ed91dde42d87768fff216c40b47f590b61ffa3f7c86d0fe91e2e436878a8eff21b43bf47d58fde1f523e6c7ef0f991ee63f787b88f331fbc3cc4821907a20823cbc83d0f2d20c64308856905b218442f47f990de21023f6c7ed0ff1206e3f6882c90071fb440d48018fda20023e4c83b0f911ec641d87b08f5720ec3d547f390e61fca3d6c8710f591b5643586d48fd721a436a476790c61b5232ec8590cb91d9642a865c8927200c24940658ece01923afc76500c91d763af80648eab1d7403240198eaa006238cc7eb0fde220c39c46cd87fe061c1d486d30e320eac32d86cd0caa1ce443d8875106215f21d3c71d074d0ebe38e83ae87531c741d443ad8e3a0eb239cc7190e7115f638d857c8bf717a42fd51a9809e46a28cbc5f1232d42b602890aca1ff013c87f511580aa4452860c053218102ce07c80b2a1bb17b486e50bb80aa42ea868c27f21a115c60288570a1531c9485444cd80aa133284dc25b2135421601f9084a13b098484e5089807e422282ec0f720b941b6047906c8477014c11d423d80a608f211fc053047d090e029824288cb0154232446980aa11a2231c05508c5118602a846088cf0154233473d8e421cf2120c053048108660208218878f1c941e345858e461612399c71f0e6502e601e80b8816b00f405a42038be6080a214c5f1085104de01f8136826700fc0994131807e04c206ac04f01a9036602780d88c4f17bc313414b80a2052a0a6c051029905460288150829f01440a740d7809e035a068c04f01a1034e02780d2816f00f405b40bb807a02ea09ac03f026905260288148827300fc09c46098bda1822306c5ed0c1918962f786248c4717bc31146218bde188210bc041042d087e020821e8437010410d421d80820872222c0430889110e02184428893010c22444478086111a225c04308950efe39283be87831c941e043c38e4a0f0a1e2c7250789182e2f6860a8c1f17b430747318e3e1cc28d2c7172349436639190d8a1fb1c8c87e483780a620da84ac043212944660779118a36f2054274511988de446204cc0990cf146d62d98190a3672f7456982f3151946c623285f1084a1b828d7cdeb1d42068478050258dc213f627e84ff00653ece8128fb10bb63eca812c5e10bbe40928d6c671235945160b0803b228946b6337809f219d46ae7f18fed06b23caa8d4c09901a5469e027805305d1469638d871d16c9468e2f686090e1e09948c942978d0a081c14b51a1891a1364263519f8ace1c428c5c3932315181e8238606a33b155c388519ba29617928ccc17903f1465e24184870851452e2b4914aa30b46144d08c010b26303a8cac16f02da1c428c9c70d0e1e46460bd8398a31f13d4370518d9eba)) (q (ReplayFast.packedGroup 6 0x1ec8cc513d8ec244f299ec68d05794cee11e8370a6730c7c1df504788961224823533784ce087a99ac48908954cce28d852309f24634388533189ee1c34364c48908891b1e29183430e211b0e31f87128a5b1b2436186c70fa2442c1af852d06f615143884f5d88a63d72997c721265b0c5c37051e78dbe4c3c8f383c4a65712642508444a087101482150a78632429a994c79703a9429e828834902e604ca427c6030a3d1f561c790a686c345fc113884f0faa0d82856d32102de052c856853506de1b82993c1a9039a4b02992d0ab26154c8e1648228a4f70cbc104509988ca118484c927aa643045c08a86e0a63f02340789063016a4abc068931d892a1acc918531b82d2052485286e0a6331ab4173531781e607ba98ac50d0202049a989c6270c9512fe25f8665096d454e076915309c94c4618d832107314c3e192828907894c3609183850fba1e0a985c17102654c26309822aa60f1a34304530581da205427284c1255d4c0e00380a6a11b111c221868b21194c063d6822925ff0b0c06852fd806a03a43aa52f781ca00d402481010eba1df497b52fb8cce19dc25d52f9835a02aa97bc1ad02494bd60818199024908161028436a5e714343afc41b08650bde3af87c905ed4bc632792ef80fa15d2976c08100fe4bae38683a0a5c301dc2ba526580fa499296ac65f0cd612ea918c69324614b4e0bc85748ee302243b852cd88e61d82965c08106154b0e18b8370a563199433b82b89f6f0584080852902851eae0fd805900b61ec43ee87ab045a0e1c316820a8c37144c370405d88d6017403092b125963ef430d8f99258603d407c8fbb1cea38342378475010a3ee47db841d259a110c28385191d8a462497084ad014e1dac3bf812501fe04040a58f16a59b11ac9658fbd0c363e6496180791f7611d47db847d1f7e11bc7dc841d259a4b4c07c84bb0a6e4262969c5ff088e158432852cd894e186c7cc92c31f7611f47df84751f6e11bc7dc80f91c1a03d473a808500f24b2c7de92b100c201742358537099a15bc2ba85070a3211043858ec5231212ec7d280a70d261dac3bf812906520cbc10f8f8aa5874b4c30d8f992562010c7dd846f08fa3ee47df826b20f9186e30d92cca56b046404783b70329186e30d92d525963ef4958846b25c215cc96192d28c374b2c7de8fbb0c3614dc95a52e986460c741cf461ba5963ef47dd84751f6e4ba42a9906725aa18747c8861b05e2134c73a82ed058e1afc56752e99f7617547dd86bf17814b9e3018446a5cb046437052e382020492970d2cb0a6e3ef20ffc1ff04354b7e19f8130a5bb42ac09952db8c06194296cc51902654b5e091800d01494b567df847d1f754b4e7db84751f754b46292856ea59f0434099436586ca1b82966cfb908de3eea958d2b11f7a4b2e23d8fbaa58f023c05a52bb8136063a958c06308d605bc0bd81751e2e3e9476292b125763eec237847508fa3ee47db8fbf20ce117c30e86111f220d649638563088e17d43018f8b065e07ec10592c9845a1eb43d252c79f7611f47df84751f6e11bc7dc92b108d64b1c961856ca58f4ac47dd84751f6e11bc7dc906708fa3efc30e8f9102de3c5c0ba8ec5020205ec7d2807d00c2018c23585070ace19442fa86031f160cbc0fd812704164b163d58782a5871074833863f088d4b0604280c5014e449c3b952bfa4ce029a95ec73f0e8e2f1295dd2b1256a3eea95cc12324fa050295bc32f02461e043b687a9014e003c10552b588d611bc23a8fb910423eda958cfbb08de4ac2959c06900e201f413d8287042e0c7401952b18a6e3ee2063c085018d4abe04680f101a54ab636e8374a557098c10d52a984ca0862953c5950b32265a952c1fb041608b42fa86110c9943ce02190f2802b43c4032878d1002050c00a8454a547038406f8f9ca5430224062529f81da038c7374ed3806e00ec01c8ed2a53b11ec6dd529b82e60d3a6b9cdb51ae6184c6de52998a16049294bc369029d4a5613a82cca0cf1204833529383f60822948c2a704314a3e1e88960a51b4a341e583cd129d4a3653a83d712e148361ed894ea0b70d9c16a920c87570fec13a905b0f220eaa945c74317b94a263928319078a19c437052478e4a491a943c1750271481e0bc92070add319e63385a9185d49169228bdca4c70c7c9315285864e0f12941c0f701754a060b5814ea4ff03cc06b527d8efa1e2293dc6ab0cf149e6047818ea4ef02540c75275880e1a9439c5273839a39d2938c3e106321cc433383c4a4df0c7c1b9526d84a643c2927c31f0816493c928526b878619b439e5269863e102c1e052678eda1e02932c0770615498e2048285078d49868a6854ca4bf1b8492ec11b24b71414015818ea4b31a441f18730a4af044c0a55033a06608f4014818ea4ab09c490e523b871e48ea929c13d06bd2d765ae84d916a94946205873ca49f19b41e3524d88221cf2925c3ff169149263488730a48f0c7c37052458e862f02921c077026549063a389d0a47f122c328523d840e1bb42fd485f879e217a91dc3170695218e3588862a4730c8411e523787f609d44365235871e1c42919c317071e0d22918c27b0cf10cce1038332a45f13cc370522d8ac21c32915c4910d4e132a914c6a90c4d489e1db86e08e9b1d345ed522583be262232ec7590cb9488e345904ea443) (ReplayFast.packedGroup 6 0x12a4219546b9f2e040485781991ece4b1c0808049006e3e5c03c946b024e0ca40f5879b0f3e1e1c3b08c5d06a60df41cf8feca8d71df43ce81eaa8d3023407880b4a8cf049497a81011ece50b4795436386c61b82a32c26720f9517689387f328b9518ea2f85e31f2e173428381e50f36518c89684a9018a3fdc0068519282a3b6aa31d45f0bc63e5c2e6850728c60314006941522a63b6c23a85191fed517e2f18f970aa6158c6bd8d7f02ba058c0ab8edb1fda3cac28a810b28bd518e3bc912d10061e6c272806103c9518613683a2a8bf0d940a6545d895e06d42198011014d4b3602692cca8b700740118082a8b3006c0108082a8af0cdc37052d7a24e4b5aa2ac4af014d514e03b807906c60cd41cc5451a6425082a27c41f08895136026841b2391512e19b821aa89309b432654478d56188a97ac15d25e9511608d84f50329510e1a19084a88302440498678a87f14e4a16543d8a7215baa1dc03703da1e743cf877d0ec20024092482b8aa220ac1c554398c061112973c48925cd07f612d81fca86f130c0625435839a4a82a19d32102954fc601b93f0a86300dc0b0847b27e150be1568304a5b3043496c40a9810a12ac054542d82de495aa15c0f120c544ee01e80f7010544e61f29248a26b10842244bf5a27244d489d859d0b422fd289cd139226946168c2942b285a16ac2d38994a85b50ac4d785ad17e950ae2cc85910b2a264aa14c46b00f61fc497984a70169509e2948140a84b016402d8707071220ac8a0542382060cbc09152db89124b6a895d12b0a9550860b78539029549b601c815b009211fc936541f82ae04240e09147027d507608181a502c2142ca0dc1252286152a08bc53f022e052a8d4c4cf2351506612883570709505e2698460a0ab01ec82a527d89a6444a3fac4f30aae147a169d27d024900163fa90f1000a115204bc09705a60352a0ac1b1215f07948578124a82712042698820a82300ec23b90f0a81f0224061486190c237440ce8ddaa7d74fac0d9819d1955503615c82bf01f202d2a05c5291a394be607292f8a8132ef43158bbea80f0254867536da7a24db29fcc67127f150161c79376a807014402992aca8032d141fc8b24a7ff0ffc4ff53fda7c2355c6c5833119e14fee06f8cdea7f30afc95582bc98b318cc62c4b0d8c262c329fbc15518bb040409f4bc98c662f22615c5ef27ee31742188c2b184f18ac61353f78c6e18b4612843118bd4f7e9ee8db108ea36ea8b1d3df22c635929fac33125254fce0b2815d19f94fc6878878102494fbe07893ed811a03429f5cd2b033632da9f4c0e527cf021c05252ab8bda17cc95553e582d2042c09953e386b22baa9f0d3e119e60cac67553e1865a0cbc6ac529b87364a6c1d053df84a609346a953dd88fa11e46d6512183f644829edd3db035e067467353db99e6066469553d5a7aa1d729ecc0e501da32fa9ebc7610eba1dac96bc77d25ad4f563be81289337266c3168998a7a700dc01d8cf6a7974f2c65b81ad19e54f2e0d793caa7a3008403380b4a79f277c69d53cd868a4dda669c04b008e334a9e5c1b3194d0bde35e82f69acf359c6c482491ae9359e12b824d1acd4e1e2419386a79335340cc8d36a78f33e42948ce4a78b06640819144a78701e403b83a2a7830b1c67153bf80fe02041d149df8bda277a9dec15702ba346c9d68cfca77705ac0f74c6182e204e262ec5ed0bde318c5fdcc5d0c5631825fccbff17f618b45fc514d828245342a553b9821a04da9ccc62b17a9277e4ef93990c6e26124ebc6330c6e275a9dbc8290aa14ed6844806913c54ebe0cd93aea76725e44be843113092be65798af908622bc29d6c16927594ec689680c2a75f039404381c1014a1da63b481e4a75b042c0984d558d7e35529d5c46f0eb94dde2f685f326ed4ea63168633191d4e9e01380b4a74b34a4691832f19cd4e8e2fb8d48a743055c0a0539f8fee1e329cec0eb05f94e6e02680491a25311e2c68b98936726d431689b2988b17b42f78c470c5a31129ccc5ed0bde277431689d8a44b48945125389a6de4e229cbc5ed0be6099c10d539584ce0aea9c9d38f1a914e468639094a71f17846d6538d8bc236ea9c5c5e11ac14e266a685db1a9d4e1e2f785f10a6e119217bc2c705ed4dbe2ef85e11b7140f61ac8d0293c700fc9b749df8bda17bc4edc9db13c618ac4ef487b82e604e21d4c87b207a0ea29c2c5ed0bde01b4035864aa70735440cf81b126e234ec67f806921114e060d881b5194d4dfe9b58712a6fb4df4656819f036232ac9aa8ca6a6fb06d40d481bb1a3e4d546745371833e4dc29bdc23f05cd4de66dd86bf1b114dde132821aa6eb350c69e832f19d141162619044a6e709b41cc53719a7606c40da8cff19864dbe086936d811e433a9b5c5ed0bde01fc03e864aa6d31a4488647b3890a1eca930c39907460d4c37f926102854d9e3b1854aa6cb197c33382eaa6c711c420d850d08b215343fa8828a6c31a3482747b384c21eca9afc41d088d4d763fb8828a6b7097c11f41fd83fa085a9acc0f920c54d5e1928289077d473631391cd0c412b5e27084dd15ad4d560ba9088a6a703e425c535181ee12ea9a7c0fb23314d36278857ca697099410f53498bde48ba438c5eb10e14d1e0e98e72a68b05ac0a553438dbe16040fa83c6a6831ae4262533fa5a6))) (q (q (ReplayFast.packedGroup 6 0x40d421b8ffd0bea05ec3859489091619349749348840b0e34a3e8f2b048a00bc1118ff9040a0ca418e864322563b6c1a792e71fee40d47fe817b23bf1c2c1d0512b840a0c746bd8d7f02221b8281ac52900c6017c98a850d0ef61e043c287e30fee206ca4a854a8c87088c1c6802d0c850816111838d048a00b40178d7b1afe08147ff8253049a3f3c7f182170436523411f823b21821a348ef827b073e0af433c807f0962110a102c2231ff20e34a3e8f2b00c60914016802f1af635fc3fe8ffd0a5208142fa9035047e3f8c1238fcf25ce3fdc20d90ab1db6143421b87f10fc61e1c22c82251f6d40e69ae854aa06b0e348ef839a840b51f47958245005a00bc6bd8d7f04363f3c1238fe3047e18448558edb040a52423fec17b0e160e7a102c41b00c614a422c87fd0efa1fcc1024643848a3ffc1268fe309ff08fc8608620844709141c6802d0c863ffc1268fe30476094c7e792031af635fc8558223042e086ca46868d04f61204a3882bd0162516a111cedb044609141c6802d0c863ffc1268fe30476094c7e792030dfe51f4795806300b600bc6bd8d7f0652515c27f811b1ece40d47fe84830ade516c23085cd098203347fd8e810d7250d481c84e6a06b51f4795806300be40d403d84811fee3fec28693150f0a206c2a885dd03de3e5a81ad47d1e56017c02d824501fe00bca2d84610982033474094350eea1dfc28581268c87480c11186ff071a51f4795806300be091400e802d005e35ec6bf84850e164f148558ffd1fc63b6c1238fcf25ce3fdc28686430c7e40d4a258329262a1dec3c2912d103644ac2a646439ffa51f4795806300be016c0138023003a00b40178d7b1afe118c23284c10a4a13f42a686e109a6208c08c8e81225a190a901c223071a0914016807f02f605cc0bb83971ffa3b6c7cb9203278a177c7f192b329014f1630e823ea56700bc37f8027004600740168d7b1afe086c973863f1fee11949e284fd25ca3d9a901c223072e0e34122802d1afe3ffc129824d1f9e3f8c10b821b291a08fc11d868d04f65264a384223871a091422e8edb2406088c7cb512ba8fa3cac02d802f1af635fc29284610982505c3708e810236190ea1a8f6688bb35ec6bf90aa8447190c7fe838d048a009c011801d005a00bc6bd8d7f044613f422e912b1fc608fc11d861d1ffe1b8412992e9063a3f3c10b821b291a4acc346844329330af4258861ea257190c7fe82230a4a51f4795806300be016c017824d048e3ffc7e792e71fee14342ef912b29251176122848508ba3ffc11f824d1fc5088e1c6947d1e56017c02d82452932524c3cd879d0f0e1df4111807f09020e7c7fb8329262952662ee8ffa844700bc23084c128fa3cac02f805b048a03fc01694171d023feca3a85dd027e07ac3cd912d01920b0c111949784763f8aa49c1ed03d606b4a378e1e8c870e34122817b07410e361c68fcf048e3f8c1b38ff504a63ffc191835329261c2c3218ffca9270e347e782531ffe0c8c0138023003a00b46bd8d7f29264094a445493a9263ff2a4ac0630836115421984d91ff5524e1a9838d1f9e091c7f183671fea0c8c321420580c6017c98a850d0409190ea3e8f2b1af635fc85586e11db6046c7b381cf0c8552467fb948f8912111aa44c17b0916498452fca5f0ae90e361918d7b1afe0e34a4486e0a917134c06954899ffe09347f183671fea0d4ca3e8f2b00be091407f802d022213fc27c811b1db63d9c0e7813f0f121e343be87ff0c863ff4a459489291b085c9b0821aa91705ec031805b005e121c2b784430b9a129c7fd86b909d1522619481a50245190e285947d1e5603fc0d282d2871b0e34321526182f61c2ca44438d9af635fc8558edb06a600bc1949457071e0e3427f84f902364b9c7b38ff724c23ff4a44c48b0ae54986a3e8f2b00be03fc01793150ef61e1c7db813f1ff2073424294171d01190e6bd8d7f21563b6c191835328fa3cac12280ff005a086c30186e11fee13fc08d8f670c8605ec0bb8ffd1f2e14340cc81c105a5190ea3e8f2b00c6017c12280ff005e0e8c31f870b0c863ff4232850d1ff214a493054878866387ca42c4a7290703dc05a5481848e3f3aa2ed45d1d0151fe07b9062a8fb35ec6bf9320a8f7034c7405479894e12ac05a8e1ea8ef08fc7f15475838e070c79581131ecd51ce283850d08863fdaa38c41d0902110aa35c4870add519e07484ab014d517e2378454a28f055c0e091470281317627a858485a705541698c5ca8bb0b8c7fa50e98906118252fc5070b9a178c7cb945f14be43a4a338e1ea1d33fec70f81b501da3fdc23a945d21d1519e7fd85e31f2e06d4076945f0aa6173428385191db6519ca31c77d21d31e740f64a5f9af635fc52f8f6728c651b252fd46b0bc63e5c7fd80ed0e66517c2af85610b9a141ca1f8f2b28de505476d8519021a023c7fd818f21d216cc2c184b50d26418c03c86511ffe1ae45318a5f0e7e2982a37cd7b1afe071ca36d31f1d0151ae2f18f971ff603b4399945f0ac2158c2e6850728d23a04a318f67287e3cac0e3946b1fee146476d941582025052a35d4691d023e5c0e3808f01da173423a84a928d63b6c086818f146e28e42d9873f1475518e2f18f971ff603b4a2f855f0aa6173428381c3033e0794a31879d0982130c3f98ff9104211847fb841908ea) (ReplayFast.packedGroup 6 0xb489d80f720c605e40bb8875051a3ff47f6827b065e049c3bd87810f0e1ea49498fe30476425c1a9861d1f6e3fe21cfc02302263d9c0cc81a11f2e387c0b5913a870701ec2358485091612247fc8ffb1ffa3fdc0b0806307063caa031c48b1ffa12247fb84851ff2106c7fd846b00f6009c29480630fc6517c26084c328f50e0e01b8057004e35ec6bf81131ece068470f931f016a3a0425380e32899051e016802f009a012c1c18ff91fc6051c242861d08c90e36a368e1e870701340258ff9278a3f8a10ac0ed0332057402b80ff004e14349f8804d008e3fe4a458e80817f02fc102d47d1e5502fe6bd8d7f040a3fdc05f84751ff502fe6bf8d7b017e3fe41028ff7090a3b6c0aa8049006e015c011802d042a0e0c03b80db0eaa1d843c3876b071a088c7cb913b01e6387c7fd8e8101520a343218216871b009c011801d005a35ec6bf870b204a52241a984fd28ae0e7a1c1c155009200dc02b801d20fa0e0c3c6904d21e10e0e0bc8f9702f6088e242813b01fe00bc29b8465282e187474091ab28ea04fa10acd7f1af602fc7fc82051fee121476d802d1ffa14341c685f5042a085c1118fed086e18042fa850d090a0554024803700ae03fc013802f1af635fc1c184390fe21fcc3f68787104a1d743c293150f1e0a8405a90990a4a050c1c0854c8f1f387c22cc0e91ff50e0e01384a7016a0e0a21bc50d02aa012401b805701fe008c06d875500ca43c49f8878710361fb43c08439262a1e3c7cb81ad1c3e51bc7fd813f0bba0e042a842238bea12140aa8049006e015c07f8023044601949f887ed0872129c21b878f1f2e066422c81191ecd1e3e03b913b070511666bd8d7f03323d9c08d86e0886f055402b8027003a41f405a81771c3e4bdc7cb4215871a17d476d8d7f1af602fc7fc82051fee14340aa8049006e015c013801d06520c7410a931506961e043fb90f10872036c253907d016e05dc70f80e51f2d0e366bf8d7b017e3fe41028ff71db60554024803700ae00b410d8329063a4c543c090f10696088e00e80db20fa05dc81a4205804e008c00e802d005e4b9c301830904360c7437040bf9db6009c011801d005a00bc3fe82051ffa02fc7fb912b25cd02fe2948155009200dc02b80ff004e00b420d850d04464c54194821b0bea10dc3f887f30fc61e1c05f875c844714a4024805701fe009c3bd87810fc61e1c87880bf88aa509c06d84c1017e51ea102c7fd040a3b6c0168d7b1afe122c1118ff72162116410d838d063a1e3a858c3530276008c00e802d01b6020c0bd81791fda46ac7cb83570476037ca2e44598bea106c1a98155009204ec01b8057005a1d5403287e30fda10dc28390b108b208fc8ef91aa88b3122c308863f08b214942b950b186a604ec0bd8fed23560d5c11f823b1fea184417184571d02130c7fd47fd88e211b47fe82231fed081676d8155009200dc02b82051ffa122c1118ff7083642c403287ed0ffa17d428784368ffb00b43fe821aa163008c00e80db010641360bc90359f2e03b47fd50258916012402b80ff02f61c2ca2d948901b6149489147fd863a3b6c1028ffd1af635fc1c6878f86960c740138023003a00b48129260871b0c740138023003a00b46bd8d7f06121b82111c02d005e35ec6bf92e70c06086c18e861a840b055407f802d005e3edc3c4877d040a3fdc97386030a0e086c1948126840b3edc3c4877d02aa088c98a85f50652086a031c1550092015c01384891ff63fdc97e94291c3d015e016824500c651f479582051fda094412c8fcf1ffe015c242848b09123fe47fe8ff708ba3b6c81a832906fa086c2fa822280af35ec6bf90ab00ad0e0e70f84ab1ff5015e1028fed04963f8c122802d1af635fc02b823f047a0c8c37082c306a608147f6824b1fc651f4795805f00b603fc6bd8d7f023642f47b382e31d020734a07904d027d088e286841b1f6e4e7c21b4057805e08147f682511f9e09647ff838d25ce3fdc76d824b1fc651f4795805f0c2218747fc80571ffa40d4294838326c5015e01782051fda09447e782591ffe0e349738ff704963f8c30e8ff9083600b412287fd043618fc3088edb28fa3cac02d80571af635fc11185730ada05e42e68f9721621b8408d878ea16308147f6947d1e56016c02b81190f1f3d9c0cc81c1283e0df48584223840a3fb412c8fff04a23f3c01682450436180410b824b1fc651f4795806300be03fc0138023003a35ec6bf852509fa116411186e110020af408c878f1ece05040e08f97109f05e489d47fd840a190a1c6c205071a190e18e834a871b008c00e802d004e0c241028fed04b23ffc1288fcf048a086c3018520844700b413d823b06461b82102c2231ffe094c7e7802d048a190c10b821b0d1a0e341268fe3047609ec15e82052222009c3fe884f00ee02d2427c70d073d1ff61228643071a4642321c02d04463ffc1298fcf004600740138205061235ec6bf94568447008c00e802d004e0814184838d048a35ec6bf90ab1db6088c7fc93c51fc6091c7e794570ffa213c10d422384460ca4122838d0ffa047c011801d005a009c89582048447047c102838d048a088c7fb864300460074016802722570c2428e4643891235fc0bd870b29121ff4974834f2692180c326422381fe017c1028507024e1e043fb947d1e56018c1228d7f0836)) (q (ReplayFast.packedGroup 6 0x13fa21bc00f1ffe050479580631ffa005c76d8459009211fc02b80ff0a164fc221ac6110c2651da160d473010a129c05341419e5601240078fff00c63ff423f80171db600dc02b80ff005a05047fc852903623e5c16080db01ee03cc96687551c3e3a047fd87750fc61e1c26180c708b6050c161861306a6525a160cffb001e3ffc0318ffd002e3b6c21a807f058110d623f80570a1610da0a0cf2b004e050403d84811ff63fdca3c843500c63ff476d850d0092003c7ff847f002e00dc02b802d21e21d743c087f3262a10e419485f50bee086c7e74437809200dc1cf84371f2d0e7e076839e886f012401b843526ce17340f844359af635fc1c6c0e901c60e320a0cedb036205047cb439f8bba4d9a0a0c1410a4a3cac160c049001e3ffc0318ffd08fe005c76d803700ae008c6bd8d7f0a1606ec70f931f22763a040bb8fed0e12153441490f101c63fea0a0cf2b0092003c7ff80631ffa11fc00b8edb006e015c013802f08c213041608141073e1d8440a94171ff63a04a3a8f970376173c70f948509c90e7e0178222858300bc024800f1ffe018c7fe847f002e3b6c01b80570f1a43c4111d4171ff6038c7404141805e119423086ab09823cac024800f1ffe018c7fe847f002e3b6c01b805701fe00b409f8353282e3fec74080e30eaa44b406482c30476188a031c017001e3ffc76d803700ae03fc016802f1af635fc05f8f9700c63fe42418ffb01da11f4111839f035a3cac70f804928de1d548968787028204fc292835308c2119426086ab0c4608ec16180c928d9088e0078fff1ff611f405f8f9701da018c7fc84830a8a005c76d803700ae00bc29b84610982088c79581131ece134c740804728ea486c950422381da3fe401b805701fe00bc6be8d7900921d5487893f10f0e1e0409186ef282e3a04a3a8141027e13b437e852b06221faa031c0631ff502ae309822e80c7013402b800f1ffe11cc00b8edb006e02fc7cb80ed21e21e04966876b0f3e03fc017822300fe01dc0b7817b1e563fb41608ff703624fc4055850700c502ae05f8f9701da005c76d80ff005a048c194832f1f9e085c14680ab1c3e51bc2eb81e485833b6c01b804d001e3ffc2398057002e03b43ae87f3004e0b02111cedb006e01340078fff08e6015c00b80bf1f2e03b43ae87f3004e088ca2d84871fee0b0620d9479086a013402b800f1ffe11cc00b8edb006e03b4878878101fe00b42fa85f71f9e086c19481b10245088e02b800f1ffe005c76d8037017e3e5c07692cd0f3e01ec11185cd0582524c79542c18b9a02fc7cb80171db60e7c0f64223809a015c0078fff08e6005c76d80bf1f2e03b407f82231e560e7c9f885072879088e0268057001e3ffc23980171db600dc05f8f9701da43c43c087550f0e088c0a3c1471ecd088e0e092f510b6141c96841478232046c6bd8d7f0dc102fe2f181f280c7129c22140179db60554102400f9db6008c007801702ba05847cb86431ff9005e0078147058202fc7e78edb006e015c07f8023003a018c00b8ffd0916190c7cb822301061fc406d80f10a4a3a047fd9475086e216c79581130a763d9c7fc808908de486ca1b44378f121e1c3be879b024a079428385cd0aed088e01186431f2e122c0a3803700ae03fc016816f02f63cac7f6832f02461dec3c08783225a1e1c3d687a90fba088ca0c8ff91fea10dc27e8353216208ec87882c305c63a04a3a80c9089e216a27ec0ff1fda015c98644379fc646ac952401780c6051c1608edb00ae03fc00e850b024a1dec3c087ad0fee13f43c284a7086e3fdc23b941125e610e42198ff90bea005c242907d0f6619347f18611045a40d43c7c16b02ee46aa3c2cedb0582051c007850b274e13f602b80ff01b613f221bc0ff0a1604943c2881b028e015c0118ffb286211ec07185cf01b603b4740854b21e63e5c292816b1e5614a4a098ff880c70b0405f8fcf1db6018c3c786ff00ae03fc21b40638dfe0b0405f8fcf1db6015c07f81250f061f740318ffd0e161ff2031c2c101fe3b6c092878510361bfc031855108f63fea031c14705823b6c02b80ff09fa018c7fb80bf0582151401180db21e6213c0bb85df1f2d018e76d80bf058203fc09287851036151437f800f004635ec6bf9141109e4c8479585df00c63e5c0bb913a909f3b6c7e78027004600740168fed06a20cbc89589648ffb3fb4197838a8fe3297c2b9400f9db635ec6bf800f02aa4c84795400f9c3e116476d82c11c3e003c3f884ad1ff51fc607f81250f021db46bd8d7f014e021c7b387ed82364b9227ed4311ff5003e76d800f0f1d051e02481471e55003e28382c1017e3f3c76d805701fe00bc6bd8d7f0916143c7fb8447088617d425384fd0dfe4c843858f2b1fda055419781230f021e0c3b687a90fba082c1c3800f2162029a27ec4a7058202fc7e78edb00ae03fc6bd8d7f26423cac0aa84fd02f205ec7cb8fed01ca4ada27ecedb1afe35ec24593211e56055425382c1017e3f3c0138023003a00b4a2d857301b613f4370811925d23d9c7f68087257e508a21bc70b1fda0cbc09187830fba0e2a1c1c17b28c10b0676d8383086e0b0401186430f1f142c7fe46438916213a1c1cedb070610de0d88f9687073b6c1c1839f1e5602fc21b82c18376387a15bc2b70cce0b0221bc1551f9e015c07f80270046) (q (ReplayFast.packedGroup 6 0x4bde3de87d2a5e7042c0a552f189324332974c03300aa4a8a32ec4910cba4872972d1d7261d4b8e928866d0ff94b8613f93388d4b121423045dd8d4a03042ee8738a5b70c7c1e251d7805200b40c751078df6089c883862b22fd40ce40587bd0d3a030490e82cf0d7e08848eb84c886270c4c1e691fe98b318dc62c4241a066090296cc15d287520ae0b3882aa59b17bc370400180920002880c725220140e633990388fe711dc3f950af82ba42ba961c15728294b069c386e0886f058421b52bf88da513295bc513266146c60af930ca28f01548d848538d02214a084c109228d02ae12680aaa567037499352a782164c6a952c48b25e10d8637d8360a0830c5482052a38d5247326bfc47f1afd31560af8c54a53f057ca11401781c6005a94cc5ed265902a607180a88a5712842955297848e4fd2949c16527794a460ab93aea51f00f49b6528b81ba4b0293dc24d2611486e128927aa41b1d2494543cb87964a3a901c58b254d47c61ec920c854f03e41534ff9890a3fe27f1c2671fc51ece1f087b2a3bf099c96d51ab891250e28c8c2472525451633093f8a287066c9f45141871e4b0a438c69f10e1031e06e80c6a257098c948512381c64a8a85ec0ef253d42ee0b6929690b3097442c48418842210240bc269102d1f0e07082fb27621f0a858c08d2855426e0b892ce812f03d404b509789024d7a410c4811041413624090baa087010484d504184e60fe41d350398fda02740cb47fd88164ce218ec31d0ff940d60b0941aa04b122c2bb419384d2064a153c263054e0c327fec26b0ca11fde43287cf06b9145e0b992dc802b173c3fb40058a2e1b82000c015000a00043c681429ff318742314ff78d66135a7f1c603043535fe0b387090aa1002e01d87ef0ec2002c2194d7d81f213f26bcc0f5238931561978128989717644c14bf7a3a6191a52fc1c3281d26ee0ba92d8935f197c33682b8910308544e289af0b3a273242dc09d013619e2427c17525b91ff618d80328fef11d428484a90fe740e421947f18e4a47c23f5c65b0caa202c42584c50d7218523f1c17103dd0bb603d92e085cb0bb433682e4859b1a7416647b3a152199c398478f8b0a13ec2e4478b9c86069472646f7a0861e6444186f688b3116425a478581823a0a3b4c3d312e51d568fa84ba896f12dc25d868b26bd1c6618f87188ddf17c42f684468bbb17740eb464381e6444a312c11724ae16122eec797110115360b88133259e04442c2452b805600bc280818d0b0913fe07b84fd811e418a10ac2150b0e16342c589ba88bb271462585ab1901116e22d89b10b4e265a22dc5ad0b562fda22cc69320c612fa169c10105a5085610a89d30b2226c210ac5990b263152102c15525c5051e0b68369029104fe87888290a9d015e069814f0b6a07da003c2051af635fc003815521563b6a003c4591fda08542928007010201f40a38ffd0fe21bfc09d807900ae03fc0138d7b1afe116c13082671fc646ac7e790ab0fda07ec76d8f67065e0e1c3eb8787260204fc0e68e8088b7085422c8525000e020403e81471ffa1c3c3f84459842a1494003808100fa051c7fe8079005e35ec6bf825f04da42ac7f18fff1db61fb47b3844f1ff21894309845903f23e5c0cc898688b33d9c76d8fff0bc63e5c7fd81990d722772227c461288e11921cfc4ad0376029e04280a6828f051c10a85291ff200bc00380810a4a11847fd847b282e3a04260839f009204ec02b80ff039a4a843ba878b0ec204fc01c8fcf04ca096c8d544398c8e10d6345904081570b2405540a781ba029a1c6c2a10cf1085610a8f97000e0b0603e807903dd08560a380ff03824e843c3879b033e055c2ec81e682831da405340638906020a00bc089286d001e22e8006801f4ea45e940079ff63b6c0318ffd0a1605040898f671db606940a0821502d60b040078fff00c63ff423f80171db6015c07f8027004600749f88125009a011c003800b0f023fe4740876d0fee03cc04184811fee519ca434215858205040898f67001e3ffc0318ffd08fe005c76d805701fe3e5c0cc8ffb0bba0e347fb850d042a45149f880770dfe1c240258fed1fc60dac1d0438d82263d9c0cc847f00ae03fc28593f1009a011c7fc8e810a82504a160cd7b1afe0e347fd42238e0615420a0c00f1ffe018c7fe847f002e3b6c02b80ff1e5601240a082231fee14349f882c10a523fe41cfcffb01d2038c70f8e8109a64aba160c47f0e0610da111c1411e5601240078fff00c63ff423f80171db600dc02b822305823e5c285839f1ff5088e024803700ae03fc01785250a523fe42408461044613043b093f11ff620542a39473094e1392160c141001e3ffc0318ffd08fe005c76d80ff004610d47fc84810582387c89d81770a163fb43848436858310d47fc848102823cac024800f1ffe018c7fe847f002e3b6c01b805701fe00bc21c8fed02ee516c06d80f30eba4fc47409127058110e623f80ff0e12142c21bc1252286153221ac1411e56018c7fe80171db603fc21a8fb70f121df494c44359db6003c7ff801700c63ff4795804908fe00dc02b802d06a610d421b8e1f08723a047fd84c301c6116c4008064887300b40078fff06a610d40a080631ffa11fc00b8edb01fe10e48d5878f07320ca4957812309821dec3f1845a88730d4c007844d005a) (ReplayFast.packedGroup 6 0x325262ccc5b18c618b462f4bfb98b22feaa77cba112fa16645cc54afa95e16ac2c88980a9db18cc3158c96a9d7158438854e980fe01f43258714a9cf120c23254e5812a0632a71c5570b85499e9338204a9c302540cb54df888212faa6ec80b099544861239120a9b7021406141fd854a07f2a6cd3210291535e2438043009e03d40c954d5855635f2a69c3e1286153460b89088a98b0c9c1e354c3817202ec97e93bd2506009c03b813126bd52e670481bb1d8117d6a618be50bea43e45e854a9804e1b8e03b81308d6f089c5ec45f5931e530c5f286b7169e5314a5c8b0106221b8c2fa94a90f96496454747cb87ae1f2aa62d4c317ca1adc5a783e10e6547ce14291f28d6f1a1c35b94c317c952fe2d18b868d6f1a1c8638b87131e1adc2d18bc68d6f1a1c4c7871d17be52fc863910d21f22e1c33d869117a22a3c2f48273298a028c3f386b7091e12345dd85b1172953161e894c4a99f44fc8a154cd8a4613dc22254cb82024fc2418c48f1061420e3919082a62b0a2498a54a38dea528aa64c5ed0fe1308633f8c20a47b1a1491e54c780f219423e5c685247a081c3e554c5901a28aaa61c74b17bd53061e683d116022f9489c8a8ea97f0f2439954bda1f22612a5dc5910b4e302aa5cc381160152de3a88bdea96b121c2b954b38b2616a45bd54b18b0e167c4c054af9772164c4c654ad8b3a2e12a55c59f0b3625e28ffc68928f147de03d91f6901b0c541fb91fe8f7f132440687be95732bec55c82f314dd210e18a8842a9532f4431b8bdea573040495c54a7883a1112340c68115392a5e2c585a1152d45360ad914c9107146c28e843f1105525e28e85210abe111295ec1bf036e38325f5c4dd09c22faa820c59b0b3e2672581c4e116051a1e3a2873f0d0e2f72441c12f01051d5e21585208d0f1ccc34392bd0e7e1a1c1e483f9208216c4a5390410e7e1a1c37985b117720fe44c68183292e194e88488830fd21d5c27887390ca615f2a53d2131772060c4c650418e7e1a1c379831507922e4c820898c8d0f1a1c3a294a5976a431c5c0859713111a1e34386910e5d1a1e3a2874707922f042d88686a92f16d45d65041a92e28a2343c745218e43e45c78bcb15122e0435185e920821a1c3f354a38d461ce2a50c0ef0eb90a6e14d82a90cf13bb676281b71dd949561799254a93f1a2c86b949f00654cf613f933ca93f10f425a475b818248aa1d3c5a716f90a6613a83d101460bcc1d3875b0531526e0c18a4aa14f0c641a7810d214d07a6016818c83cf079c02c81e8a6134c840a85059a612207a436d49b17611a1e38e8273091a1a1a277c3f7062a1c742778187293a15f432bc65b0cae4164436549d87ee0c540c38658a937164c4c143ad87a209cc34183ac8f6b410c1ba467d8cfa0bcc91e87b5052d520e0479482a9331d145e35491930652442d48b7ca923431ca4854978d4605fc1ff83a90e71525686e8374a927216c0c65053a0a620faa48cbc50b56260aa2fc49128bd44a639e86af0b8505168948144991b19b415e4b118c6e3232585c67d10612c165828b1109b62c2aa46c0b925fa024c2c2433b86761b82a45c72309f64cb2a44c041007e0d3a979c16925e5521e7cc8f2d038e3a0aa26d0fd289a161212dc25b047943ae39086b121d506260c58189219d4b2e03d92caa90b1c843589082a84f509c1e3544d8a02140ca268678a853216ca145481837237da865c27f0ff94096812848b219551f63548620a8f7121c22554798086010430754779c163ec42558faca8eb126425d49a38b4e16ac4d1542784fe0fc21d6d427075951ce18e86e0939f061c0bf89cea8e34f943ea546f871e1c4aa36c3c707860c641f8546788fa1d82a30c1890b02433c92352538dfa494aa2fc6a71061517602980550c4d204e40984e4a25f44bc0f24141810e03940cd81408c171a2c30547b1a15604da00cc7b10031513614382830065512e34285f8a88f13ec370423984720dd2a1ec36705d550ee0768108a19701f43284a538306294a30bc2cb2196185aa1cc6a90c45196638e88331072219c8848659075d40563b09304908f114c42388709dcb40547725437850608d4101530fa61e065aa1ac041007a0adaa18c02b005e0632610c6810cfa3082a15c02f032d50a63f68196a84f1b444185423a78641faa0fc07d00ee0c0a343c6871061506e1348302a833044c0a35417883e129280ac50b0a1e4052772cee50a123ba2a0ad2f1258d50460b992cea81f09fc18c83df078947ae1ef91eaa7f313bc248857c993f327c64a862d1935327631b8c9c896312c42598678a7eb030474353e9a4ca4d229e2d44101694ef607c80baa763197c33584b4a75f09a41d053a9890e111a9b1c68f21e94d7e9af81b126c54e9e31f86228e33102438c50d5805643529d0c41f088547be8f783c0a73f01ec9b6c07f03dd4d8e9af81a51ea9400676e850b200146268c481b1036a37729afceb1033e3afa9aec25f0479052e0b7814aa69303ec0f7533184d60c32993c09d011e12ea8e6c7ed031d14168e6866b0851109e2138504a6371b7c1db8584a62b0c948eb83c6a1bb437411e42998d060a6230cc69f08a6211c30c530f80561412986c3a106994c26425861884670c7c93184fb0316140443c823300651ade3db88310d6e0a6297ec08f01710d76113835d0596))))) (q (q (q (ReplayFast.packedGroup 6 0x19841e4873109c601ac134825f134619c433482e905ce00fc1e486690cde19c436e8661175e0f14086910124ed268e33083c90e620e4433886dd175e105c1df49018bea2f8a271c1730cc20f24398822507221b7494d83990e1a138c033803f079219a433786710dba19845d783bf078a429c88085570ac21712271c22507220f2436e929b02e60e6433087310ce22ebc1e290a72302240c84f42258ce21b74330826d2abe1c2c9c2936b2a6643cc4d18731044a138c283890128220f145d7cb4f29e62f92480c26d2abe1c2c9c2953326d643cc2f685ef231e471c4d1822509c636846ce85070db64f942a18d0b0a522eba271c6db0a362e8a112d55f134609b41c8936b07320ca42f685ef231e11ac9c2953321e654dc38585f3047e1b6c36e906b22ae08645d1828d0bda17cc90b8ca11b0e44ac337866109724f4c1c885ed0bde2cb45e88bd912022f7c5c384311b5a36bc6b68cf71976138c1128c98994332845ef52179b42366c2868cf299431afca9f4c9982c206e49eb49a384da0e449b58399065217b42f7918f08d64e14a9990f32a6e557c38585f3047e19bc36d866106860d048ab9565061a205c146936909722e8c6508c99134655646194ca19942169c6174c998bda268c64c8c33086236bc6d693d30bda326461984e3086235b467b8161242d55969c2953304da4dac879955f0db654dc1c883990686455c3858bdf2a7e1afc6c38ba2aa7f36e46d6956519f5361ea9f8d868d6f1adc59655678bde2f62ab2c50d1745051e0b6945b028d558e2f685ef231d55861c88b2caabf17bc2f6826d0722193403f83a0a2f345e4aaec1ad0336339aaadc26b2a0954862f685f32a4155666b08caf09563572aabccbb095a36b2aaacd41051e3512aa9c661221955460ee85e4a9eb240c33886dd13c60f14a7a554d8bda17bc136954caa9f32dc6cd84ab1b3d5536244864caa9706b46a85549995a35041488d3caa8f0b1c69f55459a0233340e38d1eaa87098411e55419a46349c1488caaa2f345e46744d8d82d64d2223bc70708ed356e215851e99eb356c6c6832f19e9414e82985f8aa7b2f944c78599177554d62eb8db28a7717bc2f8853b08c954b628c952aaa3f1b742f785f306e6216495653a3a74634f2a12c03904a244f29a9c26728ca452e245931288ef059c23b9425217d0e4e0788082872354b45ef866107220e3c886951e872354b45ef8d5526d2547c1c89529120623fca9e866f0cc20e4c386914b0ac254aca9a935326f10e4ea96953317be35549b4951f0e160e4ca9e81ef0bc9355658093772a5217b45e88a8f040e35941369533061a35546b0553f99de14346c0553daa5a2f7c2f68bd1178e54a4a9b95090e9e0e3ca028be5160235949b4953b840e2a3aa9bcbc70bda17bc323870b2a6641849c4552d97be54b4a9b8bc70cc24434a9cc74f17c954de330910d0bde17c42f6864729d6523c3378661096a54d65f289a3174554ce2f685ef2a6301ec03c864aaa5f17bc2f894f8aa5b19848869524aa57121c37755298bda17bc5e8862b17b1549e56a82f3151d5496387951686e31b7416d82d706e154263a89508aa4717b42f982a52a43098c10c551f97c61d2c5f2551d8cde1b6c2f686610be2121c25d851d0891533e6a48cbb1a6603940ae94ceaa371c4424590a0a80f044ca0355198bda17bc323826123814f06245864aa38347043254d758bde17c426080c108a611a466e4b17a78235d233ec2710cf92c5627985530a392c4e58b8b130c5a2c52a8bcbe517be1d2c5f155158c562f4264ac73f1929315ea488c56a9fb1d1ca77d4911735123e247849116e9313607d941a910353f410a88810b3e3132a57d4af29dd52c6436897d188f311c5cd486da96221b2a89cac905e62a0aa13cbc10e822f121e0d427078154463a088f2aa1f13cc923550d8aae1c32438c343073121ae435884910e15176354945caa172d245a6874b169551960209464a74f097c11d51d9a74e1a3431f91d891bf048472545dd880e177246ec8dd11be020a90fc10b243d018e02a8062aa131d245f152f7822e1612167d0fb25ee0b3a3c8c79103a9541e0b6925685971a8416546538dea194a90cc3f724311ce637a8738a8e71c8c33784a328e508de35482370c4d2c2e2f48b0aaa0b17bc2f6864ca2d7189c31184230d490b2e1fa8843044e45ac165550384ce0862144c32505120f1a791cdf11e5a0a4479155019d1a3eac0e38f3ca88f09841bb5285826e4ee49425341811e00ca864c723288d1d961ff8738873b1a7c22985eb0eca0e748648807268221c2986c041007e0d322fac5f5165940860398041007e01c49864ef39de6143c81054ff8c6e18b45e952c983be26028c8c1fb2592464290bc04b224118e638e9216885f10bc31c85f8a9fb169444054fb89e2061c2be41db83b615f290bc1870922485c3f38835246f48dc369857c83b720e43cc81daa9f3121423154f7893212d2a7acb4f29e70f544c754f18cee12d2a2fc5b916e92c661fe8403163143be0b181ed21de0e12631c0f9258d2ffe63189b90b5a2ffa90bc27528bd196632c857c89df1bf4277501ba0363f6a82cd0590a6129763158a5c992b1d045ed44ed89da151c38e8315027a1bf490b48478df2211a631c5a70b56267a62fc74f17851efe34e80c124aa13743df4c5b8e8a) (ReplayFast.packedGroup 6 0x5dc9a44d9984d217bc2f9823f20b620dc1b582d706a636946888cdb03a64fda6b4c04b049a1d7259ac04b009235b41b58d10904b047c6cd81b9104a09a43ce80a1166a352407d8d69228a0c326b4c5ed0bde0e3c32348259b5a09a4412879d0dba2cd46a4817701f641ac9d79465192e1bfc3858dab1b5e176c2a785250a52053c6884c978bda17bc23593dd166f463c6d84b3583ba4e4c0f6462f99ee0d4c35b8d6d0dba17bc1bd862f1aca089c6ae834d065e259a576c0fb15da0d649dd8d1095db325c07d8221166a2cdc0f78d5d06f61b740bc817102d61c4c67b834d255a0cbc5764b37966e0dec2f685ef09161c443234d57a7da336a59bc5ed0bde428259ac0fb04960dec110804b0bda17cc02082632256359465d8171006a1f5c85f846b1b32020c95688d28faf03a46d6462f9aae18bc6a48171269118be59a8b37192e18bc125804b0bda17cc1c487d70fb61eb4114800303f643c46ae80e5225632ea59bc15302c6059c6a48daf0bc642d259acd5706a60d6490f8d108c5f0dec11085ed0bde325c6cc8d11255a0d646b48db10e1e2cd43178b369ad30dec235955b0e2236b423793871b55355e1bd8d651aae0d646888d691b3311ac6bd8db12ab61c4429d8d8d9b5a362e2378daa9ad30dec6b28d5706aa36946b48d491b1633dc6ae832f02be4f4c125804b21e21f6c64b838a9b17037c0728cdb19760b6c04680db01a1361e3168db09af711ac6c384731ad714ec6d54d6986f635946ab83591b1a34426b2c6dd2a460d2c9554d5799ee057c1258d5d03f60cbc11487ad0fae0e1264bcc971a5f1bfcaad848b0e0e36ba67ac08d26b1325e3828db0991702340594c5b82ba048a5e8d5232a42366c14681b30149090e2f785f305860b241218d6c975f325462d8c9696e754643874a658c5a18ac5ed49cf838e33321c8cbd106fb07040e18cc8844b013c02982ee82d355840b48225080228aa112cad5044a05a41f983910cd219c45b989cf05cd0896ab0816907e608941c886690ce24da41be8b4f07ea240456a870f0f862994173437d8be64da42f6816907e61ecc10e9561044a0e44480837d0e1e18a46ab8d6506aa1f0c6a9416987222cb40b48b73aaa60894a8b88fd8bda17bca8d870e8d6f17bc2f9825d047d0dfe81e8d4282d31adc0b48391175e104c5b9416987221adc5d78b73044a0dfcaa98169076a2c0451583df131e2a3c47e86690ce21b742f685f30f86540ca99936b05d20d340f790b1243e5504aa481c1033632a25ecc0f30fc52f4668181cd199d273e3e188fd844a54921bfc3910ce219a435b837f05d21f0c976437f8652554c0b4837f07e205f411286db0ce21984a929397057651a4515898f0302412c5dd437f865219c433486b7234e554c0b48225072217b42f785f3139e4eb464582e9047e1f0c03c807d048a42246948ccd1a4e34ec1bf804707e207bca948bd917a20a3468f862f11fa4e72645ca531a5e0b8c94e4a53807e17cc2f88095021a00ca4e7c3290d6e554c0b483910cd219c42f789cf20be4e5c17383eb076a2ebc69d49cf8652554c0b4822519ea4e941da83ea929b273c529894c96e719a433882e70f8636a2589c559029d1ade35b8ad494cb54cc99847fba6d20f9a3e1c5ef0be6138e130823e82d3198435b956726b63664398816886fb2c04a9d8bd082d308946c584e30cd219bc33886dd0cc205a41e2837d22ea4404a9e437d8722089458086dd1b1617bc1a4834b20be35aa0b4c22507221b741be8d0b02d2487c1a5416982d22c021bec169044a362c1c886dd0bda17bc2f983591ad208fc82f82610692368c3878b1282d308946c583910bde17cc194837d02d235a411f824305c61fec82f807d04c233646bd93fd1b4646fc68587c3211234aa3e1c089039a54a43e14169844a362c1c08329072217b42f983591a1629940a4807d02d2086c9f04a65865208946c585ed0bde17cc2f8810b02264f8469593970436368c04086131b3a118c232853b0b761c4c5328c8b030e2dca271c05100a6138a9add35b27224da45808a8f07ae263a9c8cb0117ca0f6c4c7535b844a0e4433886dd0bda19842f785f306920d2c480935b2a064da45f294f52a360af29adc39125db2404112870ea53b349468083591a5140f681e8d3e9ad7487c27146b78bde17cc1c882c304861adc20b8d6aa537278c03384fc89c7342c1ac8d68844b08941c884e3253a4a6c976922d2a2d4bb6a9592ed0ddd4baea938bdea53b17d494dc4e32722138c1c8822500fe020424392eaa14f429c6d94da19b42352a90bc4c12099427e134866f0db6198425d851d01f2427a23fd21708fe11f46dc5217a53a36f2853cdbb0c2635c26d0cd3f0c2635426c3c47908fe36ba438c17310e135562f785f326b532862318daa993343f45fa4be3997633042868ca689c7089436d85ed0be6138c9bb834504ca08649b495170bea455c5d18baf1b62143c67f4baf8bde2f645ef85ed2a2917d65ef9539178d138e5d784e304d208941c8866f0bda19842f785f517a22f645ef8be30c561c348c98db11b4605ec1a1881719fe330c64c8561174612e42188b86993317bc5ec85ed17a218ac85a954b131d2ebe11285ed0bde2f445ec8bdf0c564de24d1d3a31aa1138e11283910ce21b7433083c909c60d3c1cd919304d20ae46aa8bde89c7)) (q (ReplayFast.packedGroup 6 0x2252064c11f0dba17bc194834d23620d4c82f40c388d611ec2378d6b1b5d021e04380e7014902ae3cf87d90f3a1e9c3be815f006e09441978c5502460e2c1c280090026041c08286f30dca1d84104820b0ece1a1441f842e81130b6c8e2405780ae1e9c01b80ab1ada012c06380891b0209240648d4902ba08a416182c719b64fbc11680c9015635b40448d810492012c64b80371976030ca67422d811236040558d6d006e012c02b87a7018e09240648d4902ba36b464b8229058e336c16186bf0ec220548b684c1271e139a114cdad0d7e325c89b41af834a06ec69992c719750326064907f01ee06ec65d40c982ee02246c080570f4e02ac6b680c7224e08a406180a5010a336c062c0f320fd030e2f685f3051a0a449548d5c811336a40648cdb011232ec04280570f4e02ac6b680c70096325c6d69127006e05745e881ad1aba029c12387610f3e1dd406281cb01863692062c0c509b20792061d03d03863444a0c8d328113032466d826900ae1e9c0558d6d018e012c64b80370bda17cc89580f91aba091c0d782ab29aa0c0c69982c3011241fc6a4815d03861d843ba80c2835f17cc2f6912b1aba032413480ab1ada015c3d3877d023e19a433886dd1b360d3c1989297051a4d640478d330206068c091815d02aa35246888c4d10aa0bba0a3c10318b5032602b87a7015635b4063877d009e03246ae8da31a9205740a3803d011a433c07f8c8b1b360cc40d78122828f015c6d18d49224e32ec0a3828d2aae4be20a3c0f504d20c32064c04f04d2015c89385ed0be601049bb821922560d04194828d1976366c0dc92d727ce055469994071a21031e6d685ed0be603bc07180e91b02336c65d8c8b225633d46cd8d5d051a4a5a055cc971b5a097c41b80ab01de038c6c082d719b502ae0558d5506d634440aa825f106e0b0c59a80370ec243c43e3878d1b3208bc6c040ab84be20dc1618d5506ce36941b58d110bda17cc055878d0eee031c6c082d719b6074ca6d80c919761304261912b1b563574a9782531b61031e6aa85ed0bde093c12b8d5d1b62501432340ab9aaa0d9c6d2836b1a22097c41b83530cd219c46cc93f71b020bac0e481cf049e095c6a48d331aba36c4079927d008236ac8478fb71b5d015e08f80370cd21b6c338878900ae355412f836b06ce36641a98b35106e344464b8da51b024fdc1758155020207240e781431a9234cc29280f324fa36b46d5852101de3edc3ae8daf04ae49846d84057823e00dc6b6804b0156015c6888155104a325c3ae8dad01d232ec36e85ed0be603bc07180ed1b02336c6a482692256322c0bb906a80af02ac3b9816d0486369411680571b02031c1d08cbb028e336c16d80d1004e05221d0c0571b0209a40b680ab023e1b742f685f32256205c83541478ee6090c6d2822d00ae36040a3846b02da02ac9d78d6d009600dc06e814f0ab636bc0b0863c828f031c1348146818f17bc2f8807b01ea03e466d8dad1976031c26084c31941015e6b6804b006e19a433885ef0be20bc412483a105d21f1402b807b019a03cc2318d491b5a36ac0ae93aa80af1f146b68249009600dc02b8d4902ba1f5c3ae405782da02ac338866905e20e841748149004e015a3e2c0ef1b590e861d080db01ce03846ab8cba874335b4124816d0156012c01b83a10f8a1f5c3ae815d02c235246d78b1303ed1f5e2f685ef08d636323e2cd6d009600dc2f685ef0f8a1d742358d7b289236c23e2c16d02ba07bc6a443a19ada05b405580372a6636c46bd8d6902c236bc162c539029d08b60b680ab1ada012c01b85ed0bde0b0c1168d8104920b1c66d8149004e034403d80db01e635246d6815d0eba11ec9ef8daf0e165122121c16d015635b41f983a104860b1466d8d8101ea1ebc0b4826905860fcca0d839923d62c623d7c6690e790e866b687c5045a36041248dad045f03bc35f82fa845b09a40b680ab1ada012c4288037074236b4116822f1b5e058423d863d904a1d72117cdad0dfe4e1c3858dab1b624f7c309824d0d7218f2116c0ed01d23524114d065197502ae6b68d8b06d236941a987af0db61b7436b85ed0bde08a402f815d02c235246d792c1284236ac01380ab1b621c2c2459448815702ac3098cdb045e03cc97f422986d236941a987af006e17b42f98b37104a1f5c6d88d7b1ad208a40fd8d5d00824ddc1328219068247ac6cd822d19b6038406e905a845b01442f785f1280e34cc1d28b470c2636ac269854108d108a6991822d0452336c30982c301ae134c6d547d7966e0da46d2816d00a20d4c02587af04da42fc6ae81fb264608a466d82c301a20234a2c8cbb08d61f5c3ae50bf84da17b42f98041010611ac6d6875d01d203bc82dccbb22563602412c5ed0be6016c1238249049a35746c08db12a4644ac4128cba966f17b42f7807b20b6093459b505b81b601ec02585ed0bde1d746c6cd7b1b6251243858daf08f636b26c5c3531ada012c3c480370dba34441bc815502024fdc0a18525207a360412490bf1b1a362c82d8cdb038e352285fc1550202050c29286dd0dae17bc03f817b228e36bc7db8daa9b1b1b7436b85ef00f6036c8a38d8d0eb9362e82d8d4901d607043ae8d331b5a49f46c5505b83ee178c6d78dad08f6528281ed03d19b603d416d91c51a66070483f8d48a07b071c6d4cd491b47) (q (ReplayFast.packedGroup 6 0x1dc607180bd0bde413483384c109ca150440883910ee11e366a680bd0cd219bc2f685f1088a01ec24080bb09ae352c9b487c28f0f347c0d48cac818f00043c38009017a010c33785ed0cc217bc2f887a7209a1e34036846b090e54748d684bb01fe042c22480c70b9a141c330866f097644343e281a9195232f466081cd0a524532063c6db0a86198433784bb0b0a44343e281a903f232a465e8cc10a52031a3e2c6db0cde161469a8d370f87130c3ba478d8cc219bc2f685f10f191dde02186db0bda17c403f807d00d201dc0bc86ef0eee11123d3c0bd0cd219bc26b866f0bda19842f884810f1b12ec2224787801203dc3c387898bc646623bbc8830eed1e1e07b878726da1bba3c3c0f70db61f8c28e47778db610fc28e817128b604c23bac77517e216645f447758b2e16b461e477382e241923b3c5ed0bde191a0b5c16b24ad050e0288113010d00060a18009000218f49cf86ee8c7b1b6c2f685f10c7a111428e866f0cc2178c006c179001a12ea379c069269118f636d8243890e1472000c143008e002433785ed0cc217c46748d4d01c60004243952b270e50fc22285072126352c68184a709764c9c0de84c302aa04046a280b31a82049c40a85d509c9049e01b85ed0be61dfc3b08127048a093c194821b1a7900060a180bd001219a433786db0bda000426b851d212d00066a68d4f08f6050c67481610486038c00486db0bda17bc8268d4b098618f404381130a86340c2948c35186e1b946a88da10c5a18c461c80010e260d4c6aa46e58db617b42f8851d291d18f60a1846599d206ec65643039aa2353c2328d4c828702f400480430cd219bc2f686610be254b408681431a9e353412190cf13c64c9c6568445037e12b424484811a8a354426b8d4b2886130c6a187130e122fba121cd4d1a9e02f4334866f00a201541d08d0309ae45246a541438cde17b433085f102e2050c22290650975050e0b8863c8283130c2948be681931bbc03f81328013002467b82431a6604340a08cdb0dca032433786610bc650fc6a484b51a220c0c0e3928f0285090e0a08cdb0dca03242e685e3270e35246d68dab033e070c00b912d0de5050e65d814119b61b949c38dad2aae36ac261928a82831b9406485cd001233dc0278a531a66050c68885e31a92055c12187671976555c0a047678cc219bc3aec4b528d1050e0048cf702861b92379c79b03cd1b9636d851b0dca179406446e58cc219bc25a800919ee1534342d10d230918f603d81ee8c5f463ca7544658e1a10be38186b917b50e8636d805100aa150a1c5ca9d152e2a6216bc04f244103260f98d490bb207cc6a4800919ee032436d866f0b0a030c66d810d05ae25140e38d1127ca508428d4303801233dc0db81b51b3632eca2189e31b1e014402994031a2235b41ac88d285fb0aec1f842d785ae03240048cf70cde1b6c3308585096a06d4086928f19750bde93693b685af07cc6a44243801233dc0e081c71a66030c66d422f8bb206dc39689d2845b19bc33084b48193554c064866f0cc212d40fc42098216433a0fcd203041207e2114c5ed0bde266a105c5d7036a265a104c58d0b2e305a0fcd20313a616244d041afa41a509a0a1c10b28410326aa980c9138a19bc3308c810b5a12d4603411f939a16844ca41078b46169460740c9aaa619bc33080c90b46169425a8c0e8193554c3378661139a168425a8994818f31ac4de85a518e1030e0278a5280af05c4006c0f703f10026006800900ae06c46a4405780ae32ec07b800d001219bc33084b5035d015e00681bb0011004e1aa8aba801b015c6c7811f04aa09446c08d651ab900266d680571b1e057c0048d110202004c65d80c302461e0400687a901de031c6c08d6d2a3e1ada061c0571b1e17b42f98329065e0cb46ae8d9b05620872009c0091a2204040248dad00ae363c0af811f006e17b42f980e9001a048c194832f1aba35949cb821d1b0236c49ef828d0d7a0bf2006c101009236b402b8d8f02be00dc2f785f10ef61e043c390f108d64f7c2378dab08ca14940a1835306b21f0c6b640099b5a015c6c7815f023e00dc36e85ef00a2030c06487db0f02041c0048cdb008e1d743d3800d1aba0d34197929f024634cc07f80130412082c0438cbb052236044b3862f070e34bc6c340878be617c401e9340801b36b408380370186015c6c7815f0012336c023875d224e03243c08051023e19a433885ed0be617c40208d651b02021c194812301fe003408180331a66023c65d80a5051a540c8218db11ada0ba435e82c712bd021e02b811f1aca36040238d8f02be00dc2f685f321724e5c10e8d6d1b620a3417b40099b5a041c06487810186014402b8d8f02be00dc2f685f3045236040048d5d0082501c699810302460ca419690b9272e08746cd8d6d1b620a341588d691976449c043400981921e041148d811b5a041c061805100ae363c0af8037065e4a7c0918d330012004ca03875d007a1e9c65d8291041108a602880571b1e057c08f8d651aba0cbc94f81231a6603fca0380711af20dc40a4410780ae363c0af80db01de038c07480ed1b02336c65d8d4915da02346b682d701a103266d687a9019203bc07180c71b02336c6b6810584ba0b5c41b40c9806e36b406180571b1e057c878804b1ada002402b8d8f0bda032485c8d5d065e) (ReplayFast.packedGroup 6 0x77400480432706067c092c5ef1a72348c680803904a601249b385250a52419c69a4003819200041a18003033e234a001c0c9279a150423f800126de17bc2f980031a7634e469189df02ca00e4129946f072a08fc692804b2279000e0648343279a054c004854108fe00049b780430ce217b42f785f30212277c37f946f072a08fc8b1825b0412215417b90cf025a1bbc84b807b273621d4092830b05860b6c00181e50382071468740038f361e7c3d687610072000c6af927b1aa50bde027804502490826028820884b7458c0008027011a334c092814910a9049623f80010fb2338466880390f410426004847f0002010c2f985f11b7a04240b2805102161f64019808d19c50326004854108fe00049b780430bda17bc2f985f10e26204406482c713be01440858d3b0066023467187c50fb20b0c8958d8904b62c5a064c001033e0bdc00088110a821c4c004847f26de34ec69c8d371a5204940db825917b634ac35e83471a4e348c0598039004e02340648ccd0a0e011c3b18d7e85ef000440885410e26054c23f936f0bda17cc09c93ad0a0e0b1c17b8883043a0ac4469c1b71a550b1e16393ce9107067c00042c793be042600080090bde347416381090a4a419a0a9c0090a8211fc000936f00861b6c2f685f30be201fc03e806900ee054c37784451106141c28e812b275a46349da821b0066023417b87d71a761f6467147d78e26277a17bc00103ba002402193830fae067c69c8d2305ee34023ebc19f024915062f685f10012122422284a7291e141c372800126de17bc46981650fae0154826906713c6130429288231a6e067c08485411a29208e23d84e52236152a3ebc00111a6059400484890dca4dbc4118db308f61f5c035824504c2099c4f18d6f1abe34d40258039033e44f2411c8d30bda17c40048489291e141c372800126de208c3eb8471009a0594035824504ce278c691803926ce149429492f31a01208e469800126de067c238804d000205942f68009091217bc411864b048a099c4ad8d60904700042f685f10012122422284a7291e141c238804d02ca17b42f7864b0c8e091413386ff0aa2208c4148827225a43c4982801700723342469c5ed00121224372800126de17bc6dc938513c634e40cf88d31b6a0134237864b231e091413388111ac6256e01c913c91a700040cf80090bde419c29281090a82346a00bc1c3002d22563f18cc3198232bc0b285d304a64d9a42ac16502ae346a428c52926cd20de35e8cd50986360a3d0d0f1027e1e8429281e525e60df2412c4ad014d20460b281631b291f8e01c8035195d1f660238001001217bc0e187c503ca0b0c3cd87a1225a4a84260904d0fb243c401c8d61002e357a3ecc245106e458a3e2c1c3225e297a3bbc0ed27f518f66628cf919f618be2619152872700dc01c8cea860731443168c4e858f34ec6dd8d1d2876049e6de940b1b6d049669c8d3b0e1234a2006c04f008619bc2f686610be2121c0bd8445072612ea000c00100120034667804f008619bc2f686610bde17cc2f88d4d024e0494244948f0ece0b1c22285070aae159c385952d20ce350c67484bb1a96424c0af80f1011a013404180332142091407f8d4101de4fc2092c1271a9a013c021866f0cc217cc2f88d5106061ae4a9684872a5633a43c684bb0a0e1754078808d006603fc0928d4129ae350c387842f8e0a2f6a092c4a71a9a354423e85ef01de13a440a877f024a08140a9815f1a06020c6a1853b04be36844ee41279a9a013c021866f0cc217cc2f8842f1aa20c0c23e86b92a5a54ac674878d0976141c0d281bd094e17540468d1f1a8a00cca0394d501fe340c6a0815501de012409391b6885f353433785ed0cc217bc2f88489291e1d9c22282c72a5a155c3858ce90976419c6a18037034a06f407890b11a96424c0af8d1f1a8a0a34026906d29aa546469e93751a8234fc0779120858f17b424487670bde463c388400d801217b42f8800d21ca1f142178444801b00342f685f10c7a0b1c244948f0c5e1d9a31ec777262d173e35c9378885f19bc3309350858f338c3868ce1085e337a000c00900020b1c2e780090c7a17bc260904d0be217b4a4787892a561e9e38689de8c7b002433785ed0cc217c431e81710fb2111425d80f703e21f642f784c1209a17b43d3862f8bda17bc317922c8fb317bc260904d09121e248c089de8f4f191c4ef87899b76130c6db400d8bc619bc33085ed0be2121c00684448b9f17bc260904d1a96130c6a642c7800200243d382c71a9617b42f88481088a129c84b80550db635349c38d4f08f6193428e89e30b9e1dc468f464d8cde198425d42c7801217b42f785f10f121224a4782c7209a419c2da920b0c9a558c8ce42c78cde19a405e84d700121e24163800909121f5e2f685ef0c950b1e05e86690ce209ac1308d831ade0ba4163895a8f1302f4334866f0bda17bc3eb84d70f1236da3ebc66f0bde413483385ed0be2120422285b50cc24d443e2478993521e244d347c782aa532a3e2c77703e11f0e1b58d548f4f000422680bd0cde19a426b897a8f1b1b6c2f685f10892090e12184448f1318ac4d540c781ee1e22000c0bd001219a433786db0002031c68f87871a9a038c2c281a519d254b46a785cf08f61e34253877109ae352c26184e5102244b400b81811715)))) (q (q (ReplayFast.packedGroup 6 0x1862ec8000802f00042ec825b29aa03e42f985ed22560024001952d2a56141c243800100861b6c36e801701da1ddc67d8d611a6e013c046810529ae4bd48678d711b261e0c08e832f02de020c1358dbb0a721eac1a9814e802f096ca6a80090446000ca96878d094e00040ee815319f6339c1628cc50386005c3bc912d10061e6c0f2806109ca1dc42618cf8802f00040e18009000654b42f780172542485c67c42c58be617b48958009000654b40a98ceb19f6096ca6a83930f1a129c243800100861b6c36e804f011a0414a6b90cf19da33c408e804b048e058c29d8cf908de40520a9c25b29aa03e400480032a5a010c36d86dd02a6013c04694d7219e04740b780d106e20b120a9c25b29aa03e42f985ed2256002411180032a56141c24380010086054c0c982c706fa040c68085f30bda44ac00480032a5a03e402184870326096ca6a93a51a6e1b741a686690cde17bc0b7853b0106135c135825d1a4a34d469d84c31619040e08181c3215d0df6000815d0012000ca958507090e335c6668cdf19a23324128853b19ba01342378086858f0024001952b0a0e000409d82c682a700040ae8009000654ac283805100aa11240a982c7820242bc1be89ce82a70024001952d0f1a129c0008d1319923404237815284b703e42f985ed225600241118003090e54b400080430cd219bc36e834f04b60b1ca6b81930eee014402a84d7070a11242358d131992341468584c306622312235c00102ba0024001952b0a0e518c102444980021ddc00480032a56141c66f8d15038e4b0a1c2c66f0cd2015426b80510002057400480032a5a1b741a785ef2a6a0e146b08d9f19be345419881c72572233422988c4870b175c00042c780021764163436b85b60342163c009000654ac283825b044600040ae85f30bda44aca9693fd02521e0c3ee80f9058e016c07687771b26023408283851ae20d5417bc0d105b6369a163c009000654ac283825b044600040ae85f30bda44aca9693fd28c604a212dc009000654b42f985ed22560e4c07c8223090e00040218cfb0bae03b412d805102de14ec0c9808319f233c4122804d08de058c89e425b80020024001952d19f603b42eb85f30bda44ac675822319ca096ca8f93fd19e21adc1288ced06b243ba12dc00102ae0024001952d19f6175c07c82230f1a129c243804329ae064c6628055038e33e4237863c84470024001952d00024e0409294d5044606dc679422383620002092c009000654b40928000825732fc0d68cfa821717b42f98d672256458a044c0f50111021e0cc810327e1011613690f28007000c00081dd0cde198425d8045010e330425685e50415021e000804501da00242f685f10cc2000c33784bb088a1204244846b00fe1124283878d26de0594043854b104e1e7c08581b5033e06dc65e8cab196e013484483471129042e07681ec810f000402280090bda17c433080030cde12ec2228481091211ac040807f0892141c3c68525010e4bcc09340878cc219bc25d808704b2094c085812b0e2606d42568229133d04ae2f785f3279a458c6af823f0a520dac682410b995e4f3465a40878cc219bc25d8525010e4dbc2f685f3025600d43f193cd043632d419487091055021e026939b197a021c9d6810b029a06d4a3788aa82570594076936f21e220a41114087997a06d42568228808b00242f685f10cc2000c33784bb088a1204244846b0892141c3c6800126de36e465f8dbb1b66059401a80e5009a021c0229366810f09641298d93279a3582022c5250a524bcc68a40038002002402186db0dba17b42f9800301b603b407587771b723614027808d2256433c0598d611b3e06dc02280870a3a33ec1a7850b06622592043cdbb21624da4027810528d219bc36d85ed0bde030c2c28087212e429c1634087887e427c3eb40458bda17c4a4786e504d604ac8794003800200249b786db0bda17bc2a0847f00061e3428e84a70dde425c036804504b636f46dd8db719fe142c4da8087024e114c0a184e51a7620543bf92f4810f142c81a941d01fe021c69d42c793c226d42c889c684b7150402287a682a7070c317404580121b6c001851d0dde01ec03685ed212e1504000804326e20114092c19f0362339a022c0c927e61b6c28e847f26de17b42f7814309fa150c9cd9369024a01142d58c7518ee247c318862d027d049606481b1278d04260d88cfa819306c467e4045988a1c34624400382a6150400086690cde000c06192cf0286278c283805507424f4426b84a70192011467181270f122452022c0550286215423f936f021204940228803103613a46dc8db31a2a14a42a54045808a17b412d862d0c6a2224032425b808a17b42f7892b111618ec03241258bda17bc31b86331255042602a814310aa11fc9b781091006206c2a88db919c236d426184e4821319bc334805509ae014c022814310aa11fc2f781091ace0194443888d111620dc8534109828621542f685f3225653548b18065036e00e46ac40c98742015402985ed0bde229c45288a11ae6429c093862d0c5621ca001c1530012150423f800126de03249e68003252604e49d6850704b60b1c37f8109024a34ea084c47f0002042417b88270aa2346c6b180490072094c3b042f78f3e07940e0837d1a2a51a4253930484b70004949847f26de) (ReplayFast.packedGroup 6 0x10401e8e19014622a20f5d1ff007a010c3f090c703d60df410388c71126088c461437d807e00f446588a31232242409080a31bad07ae01f803d0082010c70c8fd11da207ac051837d114507ae0f5890486fb10c4051889e86e313847e9436b895a401217cc0410086182a177c01d00de00f402080730d2609fc18582ba85af007445e41eb91360484461401d803a0be40f585a9112d007600e951111f107ae0f582ef0fc2007416b915b11f10b5e16b90c711ae23942cb889685f701243e342f9a18e235a172c2eb21820b92177c8f711e61d1400e42d789ea00fc0218520829b17a4898401d829a23fc457803f003a006c02182d7031e13d429042d780e201bc17785cd03e20b5c01f803d003a48242078897029223440ef91af0b1604f447285bd11c10bde7668e1503423d8a177c2d7007e010c47382ef22ae23dc3a588f285df225c16b84f50b32239216bc03f00860b5c47388f9221a148439987e110c61e5434886df20420f9a16bc897007e010c29084f50b1a2392163c03f00864c34162c6df0a4107de7ad92731e2d053647f807500e201cc03788dd029a164c44b414d91ca01c42d9807510c61e542de856f00e200740a688d511a2238445781f711cd096e34982ba844710c40518e22842b0f848b942099bb63b0c0cd8eb483ef04f401f80430a8e34647568f4d0a2213b20f5c07100de01cc03a88dc83cf1bac27741e5862e4c320cec68b28f1054e21885fc8287014c02786770cd60bba092cff905aa1874018823c814f029c261881280cb106c03292bf1002141c968845482470984242861d0c95042624094a6820b486c962929e81ff2b54055c3ff157d018638f872507d5017e28a86e0802f52444d840159102085422e4009802a002400b80db000210ac33786db0cc212d42909283258e4da42c29184802f00543b98008802b00240018001085619bc3308d4d01c61d74667400d807a17cc2f882d68013003400a800901ce0374074800301b6000421586db0dba353468a8cdf1b0a36e40828d7120c2364ca8f835903ee05c428f8cfb1aca0d342868d61065e2baa006c00901d2000c6a6801502f2003200ac009002a03a400185e31a99005600480e9000210ac33786db0bda19842f785f1002a150c2db85b502d2118ca9784b91b7644348e3851b002d016e33786610979005600a800901d20004215866f0cc212e468a8db31b7214a46dc800108561b6c28d8059895e14245f940158012037407485ef0be211a42698cde801332a400480151979005e6158bae802b036c000842b0cde1b6c3309387198212f428d8cbf095214240718ca524fa28bc65580db039e073465c8ca509a632fc06b80ef05b632ca004c0090002106c6548003195a01642158015194a32fc0778cb3020a32c402d80170b9a178c5f18cc1095214a43f9405b994e32a4000842b0db61b740bb81791aca32d4a8f8be30a3e32bc1a6832f27c5005e001800d195900560718cbe801332a40018cad001214a466085e3000632b40b8800d81b607da004c001083632fc0018cad02e2016406d8001002a45dc6604003a7b2049407680db0ce21b742f685f3007a44ac3bb8c8b1ac2013c04681051b3e35c4001800d1a6e0f14004820906d60d3c67d8da706620e940e289fc801b17cc2f6912b1ac2278c67d9297051a35f2004c0ed1a2a04943bb81051ae2322c6cf80db0ce21b7469b83c5033a00246d3837906b60e944b44009811a0daa001c0ed0be604942f6912b1ac21ddc0828d7103f6013c01e808d219e03fc645805901b61e943d487810012345400182f68013367c01e814304124f6c67d83310245000e02d80db06b64c02000c061002e0024001952d0f1a19bc33084bb03ca02ac00680011b76362411182551b2d0006006801700be000412c82571aed017e23e847302a636ca000c1e703ca0024001805f2a56141c96c8000801b198405581e50012000ca96878d0cde12ec000805f0212003411181b103d5088e02f8001044606c4026846f04b5003600b8003001219a433885ef0be609146b3800d047e50f411e425b8002017c0ae8009000654ac28380870f8e34ec0a18d1c83d707ac4ef422380064e1c6db410983d6000c05580092a5a000408489df1b7507ae05581e500be005c00480032a56141ca9680010bde155c83381eb021236146dd8db304ae11cc96c41eb8012000ca958561002e02ac2e789d103cf00040d8805e8157000c00480ab0e165532055c1e50012000c000805f2a56121c2f685ef0c8e192c2ab824504ce419c05581b10002017c0ae8009000654ac28381ed25b21e74237877d03d502ae0f2805f0012000ca9680010bce328c0848d931ac202ac0f341eb80be0024001952b0a0e00046af8d91036231520f3c1e50002017c0ae8009000654b408481ec83cb005c000812581da03ac6c2405f80064e1c0008009000654b4330878d0cde33e425d805f024a050c6728157011e129c00b8cef01d633ec23785d703ca13a440187a310321f240f581c7198a03c406890b105860a3417c405f8012000ca96878d094e000400b8cef01d633e467d846f0bae079427488030f4620643e486610cde12ec0f381ed00be055c17d8ce50586050c67381c327de33120f2c0170012000ca9686bf19dd005e00480032a5a1e343378661002e12ea0a9d3870005)) (q (ReplayFast.packedGroup 6 0xe620b6c37b0e2901be0b6806e8d3f1be4229869f092213c483a84c48f3f07e40838c808037006ca3940638036018a3cdc01b293d1e3600d944c8f13006ca304233803608ca3c1c01b25d10c7600d831c8327006c0c9477f80364dc23bcc01b26851dde00d91e88ee3006c8f347658036434a3b1c01b23351d7600d918a8eaf006c892474d8036215a3a3c01b103907d600d81f48e27006c81d4709803640da377c01b21ad0c2600d83088dcf006c86746e58036422a35bc01b20f900ce00d80328107006c04146a38e4a1c8c0c8465d82b621421b5c65d095e0daa32ece270952388a31ec595130118ee22291dc852741fc0f981ef0ad61c42147c293051e387231ac6db0eae0002318c6db0db24c22317c15b0a52130c411416b82d6426c27992a68c5714946ba420b895a082a0f6c16303d918761ea94c08207066408142158db2085230ac72523e502ae20380aa820f1634083460b8cd645aa2fec6a30ec9179e12391908aa31a7c423454b8e8e52da24fd2b72269051e0cc814680e30c640384043893e010a2a3c0df14bd150638d865c875b1c741d6453b90b6421a282c0310a09147e377908c8a2319bc81c450d80764afa277cc2b000107f61a381fc870b0e141ee83db14dd13b61ea880c89cb13c4298922b1016207a26ac5fd1795062600d818921f9133e852805e899713cc2ab851c8993197c33284d688ff240c475874911e907ee0e581d31e3904160fd810488f71354267867886cb05b408b836529b1117622e8e3f08e238ea22ec46f08f638f222dc317245d1156060869d0996132432d86bf243908ae0fc89d3138a317422d405f82ea017c96e401980960064115410381be040a01ec03d13d232242cb8c30807b00f42d6859513950e168f8896086d301ec03c864e86671bc434d84530c66185442484c485f3006c386871104da478a165c37724720dca163c037006a374a10ac1750a2a4b720f5c38f063e48ec1a683df2085033e27c907280eb0c441c0833280e700aca15407187be0d22037c36929b1010e14380cf013d010627084db16b500fe00d8083032609ac387403d933e1664606401fa42a437c9fc401d8cbe19b415f401b807e00f400d801f042a00748b3804111e623fc45e88d1062a0fd4021837b220e1172021c01f042a23fc47981eb00e201bc0398075058e23743a7859122f9010600d88d4807b006c46a801f008600f48fd88ec807b22cc01e803f88fe23da01ec1eb07a6007c8b3801b0082010c476860d0c7e0b2c479401b842a23fc00f801d007e010482883df22c201bc00d8385117a225c22a88e50b7e035446c88af007a030417c445583d6166444b403d803e01bc038803f008241440f78385003a0f7c8b0803d05dd0e1600f803f0082414400e83df117a22cc17988f285f300fc01e8dc5035a3922177ce0703763afa16bcde903cb071c6e0419d827a05fc781401f83ca23e416b88d705de22cc00e88bd11820f64177819d0c520be400e806f00e60c2c1c281e5003e010447982f311da18ac10388ef1f9e1aa4a1c873d07d2102c11d419d85ae23040f288f911ae0bbc45983d9033a1152177c01d00de01cc18581e505de0faca1a447f91e607943a588f888e7197c39e42d788e6236423f82d68903030409e8e5c88ff01bc239801b003a0354240847f018222ba240c4db11e511fe01e80431d3612bc6e64473842a23fc47981eb0b721d3c47344498e9e1d321c9c1cb03a63c421b8c32f1f090a662dc85b708c1088e205915c83d723e40f2c1eb118244e445982d703ca52241c287310cbe1cf41f9868f061e00fc020905111e6235c46a8299112d07ae1c9832903d601bc0f287310d1e00740398691060e47fc02088bd11da23cc45988d7040e0bcc1b841eb80de079400e80730e621a4418386ff044622fc49481eb11710e4e19481e523fe1cc4348807300ea194400e88bd11da230445988f711e618dc1c941e583ca11241f088d483cb11241f083c9070a00740f2862908e622f446888430fce212c8bf845d88ba23ba239c44923fe01cc03a91670ca11176208910e83cb23cc224845d22ce0e141f281e507c20f24165c01d117a22cc17982ca88d706b40cc8df883cb007400f8073221e50e411d836703c9117622e88f2889311243fd42cb803a22f447788d511a209d4165445d844623dc3a888e6889301cc038844907460e1400e801f08ba494418f840b0d524cea22ec3e3089247fc22e88f711da23bc44b88c111a222cc373862d06220e043e5445d80e6007400f823b08920e148ff80750d521944311444987920e148ff80730ff6496422486a924a2464c3148455803a22f447688c1116619f447944498ff60e148ff807300ea1124205864b2325112600f8073003a08f41c291ff0e3e01d439e864b0cd21c348c99451074b0c7c1bc43338dda0cca1c9c01d00de0104039828d05e6081c1838fd4870b085447f437d86c61b8419a91928447085444b90c711fe16cc472859711ad0856479801d117a544447c874506fa088c89c88f71166431c10a916711ae23544688b19112e0c5414c437d803a01bc039830a84471d243a281eb26d21d243a288bb11721f8486388b7112216a445a41eba3fe00f4020804305e607ac49188c9040e38647e890c7120e12ac7e941eba3fe07ac49788cf040e088c86389108447) (q (ReplayFast.packedGroup 6 0x1d3c3ff48d99c8a3abc0e38e9e81330a1c04c82e891af136c5c6485795ae215c56c48d581c239ea469c8d314f6136c53e48d385e61f2c26d8ac491a3193ca2e8082919f39b4401c1c71e19051e35d86c70cba051c3c0876d10061afc7ef48c98e9e23ea461c291150d224e0238e5a884b208423084250a4122160e381cb1d5121864308e990392397a430c1c703963d223ffca8505e62b2a3a9c1c91c951b1e35f8e408cbb1afc77e429385261daa126c33d00bd092632e824d04ae09247f4424d8cba3f841268ff28cbb092c12c82551fc918c633c85832851139e29f8630886f058ca12429384b2519a104d49118a506ce0a081b310c1079e7398f59039a3c520d3c1a3034e374a0a0d16f041104067838f5b038e399a05fc0bf01f703ec0e881c5039e393a07dc1f70386070472b40bf9406224c49b40bd92e224e40c3898080df27fc57b81df12c1016686380bf0e22031405f871120fe443432f873d03e6040405f85b70d22198439990f90b661c44386826d02ee117446380590e3e514c46086e1071e0f841a1849f0a4601bc35f8b2701f612b42548dca80df371472488cd1d09016605f871f0e22443487c87330cbe198439e8059093e1b84a2988c880b3443432f81f30b6e16cc2e686670e6643e4388870d04da1174463810101c602f437f87370e4e016435f8753110a1ffc21b879510c60ba44388b270246148c07d806f08de130c27340fb983a28d45fe8c031816079c5aa406f895a12a471b4059a21a197c39e87330e221c34136817701f60a3402c8293118e401c22e8e290e661c44386826d10c621c429188cd1dc10166080845d118e0dac886865f03e616dc2dc871f0e221984386826d0e7a01bc333873321f202f421b886305d221c409185231196050480180591c4910de886865f0e7a1ccc388870d04da05dc07d828d052723040cec38f237903ee0f985e30e221c34136817708ba231c2d980fb0276040488690f90e660a4c32e95310d22141c2db910f1182411c1c783e10322233c1b5895113de29dc54a819d14e103ee149810100f603dc07d86c70a0e443487c8691089610dc46886bf11860dac54c48d19562166c54d4437a21a01ec28390f908961a4433080fb01ee040438f85b7264a10dc46588cf8d7e255c2d48a9a91973cbc6f688cd1d45230e2708a7a8d8f1ccc05f865d820201ec388870d2ac601dc03c871f221a43e432f86910e7a514c370849f03e616e446086c715262a9426d8aa08a7b3174a7144858d7e2e045c784d91781029693380a4820302fc38f87110e1a05dc1368101090a1adcab190f90e66463c88794530dc214f421284610b7207ca080c45d0e1a1c44080910d21f21ccc3488341266d117607b88c882031c3446388c311921c4403d956301e6036c13681770dfe1c7c88690f90e66197c39e836528a60d9c370937310e2127c1f086c71da607cc2db85cd0b660644465845d205a40ac7be8f4b1c72142c23881a90201117628788cd1c4e37346f98e1d1c7638fc22e8047049e1972466c50f095e06ec4c948cb9df63bdc6f18eab00b312bc02c48c9a0fe1c42463cda30e21231688686910619230e388870d04da443487c865f262601ec83f42d3839a0b4a02cc50900b228bc09e8b3091830e6420583e6917f12b426192b2887710ec01942cf844e114c16748bd931222ee4c1874f131922e64c58751130522de37790cc916b0f8c39a47d38bda1a3433c42cf81821a9c87d82cf0fa6196ca6e454f82b614a42a742dfa0d2172416f880185b61cf23eec66f0cd2135a3b7c02701a10bae04a809b05d5115e97987dd243d02a6236841b098602a422b88010edd10de9909344820314a40808436916705e42b748af9cc63d540e38f0286270c4c81f873891571bd482b48a99d6e3d6c0d68dfe8fd71fac1ce48a3814638742548e1a913f080411f489b94e604f455348979f8612bc70948958d7e44da449c183141922464a68a1a911b30bc56d8a9f161219f4611472f8e5e199462e488b9f0217847b148898ac24cca443c1a103363b12441c0f50105220643a89452936285243ac87512e606045af487582fe061c4e246ab892a1aac26b484780a60984041428f851e211a439c69d0d361a5c56f485795c6136c56e485589c213644d5485393a2265c26d89a490a30a542fb8a86909701045ae8b68808301045a984dd16a1212642486bf0d763e0a424cf6d0d723dba423cfdd052238ca112c6670cbe0892201c03b007200d470d43fd87fa2db459983f515c90ff61fe8ac108062c6a1fec3fd07f22af23c8c13d0f2105b6314816c906f09448bd4831810201f42b7482ba282410c8b248298942128c01940d981b2035c01480790475209e1c7870e90471b8428d842b0001207603b839884bf08ec12f82610e1d206688791c10e1d204e133826d069920462ab85531785200e14891428fe7108422347e384d2099415b47e18a3a110a3eed3e508b64eb2115c1f9180e129c11585ad0f3d17ae2f5845310a51f663ec87e10b662b243ee90c715851f863a88aca8fbb165c4ac47d98e8a2b523ebca6b152203044f747cb97020bcc56147c98bda1b821d6c835107244241d647c782ea1464a3547c58c7e1c3a3d6d06709ad1eae38d88308f53067c0d58fae8f4f02e405d802724851e963b985e48f47023c0c647a184ca) (ReplayFast.packedGroup 6 0x5040d394811d5d2c4e2358eb09623284c1ea8a28961b02049774b05a2f232b4aae8ca7033232aa581c1b5033e37f2575caeb00bd2bb639085ef20e22bae19e8a5a95cb09ac4414adf8376384a56ed3eb1a8a06ac68f4adb838a07247874ad982f64efc2ba47dda70e1f7256bc93b09c22512560c1b10ea52af60da8de287eb0f341ed8b4c871b0fd41c64ab18f46317222cc0af01621162553c08f019d0afe3308671057d2a967d881bf1c250936126914e954317b428c8a950c1d2a7e7c181ab204d2a665f58c3f17d6136c6084a9582ea42ac96f805e8f531ea47bf4a938ed62a4654881b5036e38d2548ce17037e3ed2543c721286529de4a38633129129c622c80b494d729ac0db81b11de929ae7da81bd1d9d297e32f8c8c93b7297c4ed81bd037e374a52fc1b7036206d46ed49db9c1606ec76149d78c6e18cc60d4423884606c40cf8ebc8847108c0d28f6483c7475420e40a583c6029242ac7210fda524a429c85310aa13744c841a186d23b3c70b81a11ec9120e4eb89da88cf120c233441b81be106c7ce4a5d8c3612fa52dc175229d02a60008da1199e35346a580a91959187e0479444883b1c84a1c947d083a187a52cc69309750da60d881b51bcd049631a855f0ac61c8400882a5055a0a747fe826b20ee0da41808679086a47e409294170c3600a41b692a294a706ec70b4a4b87fe4552516c6b105d10cbe7e78fed065e3b6a50dc40b24dd259e7b689671d0d0e3658e84e116490ace159838c917f405c7458f3b1ee622fc7174a15958a0bcc53e4a0d8ed62832501c033061210a223cd17b1f4d021e23c8edf2016021c7b649ed940627b4778832f1fb9283680c8fdf065e3bf24f7c9ef1d950dc675f83711f29280e4f6832d06563b52341cedf1fde0cbc7e946818cfe1a0c34049f5a9da327464949ef9f4e0cbc7c6415d970a13845e24105820a3b2a043c04d02ba021a4f6cfd71dce0cc480740e7806e00ec01a8dde81bf037c0734145828a27360e481c71d2d002e7e18e131f4e3c740058fa704a23e32449c04d112502960528ea102b23b0217dcf951f0a3c447cd8ebf04a20bea20dc9cd1f823f1c7e18e131f4e3c7420d84af04aa05648e449dd93ba07140e08f2c93bb3da40e48f02939f259451949cd809a01247a749cb960a137458149c7891619445fb807d123d1dae3b58bc9179926f632489bc840b14541b140ed840a03b2075cf8d1f6221447e1400b82b212bc00540df81d6037a073c0df01de039c709407380e6129201cc037007200d46ea49bd85da440c2ba496993ea0bcc4f6492989ba13845ba48d19cfe234479048d591aa296c3198a58923f120c85b49199ea6072481448d183a63efa1adcea11d8a074c723435586aa404c7a283591fd50d561ad8f3706aa3ca21adc35706b63f9a080ca3311a2292a07dc10101f5235631b8a5c91a3165452b48258b12168452846e78cce53c208ec11d0dcd1dae31b939885f711d417d436986d21aa42128626808f012402341fb9cd2071c78441059f263e9c7b081051f1907de72e81fb1e89012e024804a81f707dc07d8e6103a63c02211c4231d9511f623e891883c7057448f414582ae05140f14761849e09547c3447d81de2352008c26b11a1002e005882500761d843b584af28aa00448e4447988fa11e2412c76b260511f623a847d20111af612882591fa9108e75f86bd1d9d10762118460858f042420e9098809701340258f26808f012c0238e5083cb07040f242939c1e209473b425d80a6097404140ed81da0b1c7238ea11ba63b044948ece81db038c0768e46840b037414982050f021db44de89691c12209473849bd9cfe209470b429381ba0a4c72749b59d7e3ac40e08ea293373e747b681c11e61256e4ad8f6903a63c0a4adc1d1039a3cb2481c8af0382240a46cc99b11b1151e7c185471d39245601b93d482bf1c444704155922a2f0a052c15f02ba05547894085934e248c49b8085014a256a4d8c673007d220e027888288f3403423c9004934f384c35c8e169337266c0e181c11c85266e75081cd1c8d040607d810103960724726416182c205546fa49738d723cd24b4c47d04b20bea4b3c1cd1e61257e74386b91d11039671586b91c4d037e06f80e501da389a06fce0701d23e7206ec0df12be03724b2c4e109ba28b2497c92f1cf5257e07480e31b85037670980dd1cf5037e07280ed01be37324adcf1d0d723c824abcf650d723d8249bce7b0d7239fa1cfc4c90b850a4e02380371bd63c84789839f02be0a4a497c1fb1f7524a6412847d0092056412c913e92473b2c35c8ece923f058c0ab8ea481e3013c07880829233448c85e8e86922b18cc58849119dbe175c75f49099f3a1ae47d049079dc61ae476f488594260fe45154753910a1d4c721426384c609a41a642c98726071c79640139dae3b6476e82c90025240e7518f110206394a47dc8fb0e82240a482cb93170a2eb44358bd68bd71c5c3a78b7d177e2e9c2f58b8c91ff122c2ba48e191c223e63a58c5e91d72e4c5eb855117710b2676b82c91c9123263a78b7d0b2a2ec2231c489083a042431f84628ce72324475441f8ac214f42e1841f0035198e3318673097523de357924c91e71f2c53d48ef95160bcc56848edaa2e32543a28be091cf288c3a78a2891cb06bc2fa48e1978a1d445f048dda366)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a4482380bb089e1e0450780f509a6051c8a582e3033a03441f38029249e08ea07ac0bb098203d41698938889f443434880bb083e113a412d1830e9e260a3c6d24f18791db661f88488d0717bc2f693c1186915fea10816f034e516c2458c3481b3012c82a883101b223142e19055106228fc390830d06160aac15282ad053a1e54358878d22d214ac2bf801a85bf0b7c4e7868310a519ae39e80fb0cd605bc97b4683861a0c2c155886324220bea06cc04b0b86481c87e876d221a069c33285850dbe1404874910d0cbe137c87c86911062051c245870b2626410c1a683e7249e1e5406c868305a625a23c0cecb1c2623347e146839f3a1a0c0374147a21a1a4482a80bb0cbe1cf487c904710622424424870f02f623041948341028e039448388cd20091db60258b3689c31afc08a44df883e214a1acce870d763a72169c1f905261afc46742938386070435f8e5c83f31afc62241239cf63c747b08ecb1f4e3e4c1ac82d2822b22bc08a81c30382394a080c101104a28e42c58a30822b39bc0e68f10820b03cc8cc40f59c4e259c1b5928b1d0d012e2b385650246013c025808781ea00fa025c115024642c42b2856103e6012c2f985ed0dba425461a8b052a061c2c1a68979130a25844a782072ab1012e624812309a604540d3856103e642c402785bf2252159c2b28507010e1e5406682e307ce020c0258329048a0e543878267019607cc06f81f91272266c62581051c2507e60528ad70d7e26d448a85d509be265a065d35f0d7e08c2043c08707da0f9c87c819c810f15842df81f318a2159c2b287210762186c37085bf21622d5407383b30762493c0f9850703f243e49388293089e021c12f802901a201e4460841b00de1a0c3ff858912f1021e85881f301be013c28382030612032ca2c824509c24dcc48480870bb21ffa270c0e703e6106c03785d90ffe1a0a227c6bf0baa26c2149c83d266e1c3a091c561189216fc89481150ace1f740d38123216a4ef41828c4d0f2a0b541f3832901ba15942b08507221a43e426481090a4213dc227870b014a13844bc893911b204a43c0877d0eda1e741498c450bb222040f68f708527175425684a9052607b40f28dee89c30bec2708231941e2d44765412398921f742b08c490b7e041c0f986af221a43e433382310f2a0ba426481231092108c05e42fb91b206ec0d881a51bed08c62b08565189216fc0d38107221a199c33290f9225204542b38721033a0f9c17d924f076202ec37084c9013e13dc27c914700c61e0c3208231287106761f0819d17e50bee06d80790ac216fc08390f903e6159c283872107ce230410f83b10c36313c628895912a60bcc61b893905f617844814c51a6be1ffc2c69512989f07cc07e495392a625542c489509893045462485610b861cbc626c3050f2a0fb2624c5610b861cbc27a81150aca2f8a622cf1d1cf607347b04be387e20fb4a6487f1063217bc5f14c3f83823d4a508d3c919f5283e0d8819f1d7104569b4811489c328742708a22822b04542df8561020d26c61b58996820f041c4e2441f8d7e4d7a08aca0f0e7615942b085c30e5e107ca109211034e42ec08a92510bde17b43878a1107d5107e2b085c30e5e283c39d8721187e1e541f589b1009e107a5f1cc351423204c325441f8ac2170c27a841f0a4126c639783eb0ac207cc2b38565142221a419a870f136209ec8d382e917c60ad4a20867909420c724d8c301136130fe3978c3f1422035c8349533186928460f98a1119be34dc68a81cd11cd28464298a11139d30fe27a88690762104461ed32f07d52846582839105561afc4574a0f8ac2282e39e91290cd63172504c1cf1d2d281e5038a091422283c4358a0a987303ec4734c37a0ba3a1c76f8f6d0bb2040a0aec8c902b92d460d88b50986b4de42e786bb1b09108e21186bb26bd11f6a3683ec88f33f0423e84791d95242683c8908823f041c08f4c2b8392072c72a4a5d8c6a2972115c1b1036e067c75a411f83f2047c1154c238b3a25f260dc5bf0321303e04a87dd10b52b6e56d8f7b03823d22606cfbb1e3a073c7b04c07980e06dc0df8e06980f3e5c0da8e1e820b04141488f8c816f023c05b4bf38822459418b87b48eab54ac116449b897e00ac24d875497df276c45e4beb8936027a4d4ce910986408a34bc6970d3626a2581c1b716052fa60d581bf1bed2f8e42382e301f92f460db81b51c652ebe5d78fca979b2a440aa85a513e92f2628c85ed152a18325d7c1b51c81144e304904f0a26515a177c2ef036a06c46eb4b13a6360fba235cb1308d6066c6eb4b6d904211048e94b5f927a136c49d4b5d8c4e4a8c10090708c3f077ca0444b38c3e18d429084b310a91bbe31a84250fda10ee377843b14052d6e1da83ec938b07e408f89c496ab544c1b589948f3f253c1798958820f041c3cf85ad0b32301a5a9c7212399078ea3e81e310421b9a3cdc7ed0f350cc61988a26823b1b7436d811c96a306947b043318e9628a2196c32f06620cb47e64b37966e2df4a568b76966f2cdc5e285a717352cde2cd85a1174128fe03680690add273e4b289cf09b628fa59ac2d506152cce0ba92ce912701244494b1781022c5a598c06d00d215ca58dc07b00ee15ca58cc48b0c9e2c5e03e8572950f4b2c9328572836725143a7894a834f05bc54341418366) (ReplayFast.packedGroup 6 0x39b40e98f7883a307445048e5c83a307440e68f4489033fec1b5872d1471107646b8b7c86b339fc7b281cd1e410cde0f688e684bb1f740d381f883273a047b381cd1e55004607c8010829703ec198404b8b122ab201fc0f9218a01ac01f401b80961ccc0a585b3003646120a5c14b00961ccc45d414b80361c840c990fd109e16fc82a814b0096276c1189469016a02ec26f89cf0cd60a0404982af0e7619e20c9c04b00361ccc8c2414b8036178c9034103934a25744b68481137d00f679f8e8f039a3dd200dc01b00961ccc01e80be81cb0b6c83440bf9102262a01ec1030abe158c2f185b90b66012c399801b01ca00f49de93d101f20a9c157829f281a064c0088027029602fc091c6dd0c6a0d24098403d866e00f43ba874b09b62e1205fc01b020616cc2dc85e30ac6157c072804b0e661c8409193bd27a203e495782a7055e0a7c12e9307278a107439d926b01f62c4446a8193203e3d047bb837720220d5c05f40e580960bec3b381a70e66039419b92af03f20cc219bcb031549039619b92af03f2039426d8128866f1afc60342fb9212067c424410380961ccc00d88e0810b1ccc470401b810a1c2c00d88fd034e159c2b28ae509c215840f9804b0e421ccc505873b020e16fc62e88690cca133417d814102050bee13585670aca453c8528aa1063642cc989401b810a159c2b0804b0e42282c39d82fb0b7e13d462e90fd10d219dc25184a1066e453c85292890036469c20843378ac207cc38584df0a4246ac1a892b113da02e40a0896085f715840258733020d040e429810311cd0b7e0d390bb0f5d040e4128c4481bb040c3e440858ace159406e870f04d2220c2b0804b0e42282c04282cb0cde0b563ee853c8597453c19c805e810b159c9a487330aca13842b0808502822712152c0f9007d021631a870f0aca13d462e852106c61994042932a83f700aca7341ed921221240e081ed0d7e25ca0f6c90913361aec3b641e5a55e06760fc88e682074d84306833704ca476a06ec70f0ac2012c50590bb0ac21ccc0f988491212067c4e285bf10a6239c0e0822f1e7d021638785132345012e025808502ea0374081856d162e2c6c2d98139230a44e41864129948a1d2c5214103810a1c84081910d024b1984575410381ba012c081855f010a1454576907705a6178c2e692f30e4204a40918483189a2bac1468cc31a7634749488d508247049435c812282531c845e441238246067c0da8e04820703740258102824b048c0cf81b51c01048e4d381a912ad040e4de82ad01db443447040e585be28da06ec085009603943b380dc81cb30d404280dd8e422baa06cc0e50d761b1a04bc863059502160258103010a2c5c58d88c5009602142b685b323090216081804b0a8a141c31a88c9033a17342d985b90ac6157c04290f9221a069c2128bf70cbe1a448e980d905a606842418097107903664009068812f037446c80fb285e0b0c3ca886305aa0f9c9d78329014a04a43bd877d225a1e7404b854703da22fa04bc0ed024502160ce855f0ac616e431a810301b2021404b906905b6220c17f847c810b012c08188c905a603740ce85630abe16cc2dc835905f618d4283872101f61cec01e8c4d051a0a94156829d024a02149838679289e07ec0f2874b13410bee31a81a115ca069c17d4359915e1dd4118803d09b60b7e3a58a38833b012c08182ed161a23140ce41a184621ae40d0419d8096232408385bf0d0a012c58682ed02060b7c11841038096040c2b685b3230a012c08190f9162e48fc424856d0bc624240cf85b90b662c6c2a284d303861e04a10921110c61dbc0ce83588f0324243c081f9119e035c1719438833b1afc0ce41038096040c39790f91192232c31a85450b72157c21281a723a62fdc4248909033e233e424883d090607043b686bf1e69232e081804b119243e44e388491212067c45c48c98bc64cfa3c0c781121123062f192d28cbb241c35d865c915f25243a5894a8207040c2f185b30096032c01e88818e96263241ec93d16be250c4a0869f128d1e064ee86bb15b51a1647c89e90ea2274a081c04b11c103462c88a208097012c06881750e42040c34241e5895212bc0f28df28d0b05d4390824d11fa0d0c1348399249e0faa081d10d0cc20932068c04b02ea1c8406881030b664b7420fc6610d09040e068804b0e42040a0a3c3430e1d034602585610e42051c2df80d0828f012c2b081750e42170c87e824c820720c4341884e81eb17644648bc481a305d412686610cde443408f404b809603442e685b30b72178c2b4856b01ea43e488690470cbe1984348873d034e107c18282db09c2051c17d88d90f1a233428787811c02384c0818dcc8f1b3c640fdc1fb0386070472c47818a1e12a44c94147828e1e0450784d289c303e49e8803e883f43e4823829283f3045427081f885271e3420f823112f226042c7897c83f307e414988ce883f107c27092af107a1afc1b588cb136a264c0e0850f1ed520f635f89b51f362334703478d828e08c4269c943127e163c49d414796be051c2d4844f8b2628c2043c04f010d0b4e15593bc833b21240e1895e828f28f426d8a2e81eb03442d9804b2309036690881170f190346025883120aa03642df80d1061a0ab48868bf481a3012c903905501b216fc89486af10622fd488690f90afe)) (q (ReplayFast.packedGroup 6 0x281c497918302531d3c59240ad815a273a081c3250065004e08188d31c423e640d68012820701041c68856815b214c020885707f64622054c30f22da160c98d89db0366214c4ac81030e9e26b44e189e112de022620082ce80c70b1c056830b002202a404787210eaa018c2c08831147e1c3c3f6812902f600cc8cb856e80c70b1c82a8831015a0c2c05480110b8644a435787210e1e02240bd879500c64fbc26b42c7815a0044054808f0c6a0b1c39d82fb09650b1e00887210c6a1fb405691112302431c054808f22521cf428988690cbe19b4163867308760c943d140af811e0edc0c640ad802202a405680110152023c39086350fda02bc3d182fb8e421fb40a5c3bb10d2063a057c0110e4218d43f680a92252160443487a30632491c9638079232502a60f980110e4202a400d80af1062052c39a8bee829712fc3aa8841063502be00880a900360c2c0f98721218e297452c870f07762fbc19a83e8815307cc0d380af00220ed40f9814b05f616042df90552226415441887210e1e05ec2b7806323aa0c6c2f98661186a216488683ed051a02a49c088bc86370df438742fb815e47f400840898e1e14440bd806309ae0224a708c350fd9052e0f9814b034f1ccc5f7414b8e1e4604057873b00220ed43908191286216042c186350a421b8442a8445066a1a243468b12815f07cc39e865f221a2fbc0578b3682531c3c370817b262102be387801122521cf433488690cbe44341db833507d502b682a92c680374b5439e4011803602b42dc85e3015e05d40a584390252122c3b383710ae62db425f86e7255e00443908175091615cc28a86e114b62a5485287f1086a2fdc208909d145904a63908359218e146428a9111097e08b495787210dc24bcc0ba8a5b15d6429418d81290906069c05f81b7033e1ae47bb4129825250e485982fb127104a623388d5025222ba21cc7210ac20d663aa884e834f1ae41ac414b815a02bc0ba85e30b7216cc00d81a702964abc1c8c4bf0a3252d20a5d2f301f6052c1c890c7115d0e4697980fb221e0dc42338175072215cc0998487218e488c01384bf11aa02cc094c7a9153e04a426189a9036e24da1c8c5190a25052e97980fb221e0dc42a2884905f6052a1b8c48b1632193c1338438834f1c842b0873d0cd2213a0d0c3710d7e27ba0b7c1bd045606947ac414b9286250449e869714ee251c2bd8f5c815f11ac0d080ad0bc616e400d814b0e7605bc05790c7017d02be58d8b170e4208c406586b9150e2cd418682d1015e0aac1c88a6b14e2182c58c416f88d6068405685e30b72006c2b1855f0c6a069c86392af066202fc24181f90d72004422f8a6a829711ac05685b903424abc2f1801b02962c5c58d8499284205bca2d84870a25126607d90c70661052e8638635034e052a235c01b015a431c2b085b3295d117e1558c4c872354ac2584337897e1a3c87c84bb092e111a0d0c01b015a16cc2dc85e30342431ca5741a1897e208424390c70ac211045fb81a1017d0c2e24c920e85bf11ac8b840ad8036431c00d82df015a4154418830b02f6018c358873d0a0203c422f85c30932218c90891990e420cdc186839124610cde056830b24c20b7c431921120aa466419b445f892a3fda185c0ad0ada0b7c358873d10c6484482a91991062006c22f830b01e207e486388e6861702b4418801b0ada415416f845f218e0c2a22fc72111fa0c3498e94850b850c2e16f80ad0f2a41548cc883100361c84341884f0b16521422f42df815a41548cc88310e420c2c341857f24c20b7c0f6884f084624e22bfc01b218e14049f7858b0c821cec00d8499015a20c482a830b0d061c844279199147e15fc0fc81b326be25a434987128c8314049f780ad106241541858683233219049088c388c83443c0d380968b1702b400a45018036431c056801b002a412c25f94750a02121c8fa44e18c06206222fc3ed028222f222cc693221a0052196c32d1db20cac76843618a3212fa16dc89b14e629b41b08aae81e31c8498f93ef05b61a0a056c4e1003643642e180ad01e10e46473825d8722551208ed547199d02b628a85190ace159424a86af0e4212fc11684590dce4474858914f059642ac02f932f09ae1c3c18d8055213a047415282e9015907ee0fd82f313e21d3c4f941fb93ee1d3c4fd419d8362067c0da8dd0823b01e432081fb20c502b635b864b015a117c3c140f181e207cc2b38565003643642e190c7023a218c9f7803f04ba239a08ec0f10ace159400d90d90b86125435787212422023426b8055054a1c840789211033a0236027931f011a04720cec01b218e07cc908819c8a8f07b449c40f1803607cc078814121b2431c4c08983058b162c4c640f183e6151c00d90d90b861abc86387210cee297436380f1249e0e3c16283ec81e31c8452e90c7242203c43858817066d03c63908a5d0ace1594863870f069a204c15380f103391b1e24a86af07d60fc43ca869321224fbc3ee4677892a1abc39086dd0dbe0ec41f583ed265e48c447b466b837606f46fe4547803643648944513a7621cf215ec6930579138600d84dfa18e2382162c2b105460d3436e84b10589134e5a6874f168911b645d88dd180d03864498f311e963d3c7558f371cba3c9423680e1106d120e62284830386200a241ce6d038239720e8c1d11e1a) (ReplayFast.packedGroup 6 0x1b0434e869b1589022e30880b7036612a404540b79f1a3e9c7c98fb10656179a045c0410d6a2a6442b81b30e3a41ec23a87e708661ef458590330fde4a540458492815b0cfc13381fe80e71cec008801b0a2a14642b0810d0e4217b431f90f90f921a348fc83bb10b608340cb85bf0b06119c0564063807e1c2c2b28721221e1cf432f866d154220648509394807f145428c872126c21c3ca21803f0e7a018c9e682be80c71f8c28a81750dc2081419c8398807f1f8c334801d0dc20d140ff401b8036018c01f92af0b7e16e458680f1225100fe008801b007e122c031872103c615b45988b171636498458c85b32a0a48fc88786a923fa43e403980b7061a082c1a8823f13da1afc196832e847f2bf43a58afe84171a2c8ef86e7096a1fb431884270e8e1b8205bcb19221e15b42d991fd0d522c5c91f848b2a0a2cc411f820b03220b249584073807e006c0f18b190d52443c58b923f0ada16e42d98b1b0022018c0478721016e0ac414f87d3094a182c0398031081642ca158c03f03c60044031801b1632443c2b685b323fa122c5988b172a0a48fc58d80b704161a34354872125621f04a14420b8d1a1aa4047872123be0a8410682b30fda18c40198765099a102c206850483c7004400d803f00c61c8431a81e306e2443c354820b0562023c0c790630b660bb2158c6930a75082e39087ec83c7006c31a801100c6023c96382ed0b662d4a042c31d069d00fe0f1801100c6023c9ac803f218e02142f1801b0415078e01f80850bc616e42d9801100c6006c34981e3032222d4158820b05931e5454342b18b66064445a85e32222082ca6a80bf0ed629aa105c909059e197201fc01100c602142d9803f23fa178c00d8c63121219740d882fa807f0044031808f017202142f185b30022018c00d943f05621ccc198803f0592318c10542b1a9aa0ac40c889090cba4344167c1b1017d08fe34990910321021600d84df0036004417692c700c7006c0088063010a0dc48878371097e08fc42083bb20e10216008835900c6006c04282cf0b6616e40c8879522d90b3e390856d05da297488983bb183502160088359059e16cc2dc819123ae0212167c01106b2018c96a872100364bec25f837d282651f424388c1218e23e434289f5059d0df62439111087a2c6c28f9112847f0dc435485ef0e4212fc11f89c7048616e4410423f8d1651d4a14423d847e218c11e435980c6006c008872106b216cc2dc90d525aa12fc874842b090e00041be8bf70bfe0e321bec359002216cc86a8063097e064400d88c9287e1c841f493a9218e0df4198803f158202fa1f4c3590b66018c88890f9295d0e3642d8b5286fb0eec52e43598036137c031424389162fda031c063002246d400d856d0022018c0c894310b02238487c82430a410b2635f86bb1231082e01f82c912bd018e03185e30036004410583b513b60bee39980be8417018c00885b323ae178c2dc801b287e15148878085041643e432382fb007e1dac43042fb8c8e20f446a82cf86d2248c0dd89a6841702fc1988ac1007e24bc245907705f502168879113223245b403c88630d620a149bd406380360044031801b267e2c3488792a511c243e492c87b3043e26f406c8909041601bc56c8a0c80c70ed4042401b8022006c2d980630321052e35c86bf1ffd018e008801b0b66052c031808f0ac21d545a941a7a4b246120a5c01b002216cc0c8801b0ad215842d980110e42475c86a918700c612fc3aa849b0f364ea2031c01b0b66018c39985612309018e00885610b661c841da83b70e7a19a492f403f91a21ae4497401b8022006c01f905509fa006c00880630e42122c01f856f26d61fb482a883102961cec04787a3282a063a0a5c08f0e161c84894873d103216042c1865f0cda1ac43e490c5015e0ae43018a70807f1c84008801b0c6a1fb43d180110e4218d43f6801b007e023c0a5403f807e004400d806309161c84894873d0b0216fc33486e10fda1e8c04792fd064a418c03386ee807f018c00887210c6a1fb400d803f034e21a41dd87a28367215c02089cb153241ec3769052834f004439086350fda49e400d403f8ace1c2c245872122521cf42c086690d6200fc37085210fda02bc4d7826709c102b63398a0281532ad454e8aa310d62aa204bc581261d006e03180110e42122c04b856f26d61fb4385883101521604370801b077602b424d818c815b025c031848b1166069c00880630e42122c04b856f26d602a42c086e1287e1c2c41888b300360eec2df80ad266a06cc324943121d20b3a18dc85305f71afc17742cf81ce0b3c2ea94ab0bb2106a167c98316fa0b1e2d48b9a84df178420e41b3a6d22cda056c01100c6122c04b856f01521604385883100361cec31490f90c7e02b43248be2815b43e42c185bf0e421f4c13785eb120a2f1200dc01b103243e459b40a9a252018c00887210916025c2b7936b0fda06441dd925b0dc1025e0f98097002202a418590c714b22d6c5f740a9812e1cec03180110e4202a42c085210c6a1fb430d853b077617fca1886c8815307cc04b801103220ed43998191076a2fba04bc0630e16004439091290e7a006c2c0865f0cd21ac4370910d0fda0044a1f80970b0214842df910f03e602a40564097a21e511c04b40ad815a45b43149431031a1b2401490dd06aa))) (q (q (ReplayFast.packedGroup 6 0x1c6009870b0aae037c0f180710026443407081050a6e1322070c55701be4434aa9871f0e160d94299853709920b3c0f181ed0591004e2ab801301be03fc2ab801301be03843aa8bf481c3155c00980e10e42213a070c5570026239406fc71f2aa6213a020d2fd056a44342ab91848027004c29980df0e4616f407088e52aa60102070c5850cca443447240df8a66004c2ab80df256a091c00a40df8aae004c29b853901be031c07085c103c9038647280df818e431c88690f928d2411c264829280831b843f680ae8027051407f81450b7613ec39180410aba155c2ad8525059616f4aa9910d0e1e081487c824708fe1fb411f865f0cca14dc29c842901be07cc00940dfa226025403c803304024c4a009d10d0d22199c32f847f0dfe03f40418847048a099c174841506ee004c06f80e70636224c1aa80e108f10b5e5258b2c8597051427d85850cca44320a2c0410aae2fd40a2910d2aa61c7c299853709920b2c167c7ed047e5382165d10d028a14dc2648105019617040764145a21a197c2ab82052aa61c7c02085390b8e428c02c873d0762064414940e1828a0382020c04128ea16f434788e48083431c25f86630aae1d542ad845917c60fc436f8041069903fe2de88e4813f018c0c8809f063902ae07f80ab07f62d3a164c93f1286161c4a242c58b820ac2038c70b002a0814863807085670f9485842b18aae5424a4c8810852b262c3a2898e83f703c4076407183f6214c038428da5d61d243ff426f8aae2382135d509178653f462b4261982e1d0460c42478e3e443433086e08027004c075423f8e4a489a117cdeb03763a82115cdc30376391a109c983295625f2106c2c51301082e105874f0e9227aa105c9d50e82274a102d0f9090e0cdca3d41ff8b8a172424e8c5c83f7197446680d883c719740dd80d883ab1d847c282511f290356328864700f2098498c80d481eb06c407a40a993ae02a201fc03f112d06ce96d8416832f0c0417f808282df065c0b7822b03563aba0cbc16f04563b0a0cac1b7033e34b20aecbd1154904d6494841c824b1aac05b41239052317207ac1b51bc103c60ce80f11bee06ec75740f1835206946e940eb81d62b7c76540ed931e1d244c140eb83622af206ec213260d036e0d2866a816f125496a87ad097d02b60bf818116c902a66138c1e8117043493c407386d2294c767407180e21aec8024071a0121afc81740638ff60faa020c33b08420102023c1ad05ad0106973870e803725e4008c4db12f5002e008801b02ea04340058041259e04c44dd8515045a1fc43d140418016006c0ba83910016004400d810d02ea010409a80470f8e12fa023c5b30ad212fc24d875510821fc40cb404180360d84005c011003604340058041011e4b1c17685b3031d0106008801b02ea4b3c0058011003604340ba80410b7e16e448f92770b7e1abc08687210992303c0c74041801601042d980470cc203b2023c01b001601042d9933f02ea15d48ea88ff0a321c845758a950e66011a020c00b002201042f786610bda19a49c3910d04861cf42e185e323fa2a4c05f40478c1a2f3434240418022006c28a808b0fe20642005c011003604340ba872100164b3c047813127a24a3c97e8565054a2bac1658a9500e24ac455881948017006c008817500164b3a01fc4ad0952383a005c0110036043439085150016030c370803f0d5e16fc39e83bb29c100fe008801b00160254086916d0f2a0632005c03f0e42004400d804700161a54056873b021a01042f7853a808f443409287328083006c00880ad00c6002c2b2864b04ce1cec385803f021a05d439086950082048c29d4041802202b401f8b5a8017004405683f300c61c2c314803f0aca006c28a85190ac2141c0868175287e05f439085ed0c7e191487c87c915d60c3c1dd80730cce18040459299031a50c40c8889f28b2539c2df80db015242d44738041001608bc05b400b954a002a020c01102fa006c2b080630c5202b41f9863f21f21c842f68aeb007e14543e4830f0776022c0c885bf287e146438580730cce180494c8645113e15940ba810d031a516405490b501b650c4a73804110a60194137804680cb0f441ea8a8c808f3f04023840328ee3e3c7c48e731f5e3e8c78a8fad048e130c0ac8064815328b407e81dd01ba03ac35f828f015103ae1b580eb1d0e3f4c7138ffb052a1f5a075c04110ae03c483d87e70fd21ef43cb921d03aa2cbc09e8be681bb273c0fd848081530b6c3a780a8816f3a3c0e38f3e80173f0400540ad80c600fc2b2801b0a2a14642b08721221e1cf432f86690d6244343708aeb00e64284a98919908d901ce322860f067e476a031c03f0036145428c856100221c84387944301ba1ccc039808b067207cc96688e711762a4435c861f00c5022e00d9355002101ce1a2934a80c703ac4d3403f803605d4008803f0e16018c39d807301161984338953311fa2dcc9a982ba8117004400d803f00c601cc39d870b0c520a342b285150ac2141c0ba817d0e421b8418783bb015a2bac39982b705e242d4850826b0c225174041830108220d4c919836d2296022c2df815d01ea02da045c44d08220d4c610873b0b8611842bc841911ce022c32a865b01e21b0442e84d3100a09d42628ac481e3010413a8856811730841f9808b04de134c1d787e7105a) (ReplayFast.packedGroup 6 0x14667f987031fe1145677487031dd5144e1da83e6874b1c440f4873284a7094c1d2451184fe47921fccbe115fe0e0459542f7aa2e32541fc424791c2091c5e0416582ca0bda08ec11d1a8114163828efe8a03431c24044e18a86042428d44df836a06c46df44d99c4206d47cc438b97860e2c57b4037806e00d46ec43cd89e6150a15ac3cd15ed0a8e15182b50cf113364778bda834b13340d481a51bb113366fd81bb1d650d865818be906c113267ad81a51d891316348868f25f906b60d881b51b9d06660db81b11d4d05960b28de503363aea0b2c1ad0332380a0adc16502b50f361e68b448523382c1488f96896f21ec09c928726fe1ec21c5c381164905561c58154871b21b4623426b84d60e3225ac079103912ce0b8914e895b431c5c3432da51a0cb4577449daa262ed21fac5a50b1a2ee21eac3f515de0f5457f44998e8a2e0a249ca8b0e8a2a22213c427171d121e5c584db16f5120605c94a9017511e623c81b5033e37e223ccf550352381a236c46d036a067c6fd446d88da3d5a23ac4750362067c75944759eae06947604471a97206c40da8dd888db06a4704446b8f962a6a233c0f1076a4622230c741159d117e57a8b2307022eda22ccbb50e962eda224cc2d0e8a30c221ec4530fd510eea38916488730c2492344358e8a2d5a219c433159d0bce1798ac688671f645684429976e1d145dd43a98752528a213c745172110864fa8c9e883b07ec388441b8c52209a20cd235099e48ea201c74117510fe64768bdc87d31ab411a862687bb1d045da43db89ee48021e8d35d06f10f2e31b923c875f018c39943a7821a46221d2cbc329322f021c9c175123d0e469ed8d44870b1ffc5e043699152221c70681991bb9093e36f838482ab04d45e0410586d23fd200bc105002e3f641278ff2801f2f0c0aa800e871b31fc2cb8c14848f2384123438b826a2e3c26c8b8084af1b6c6ad8000802f095c00b43858eee0f1a1c1c7790b090df6a66851c812f046c04b43718ed62f2ca7f8bda86db1b7436d882284cb099410b41c5838a303204fc965013d0da680d8fdb118638c2143c28717d5094ea84825283db07b420a41c586d207140e08f4486d33de40e48f0c8387070c0e08e5486b30d641b483dd07aa29e21b4cab307a22daa1b0ce0b03523d621acc9d30ed22552092c4b702490cfe34c88aa82cf3bcc284850b1ddd056e0ad81671e25058e0b181571e71012e54b804b07150cee19d833e841f1804107949486ab13d428e435180f6531a19fcb2716e2298a19dcb2707f2101450b433782b23c7a197c1b51f550cb694683cb14dd0cae3a48afa85230a447c4431b862e0e3c3da923285ff1ccc47242fb87b62bda178d23515ed07ee1cb81fa85b70e144c68a8d07ae2bfa032c2db00ca29d41ee8b4c85b725c44a783d3131909f613e803285a3168451442cf8baa17642e88fc885970434a4942c9859216942cf8ba08593308c4c642c5a4ca213214ec29d13050ac6158859d0b422ff2158cc2d0b363192156cb4903062ed214ecbb10b322f12149cbdb164e0e0457d426f92022d0c5918687176d09ae2c685a31815098600084af095232fa129c54b17b5093618f837302f60e6c9e193bf0dca0e92123c44917b9091600085ed04172e7c5e58431170108166478431182908065cd83a7178907a60f48013178107a60f4855700262e7a0f4c1e90b7a004c2c38bb483f70e5404141e983d2431c2ab8013173e41045e041e9802649142fa40ff805207a204fca3509b22902009c0130cc2443400988e5040200ae000842b0459004e00982c50055004e01585c104d600ac2dd8013269e03fc38f855d049a091c1698533008207ea015c0ff0e3e004c299853904a616f404f855515d61484020934f218e0b4c078885321f2111449c802b21fe120a04fc2530b7a14e407f871f0026213c9a7824705a6027c8fb820b048a0ab414e83e30d6219e40c891a901e2214c24182c8813f004c12382d301fe094c9a7871f109e16f429b85390a66156c2ae808721460104886820501e2197c332866710a61cf421484830762223c04f42598ea2262a129c2b101fe1c7c4278013269e431c16980ed026a03aa123d0c701fd091693292cb0aed090ea008bc6846728049ff89fc81ff09bc07f8014841719248fb91030aed08062de810683db0b4416e8678818f256c06341cd8ea2289a0d0c749165904ae0958e791e3607347af412b825639ac0e38f0a8257070c0e08e5a808f0664023401784a6096412490b91f99004e00985ef0bda1b740009553085630d4341822d2a66122c8c7864704ce155c5fa90fd0b7616f49638b33102607cc1058001085608b418d812b0341004e29c801311c2005c38f8aea802f004c47081ed03e6004c87c801709e60ac429085bd0212010412180cb0a8d07b600984de802f4094484865d0362176400b41e584c21d243a78c328343068401f8b070e822c22053c46f014d073e238854e828b1be430c40af823202ba082c2550d7903f6385838281bb191406e40e7881208ca070c6a70a81029e07480a681bf062c3c440c79d06394c0e78e6280e3521c1c98e53039239ba020c23f0321004e00980ff0026155c00a40138026554c88686650082432498d833500c501062ab8013218e037caa9871f0e1601c406394690082108c1b281f90591)) (q (ReplayFast.packedGroup 6 0x34000842b045a0572117c0010bda26dc4ec8431133907a62ac81e8840b00042f682048417030c2b0820a825b17b42f7812c841700340ae41a381da26220cfc0010856268c9c585f72719062615f80010bda0912061c5e52712030a0aec0010bda4eca08ec5090a1e33f2061c00d1305029e000842b2a9e367c65b8cd9014e367204fc2bf000210ac3378661097217b4aa78d591332258c103895080f305a400ac9890e822632006c00d031207ca006c01503120004215866100f200342ab81e9166608b439890fd020d0236000842b021a0232006c015033e1c3c03c8661000210ac0c4866f001a12e49be834315ba030c3ee815502b9003603c801502ea0624000842b0cde00340999055004e29c2046c22d251d01e60cf801503120004215866f0bda0234a8681e90aea068c0478a71045a01e407c820a811b11940cf870f002a0624000842b0cde02340478a710c6a4152046c6690346284440b85cf011a1f742e185c9023a1cf441890bb21b2097404f408d8cd219c436b93ef011a1f0c85d82e6823b205c33486710bde17cc2e492af0e7a08f485d82e904ba0e444fc92250239067e12b80150e16062416a819f233a07a42368adc833f005412b82d5000210ac337866109720624979819f01861f742e4801500161f74330910d0e16062433888fd16e628b49568b27072208bc0ef837e872317bc6398ae3188229543158c9085ab00540ba848b0e16062436e85ed0bde0e44006856f03d20d24096c267278100361c8801503120004215866f025a08b4006928f05a90e4600a8189000210ac33793b5250e14f411694690fb9095e23280150e16095c8ce87550721095e31a8256872300540c494690fba54cc96380b51422009c04f942104b9095e00a81890bda17bc41893c0802b1c4412b8014848b34f46a28cad10a2354200ac711048a005436b836d28210056388819f048a062436b839106da43f400a43918cc24da428083430e610916388824504af095c03d95630e19095e0c49060848b119412280010856023c3378a712a661c32122c257031243f41c6420b8d06082a064c0c91a9d062623c8245000210ac0c483d10ac24a1c599822d07210626122800108561b6c3309157221a08b49e8818923090f461e885e48723503c3d341a387224f6c68f81a319d1091612283d1000210ac33090fd221a17942b08485845a4612122c4790f46008c36d8001085614ec8ab808f07a219bc2f2856b0ad20a941168a7100f21a0c122447987a211e40cfc19f0f0d11e61e886d708ca11b42b0836c88db2ccca08871087a3178c3868711072705dca9981ee8227044c3d143039786524418141ab804601a40994195832a34840d58d46866f064495d90a885672f0c492862d124d04562aa8114841301b40359504833f067c0da8caa822b07cc1e881150e3e44ca0a4c58124b9045612390c7022904be0c0817f16850456129812f0b7a04540a48478825f04542b68478822b091c097872f0716091c08a82b307c2094c09780f1068611b428a814983a209aa08ac247218e0e2c129812f07a208242de85c1066e02e416980bb004e01dc1c981150a7e4cbc0a44115822a12142414337825e0e2c19b80f0872728742cb8a2084130e2c12383e1025e0f44104834308ae0e4c3d382d301761cbc176855b0a910e4e886846d0cca14dc10a83930b0a0e7a104c247025e0f4487c80f105a602ec03d82ed06a20df4104433786862bac29b846c825f04bc1c582530b7a06441f08246825f0f4419b812f259e01dc27e838b067a094c12383e10322025c2df90c70a8104be1c58337025e0cf42a7883b0dc1153e1c58337067a094c12383e1218e06442c085bf0a8343e4838854e813f027c2a0454f8c8e05541b88bae88eb2eec2cb8b86866f11d4129910f0716091c1f0910d21f2431c0c884c50c8e16042df918900e64cbc075884b0d720cda23cc2cf29dd11d61e891fd16b6431c2c0948d04a616fc0aa80ea866f2c9c1fb833688470d4421143f5800a4b72165c66d0cea199c16543e5861214721f1c3f505390f461c583e5048d0e2e23c82470716153c2b992590aba1cd4240438b848e11e42a783e30a02094c123854f07c615cc9278795060a0e6c0f9847507160a4c1e8935e8ae711e412384c50a9e1cc41f190c725f91556aa98246839b073451244798aaa153c123825324b21e549278305073607cc236857308f10e064ff8a27070228122bad3cb195a35140dc8ce88ae70e1414983d18ea223ba1b9c3d106e515562aa854f048e0ed4129847388e6443226fc09d0b06063a232d38108c908be11785a30b4a28e2117ca330b5a295a0e5c22b2312072c0e9822e8457137c1154567830628822aec1f302dd152651181f3039a15222adc1f90a932f6c5d48bc1055a15244454515859e14522a7c54f07ce155639982468a9f018c92482468a9714346ce4163a18e058a2a3cf05038e399219bc09f14a9036e06d8ddb03523ad207ac0f51d9206ec7084163a1f2473a0adc15b02c60cdc7d44541939e295229dc10d0f450746009800a818f031c35f81d08a2b06445e187070a2914de28a87070ba22f0a28ac5151c0606d47b14515833e06a470a4209859e108c10445058cba2f6c28a87070a09052e0a590270d763fea292cc2d192a30ba290cf9f0bb63e7228fc3e70281) (q (ReplayFast.packedGroup 6 0x4b720f2c001245d07860009320838b000498f41bf80024c920cfc0012131062600090ac82f700044344169800242aa0aec0010cf1055e00086e0828f1004596412d90c64944927840b063e1aa48eb887926ba04b2097c4530eb504b6aa18714824f000492340a7814e298a08fca2b023b28943a08a28811300042da919d2a1a0d94231854280571a842298089027a089c369802a821723ac5d64107825e159c50941018df210f2077c1811121039e000817323961b82072c2e306e9038e3ca895881ab0c14a0782c48193120c07281c481870bcc54040a98002145a053ca3b09b6291a04fc4051575023635f8a24802b00544c7408797462e843a08b9e80f300041b2405b970e2e143a08b8080a73ff406a404b81de225201dc03b08ed00ae37c9058801b038c31740098a06039a001c3ff0625000600181f30001000e01580010bc6554c36b836d000200343378101230a43f42d9854d290605a403c82610e7e3002000c00d000210ac2f685ef0be6000c043806b00a6015410480091b423544493892b274608649b489310b4a229a004c087001a17b42f7808d00122294456862d114d00260438053001a0824000842b0006027c0d5808d0bde17b4159804b00b6042c253850700a2002402a81b703c204542a5404b80ce01540298021000217bc02580b50b4612bc6588cbd0c26229a046c087013e06ac283805100120034104805500a600042158d1d1b6e055c04684a700b6042c286408d810e0034001820900ce008400080b519860234257889c813f021c034806d0006003431a8577018601e406485d3122d021e000842b045a021a046c00d036e06d408a8cb6810f047c0438003001a027c130811d011a029c65681bf022a3512053c5d7036a32fa04fc09f0c6a003433089e321fa041c9b4873101760bb4009826b13bd027e00685ed0bde0c0c04f85a30b3602a4053411f8006047c0ae8d50823f00040ae877f1b7612a42eb8996823b00345e185ed0bde30443168c12815317b42f789b2814f00344dc409f828e167c046c229001a267a043c001085608b436b836d00064e24aa98200809700342f685ef12262434316890a8007554c2f285ef0be2000ca73811f0aa60004215848480070574000842b045a000c6a88d4d095200342f785ed015230745328c248007000c0ae8001085608b42f2800d0db617b42f785f10096021c2838553292e023404f826109520b4c6dd811d1b3d027e000842b27be08b42a285cd001a17bc04f81690b72002c5f6812d1816309434f8c02811b0004215822d001a17b42f785b321fa049c0b4808d014e0984054408782ba1794000842b045a00340bd80871b7612a412b809f02d216dc005417b8bca0574000842b045a00342d990fd0b5e05a458d810116664b1c053826108ca08a2025c15d000210ac9ef822d0b9a00342f685ef186a012c283812d06e236ea096c00d000217b42f784a9025a3074612881514ca1fbc3af8db6824f0004215822d001a16cc87e808d04c21492025c15d186a0004215822d0bca012c0438257095236ea025c001085608b400690fd0b5e2c6c0258b33024d05760068766828f00342f685ef17f104b625484e8824f4b1c232411f8bde17c42d785b108d1021e00685ed0bde108404384ef0b4e1644604411d8e5a1082080cbff186227a42d48c6881870e84006820900aa01442f685ef114222b445288a70c5a049a053c64d001a00046dd8cc30956027e64a8448810f00342f685ef17f600342f685ef18b1012e00685ed0bde191c0a3400d809600340ae81f280971c34025871080f30474000404b8726003602588fd010e030c385866100f24f340808731001a22ec08f408781861984000842b045a0404398817b009600342f785f10b9a15642b0856929ce021c04f82b10549027e000842b045a198439880a70e5a09845c2407982021984398804b001a0004215866f0dba17b42f9809f069e44ac31a84bd045e22ec08086610e62030c006855900f1027e000842b045a012c95581010cc21cc4006812d277a027c3968261134104b6025810125560afc0618661009603e4080873104d205ec42690c510c62394330804b04d218d408087310ec623ec122404b8056012a08fc5ed13b2067c4e8404b83ca19c43308101023e04b438793cd05721cc436e8c35031243f41e282050bb2012caaa8d3c840b00041ac8c150952367a0c4c6710cc24f3415c929b186a09840c485d918290796061812d0ac200340a3cc35045d04b610580c302021984398811f0e1605d436e85ed0bde4f041338349020e422487e411f801a047c61a8635045d047e33081010e62030c000842b0db61b742f6870b069604b49fe8af915f6455c3fa800b11c90406000842b045a0b54330910d023e08f4061817503ca1c3c0a3944321fa08142b28087275a097408042d5847a030c2b08b3321fa107a11ec0c30c6a1d5411e80c28563091400588fa847b198488681e9001a01e631a822f001601e2102cb331931047e33081e5000210ac116823d0cde44343878c35040a18d4a21811e840b0ac41028c5283cb0004215822d047a030c0f48661091644349b593850ade18d416a826103ca17642ea8d4c83cb30540e881e485ab19bc4f1811fa1fa047a12bcbfd297630b2122c0010bda246c4878431125908f6061815d8ac2) (ReplayFast.packedGroup 6 0x12645c34423976a165c8638b808843431c093849f1111107e92c8959079226244a7896112fe263c34c840704e21ce443f87b7052e52f220ed15908d64d8c88e842b09a907fe0fa826903fe106600185e488071d1426641f5881607d409343f589f20c9c0ab43e9849a1c421f2d0c716ed0f3ea0f934885bb0b7420b439f8b6e014c096871107361c3204ccb99218e2ddc2cb897c80531ac4390802909c602621cdd37302ee17921c1c51d093e148a1a7c4d316910c762cb8b428613000c9434307a1ee132217cc2090f450bb6001851c815702ac8a88a2a84af48ec17387d4820713cc8ce80e7099500860108102849f008418e404580420112004c0210011083e010820e844b008420e420d80420f920fdc021069d07d6010824e83e300841c141b3804207ea0cbc021032d048e0108122810b008404241ab80420bb20b2c02105f1037e01080de8287008489d413380421de208cc0210eed020e010877080db00843b1406b80421d72034c0210e99019e01081f480a30084384404f80420c22019c0210065011e0108082804b144497d402387c60832010c8b1008e01a4033802503e2008c010804f00a20464831806b01f6461c2c08257045a04c2035c89900ce008408c9063008e01a401281f1004601ac8c38581076a08b409889da80d7011c036814300d6019c08c830700d200940f8804f00a207e447a4119808e009492c822480db009423f405580261712023c0691132019c01281f1004600840c6804701e24f4401290c70449011e0118021031a013c034802500aa04cc02380130e5e0e7c8864047844a00960b281b300ce008c010802500da0fd402384df21f2179400181ab088e29c41f4404787ea05941e781b3113201a403380230042013c0288119073649c492c813120c6011a1fac1650366008c010818d0bca0e6e44c8003035603c486393d084af2264011802101e20fa40c641658736095a023c8d902ca011c29491ae879f0f3c1fa839b11f50fd644c891d126616bc2cc892087d32264027805107a303c44ed83b503950f3e1e790c70366226403480670046008405a80f102660bcc47143cfa30e16bc47143c38ac217921cdc5b30b7216dca2e806700d207bc0108023031e046447888e308a6236a12bc8fb11e9050e2068142844b19cc47a41438286089412b412b8d1651d208cc055009e014409541038232040c0c6431d863a055a0cfc693033d0e4e1ea898d06cb0f541b283cf12e10e0634d848d09b6131a1b7c3e9046e10421b2c3d512c107de49789cd03ed0bce86390f90e3e004c58a82e700060bca044d0c700064744279871f0111004e88686890d1e004c1b2871f05e601e48ce825280270d943998557002604545ed924113cd0d96399803908e6431c87c83650aae074408a898886cb4814179836f243d0c6e51283f716910bce27984e084cf07a413342ef8562260a004c009024d0ac608a8732849b155c005422b8b7a002a113c6c3063501162b285230e1a0114388421d89a220820f0d1f703d24152053c6fb014d06ce034806703dd062e379875681eb221420283f7169d029e35082270c2d02960c38491246d014e2ac800a809b4654179404b83c2054201cc4f3056100c6299800a802f06cc1e140038ac2154c863836507261ccc00183e121f2158400b910d0d22199439990c7098a100c62e85971769005e1c987330e3e178c00b830301e1005e1c9873300060f8488686910cce431c87c855f0ac615842a99257076a4224075824d09ea16c42d9818b292e109401880f5043a01342378039014e45b487f80d300a60b0c17793c3002e029402540a7839608ac05384c3084d09362b1873300060f8484483b50aa6495c1c990c721f2158486a949709f2093493b839b03960e0423840038e66431c87c871f000613d42958303292d0d965c0849907a1000e1c98553218e000c1b28b8107a3002c5c343658b2e2ed40058bba80074434348856109260e4c2a990c70ac20f445ed86990006165c1b243d18726154c3a28a2516922ea45da82ad07a10d961b28b810e6e0fd420c4003949e2d8c0018c6e883310d45ac440385a6120405d928308450fd634c8745115630121e8d04907fe194a1c9c553072615841bf427d95a6118413e42818db2147213ecae90e822b52107c28104f903be4a6897701de2d9a0f5c725071e0c7c41381eb22ca0bcc3e2820e8743100c63d4393801626220f5c31f071e07ac17983748083497402042cd81821ef440592150d7e0b321c8c40715850dfe4c7837193121d144c5436d944a1d145134365946e1d1451a40039156000c5559139161d0b2e09e8b2a84cf1c4419a8266830706040c18a1880030004165436380020fd2151c00105450d6600084b2869f000421c434b8002133a1a4c001083107b600081ec86270004996430380022baa020c001008108fe000823e85e70004a1942ed800222da04cc00101310b9e000845685ab000422d42c5800212c20b5c00102d50afe000847a8567000430a429b80020a6a158c00120dd0856000821480bf000402f42a58002522a135c001109d09a6000950e84cf000486442618002438a12ec0010f61095e00090ea848b0004841423d80024c72117c00125e100160008004845b00043f842298002453a105c00128a1082600087ec840b00041b142018002))))) (q (q (q (ReplayFast.packedGroup 6 0xdf201cc00d075d00460068131027200bc27c8162801b003400890c71702165c5da80570b522e7a006d0c7002200e4006808180be165c2d48b9880bf52cc5bb400d8022003439983e1218e44e42d985af00be29ec59d8b79170e0cfc50e405f802200e489c805f0b5229fa02fc73307c2003400885af007216cc02f85a91745017e34c85a9167e2e5c4558a1e8073015c38f90c7001a004439983e100be0b540448b15067a00e413785970849017e02f90c70e660f8400680110792041c0408a1d16762dec5bc8097170e16e42478b7529f61a6c1d640978d321bd4366408180221ccc1f0831d0022017c2cb8a21174a020419f8bba8103004439983e1020e003400190c70322017c0519139010238042dc8486810302ec07b85e480bf0044863913914f6165c54140578e660f84006852b000613d40b1939f0bc900464c4800d221a19ec39983c907c2431c89c90f90e3e015c4bc894f130a25c400882730b72263c34c805f12d6025c0c1405f8bd2430c3f387ab0b62260202bc371001a1ccc8638979131e16e4008400d801a260c02b800d0346260c20f8989001b003439983e121f2017c1778081012f1c7c2098415062e0e3c413923501de470c0c488130472192a040c05f05de1ccc1f090c721f21c7c02c8013144601345e0800b0e220cd41a181570706025c07881c505a607e202fc733022a003439983e1218e44e487c871f0102104c02f8317071e48d40779165009a1ed2040c1f3059e44340f986650e66431c89c871f03a20c0c105808125fa1754075408183e603c40e280bb02b2078451a8c5d0b2e293202fc26700be1d2423a405f8b1a2ed2006d10d0cbe44e487c871f001a060c39e8252801b443432f873d0019015e12c8988801b068c1298733001a0f8402b833b01ea068202bc73300ae44e486392fd03e6020438f9189067a017a006c73307c2431c89c800c8103094c39983e1218e44e4040800d930607cc02b824325fa003202bd10d0cbe1cf4076873307c206a402b81f3059e06c42e281e904a506c6886866522721ccc2c2872f0dbe08540f08020835344e487c871f062e094c0d4882a81db094c89c90f90e3e060c07641a980be48d2076c1f30e660f8402b80ed067648940cfc5d51f7503b639983e1218e03b40d4819f00af090c02b41a981da431c0cf910d0d22431c97e80ed0e660f8432f81a905d607cc0c68243074d06a697e80ed07fa0a340f984d8833f1d24a5f419b8e3e1c844724183a46a03bc41541598baa120a056c1770159008e2e680228187030c5d4407b8d522d72022c07b008904fe1a98292824b119c4ed40bd820e02f2082c72706c903be0ba834a81d31c941fa40d3894e461205ac2b7020902be24a8124801b00348c440ad82f253a202ec0ef00ba1d04156405d815a0172050c3c70cce44341e0408b83d21c4202ec18314a100d677681b1037a3eaa010c2630619003602b86a31446487c0f9803500ba38340e2853b0116023c2c08021045a39d40478f17021a4ee49aa81310a0e3ef403f80770a2202d483181f7094e0f6c0cf800d1f710086351822d27724d540f283cd21c2008202eca2300ae487c01a810d130601740e380a1164a04f45d380af24ee02542c085bb045a1b8c06940af814237240458581036e08fc74640a1821a14ec0c680951b9101764c186a31be214ec0458133036e3cf40578156806b015c90f81f30336012401a86ff0d46288c4c180a1288606d402e8fa502b20c0c7de80e9035204fc88f90f1027a141c3ed93b906520e1a0d4c25103823e2a074c0e91f75028605092bd065d066e4c181b51e2d015e0f9805714460bec4c1819b05ce0c1a0cdc98314463d6c17d80fb038a06d46ff40579446260c02b81f306d2487c0cd81a91c19070612a824b1f3207f47c8419b8382066c6f8405783e6288c17d81c500ae0c1c4c14057a43e015c07d42fb8e4a1c8c17d433380f2467217dc8751a610a7617d8bc48027004c2de87270539004e4c18bc50b7a004c1c642b9a31a467a108c79f1311011e0cb827b0d260af415c80b10422011a14ac17d024501b603680e30029054e11683130825038e071806d117616cc31e40e3931a01b6399801180da25ec008815313020f2414a898b091a22e42db910d21f224e44bf8691130a0ccc278894f0c6e261c88783f301c60f843c9897081c70f244b080630cfa038a0a9c06d052a16cc4c181d1010307cc167406da21a108407687330842263c3448691129e1c7c4bd8011094e01b40448561070617940b885cb09ea1cbc9cf842302c501b64c2848d0d36129c4be86eb086201b4225858f130216bc4bf8939009a3d2c09e896b010220fc0a9944b08362582040c877100a528c0e984c680db01ec040939f00d9108ea6990888843016421080530bc910864c1841f80b21ccc0e882ce883b140c019418787f612440c386390d9e1b1436586d10cb10db6972821a84d3431c938871f06b24e7c00190f906f907fe93881f503fe07cc201826906da28aa134c1ff03e6498c92c841f04d21272201c12721f22224863849e84d3498c0fa925925d60774134927108062ea44c48acf15f62a2437a818124ea17742cb887f083a2e3a201d26303ea4964975927121f21084201441f83fe07cc0fa926304d249c420f842303ea49c486390f9084210942cb8428884b) (ReplayFast.packedGroup 6 0x1840bd80790e66015c1db806280f3017c51285b311cd018602f85b31446073402f8a25002216cc51190d9143a107c168405180a20ec40bd405f823e00de01b90c714390046008805f01d6287a01dc1770075017e0088037143900fe392868f0e6a44a41d9815c8023431c0088a23143e16745144011a18e28a401f8011145500fe863811c806f003c49c4011943e16cc0684005a6924e7c16081ef028601840088005218e43e4007835103c62e02008d39f03e60044002c00500c20bda008c309002100169cf81f30bc616cc00290c7002243e4007837d00bd00160f985b3295e07cc2dc85b70b66178c03081ef01e64e7c16081430b9a00ec9a480050a46208403c819123ae495c50d8795254608ec327824903c62f6c593813f006e141428c81830376371c01f8161208a38b203cc0b5034a493c1fc859908bd00160f985e30262043c088851b0e420012035c00f1701018601d81f300bb178c388403b807607cc16083a303424e7c0a185e300ba1c8c2d8835900c20ebc88690f90e1a049c32f8133222a0d9c9894061816a01441f8806125aa08ba030c1f30bc60d542d980fc80bb07cc01d934905820e8c9cf814300d6025c916807901020d64392872100c20f5402e8d2c810307cc04b85e3021214741c186030bfe02d4041811905f901e60f982c107460684035922d0bc600ec0f780f3273e050c33192fb29be0f6c1ac8beb2a62083403c8299046d01ae0f9803b273e0b040a181a107464d2409c8081218e01ac05ac3eb07aa036a035c4bf25f6198c863831f249e0f141e383f100d6296412d85cb092e4b9c8af4041a966026201dd34903e60b041d181ef034203cc9cf8143016a018c06f90d523ae05640f984bf29a204240a58063076a0f240ee870d008218a42db816707e2026487c910d00764d9444688f320020e442274167897e04240d341598d46056422190c725aa0fc410481aa82b30ee420180e9245a0fc426f8fe314b20aec3468444815f02bc221414b83d2158402040fb82b22e3a06fc0b50342037c03140b583424d2416083a3273e050c05a80fb03221a8c2c0820481f706849a482c107464e7c0a180b529a21a8c38c820501f6052c399858101b246cc2cc849c82971ccc16d40fb856e4cf42c0816681b3387c0dd8eda816b53440f9939f01f6052c9ab92e10e324ce413286670cda0a2c304873d03f64bec22580d90e620b6c05a811f18ce101c567414b83e606442d9939f29a203ec3518209031a07cc9cf870d0ac21ccc24d80fd810e16a402d40fb8d4603f410480fb09be12fc97d84bb26721a2c0c8943106aa523a07dc6a304121ccc07d933901be4aea07dc191286216042d983550fc203ec04340d98cba03640dc814a83430b041cc419d832216c4321418982ee1e820c1c9c118da166463c416785820db20b1c7411601056e5958be514522eb434c86f682b32e4c3a08b94822f0c444b0410983e6178c2914107801a2bc207dc39300c6059a076c0f5140903ae51485a714390336099822c80f3158428e84f907b600cc0c784cb0b961254291843f0502439c8638079019a03ac3498a59041e01ac15f80b120fe06cc07d83eb02de24e2075c5610a46110486380eb00ca0fb406d947f02dd033624a90c702324b9498a806b07e20e3c1ca81b30682105c10186b3019a50dc84084d680d7125411e8a59082e02c403540eb8ac203ac29187a5097d03ae07590c701da15e400a843f0ac20f6ca75922d0b72040c136918f10421aa4887931303220dbc1b3825f05c20b8c1628287006605a410640eda18e1c8400a40eba18e260400a85b3130603ac86380a313c903ae2d990c71175028e3a78988811b2fc42a88a3880e7189c352862280930f94007d369094e003401d81dd0e66012400792fd0a02530c0468230801f129c01d81dd0e66012405180ed001e000c51185e101d5003e886865f21f20df41c18523091204240398621059e179400740ed8e6601242d48a1e814700ec0ee87330092033c2d18a22809300ec0ef81dd094e003402492fd0a02530c11886bf178217942d48003173d0126051803b03be077425380ed033a04940e481ad287e179402482c681db028c01d81df03ba033c2d48b9b01da165c5d840ed8e5e13d411f40cf801a0c242f240a3801a0f9a01fcdf31c7e14a471d403b8b52168c253859701da028c083803b173617942d485a3094e165c07680a3020e00ec87c947b007e003494390f9094e51ec2cb85a917321c7c0e292fd0176530ca46823100ee1afc08b84a90f1a292201dc00d221a199401d80cf18ba03c4a61804904621afc0018c7e819f1ccc006806325fa144c024800305de132c067942d1bd5033e511813b03960254067823e809343e41c185e505dd00ee399800d21f24eb42808deb00920564842851321124d54704815b1c1a01f43248e1506ae1c1c10f81d500760e2470787df0212206c0e78e1082b31ccc0068063221a199462e81ff0a024eb46f582f3022b2884591813d1749041e00681f3020e534404b8c60820f003487c82c1043e4e7c25392830b5202242258af3173a081c45140ed8b2e16a42d1800d01da0454a688106822b03b42d1800d022a4d542f28a84822b165c2d485a3020f29fc5418a8509ea0bb2076c5970b5229fc3978a82812f0034399826900c502260f9939f0006)) (q (ReplayFast.packedGroup 6 0x1924035806f109a00e42e28055096e022c0a04039a6d20c143ca803880df4da40018649060a015c01f80f503e61c7c93182290a3d015e044805903221ccc1da84728013002455c403f800607cc037936900b200fc19683e7032202f47ac403f80b2000c02b85c50b861abc89480a326d2102c25a80bb061600fa02bc06b26d21404399805703d2026488640898012022204cc059000602640f9806f0d121a3c823813e814701ac00183a500d6000c02c85c501461c42083c1e9246903d6004800d12c1034615c82288147002c0048afa80b3431c07a810700b22e1c2d1898e80b3041c86380370146034400181f3022a028c863815501ea016438f8fbb0b9213ec0a94115820e002419541078006002408340f58006002407a8107801a2bda07ac0f50012000c006841f15f503d686380a30342000c15840d183be060c912405981ea041c0688058820f0fcc23940f587e611cc39983f3026608fc88680a3000619943c740d18146000c2e482a5019d01660048058813f034404f405980b208ca076c2b5130502e618d8b2680df000c004806e80b3016405c40cf81ea0b5c07640b980122c0205ac4170566104a035c009000601aa051c5bf00120034044c00315ee0cac580406b8716258202cc3ff15dd01263f4813d02fe077c99440418b4a028a007c28302b9002602480090006012402090c700b2003c5be4059a18e003c3a48b8680af1c7c0814049800601040d1401f89ba007a020c0390006010486380570092084a02bc17b0e5e0edc399404986521c7c3ca9259218e000c0f9825d0092003c090830516fa23cc4884041a94a000c01b80410e3e015c5e1898300262e9c5d892590f2a0604005804d225204b45428385060a2c941eb813d1e5647f4781405780ea015c01b871f24b21e54182805903be25ec10885c10bbe002c026812d12fe3ccc09e896a80b31e5492c804100ae0164035858d042101ae020805700b201ac2e0858d12f501ae00192590f2a0c140f9800b0a41016600181f3006e1c7c5c58bb72592170492c87950016013409683052a2604547884057800607cc01b84dd00ae4b2492c8795060a544c7ce405789821634863818280831bfc03a898900061bfc194838a8007431c03585e300d6000c160939f001a0164a11804100ae318487c85b9089604e4044405780d6003487c805680d710640354089936e01b45bb406ba18e010400185b30bca16dc2dc800b016a26dc2c7899c8083002403a80030b6600341cf80388013431c0354003a18e002400690f900050026004804112f10026020897d0b1e0022020d0c7001215e402040038006431c02b85e4801300248638981001e2dea02bc73300c6022402b400980120582049c1750bc9002687c90c726d2041c0bc81a5019e059c0248121001a1ccc1f38037001242c405d92fd0172024c46c80770b5e1892004c037001e04941c8840500122c720d2d0c7034905e687c90c702ce00349cf82c118c2112c0bc81a58b6206860c1898882f30034024803b000a05e438881398ca204e2083d0c7001a25840078106830701b44bc4167801a000c863872f06aa02240674161931e003c2564089a9a2022209ccee5027201d4217413f827e3f142858ec682b300dc0ef8bb08297052c0a7cbbb0e822ee20a5cc8707ba32120a3cb4f0e822d32085cb8b1592121c9fa410184e60e72039c14f02a201f4017802d047601ca071c3fb08a6030474a40bf87f6029203ac0bf02021d4417780bf00ea038c085411d84e209d453a40e3801e16e4071410b80ea02fc007837e80eb02fc00680bf00ea431c4bc4075817e01d4863842480eb040405f875105de01d4863945e80eb02fc87c8101006e02fc3a882ef021604740c08491218e2bc453d8b7f07ae18dc1e5867d107e2114219882f0f9a218c2db934d00ea2c8208ec5b3218e2dea085d369017d040605f898b001e431c5c140bf85ee091c085874b017e16e45c840bf848e0bdc2db803702160bdc123815902161d2c5d58147165204f437e811d05ee13c4248810117aa443c1f9840d15a2030405f4101892213c433f871708a6040440f8530828f0474085874b048e0bdc2dc85b70816493c18f833117222eac2d9910f10f2051c5ea822102890476085867f0e96091c17b814b10c616e456883310b6604720a5c10b0e962d2c12382f71652052c5d58331026205662d9845882631bf438b87290261052e12385b705ed042e17b810b0b6e091a052c1590fce20d4052410b848e0bdc2dc8bad048e0bdc085910f07e616cc0a3833117c21c6c3788b930922052ca8594fb106a20cc885815915a6218c0408b2b21da1c04098415984ea0b320a5c24705ee16cc0a3910f0816052a085c24705ee16cc198810b17c1052e12382f7029616e45c9414b8662052c5698b2b08022eb427880810182124405fc1db030202fa0a5c79505ed051e22c8bb8827f14242878ecc827304e4818850f1dfd04e628585091df104c618a83f709e2195ca7d84f1293904765db8b4b030e2e42085cbd70c66042a088d25700fa0902087c31905ce0d3207ec775016a26b42ca899081e714d418940eba36a104a06fc33502ad03462038146813f027c56a40b5932a01b44e4409784e2029a040c2cb175900de01b8a290022288403cc5991271018601b88e680af09a40f940118022) (q (ReplayFast.packedGroup 6 0x5ea082c4f50e4604e45a4924b02f60c4c18783230642041414a83a881eb16cc08840e3819a2e7a00cc24b003103364c485ab027102962e88f1e8023038c02080a5003603340088ba6819b1cf4357801b17190046071801b0dfe443c90480a5019a2f0438e800b0cfe04045df827508a60e742488bb100220fec01580fd02aa217c3f387bd10161152071c01b01c5033600d80cd01c7060c00d81f301ea038a066c0410036042c06681c716d10336066801b1446029439e86af2412443c57b8b8d15962efc5d380c1005603f418f924f02f64ee40ff8983173603d446f410b814a006c89440a58216029400d81f0814b029400d81119782010409c40a5822216f439e86af2412006c030811d07f6029208ec74f0341044600d8012814b1d3c0d08161014a0452085c10b0a7e049c08585390e7a19b410487108217006c08581f303d20b3c009410b8b7a1cf4357866d221e006c93583bf21aa1b7c08585572961042e38694f90a8503d60d7803701ea060c09f81390e7a482435781a102c210041fd80c10346059c18f92e303fe07440f981ad0ba239f207ac0f5006e0024080840107f603f40208b4517820c7c0e08013225205ec2d58b9a82032b3c3a78aca81fb04a459340f5a4120022079c7d5246a03cc02640e38bb2067a06ec5e9052e1ee436a40d180160022061c63f0e1902fe205801a8163079c0e18546815b06a411680d280f301e44bf40a3839653ba046d2350ad60d2203cc015131205e449c89710cfe01e44c1808d12b216e44bd81870b662602046c0791306006c0bc893912e2103c4b585b302622602023c711072e09ec11283010162011c1a0825a80f301040bc401ba412443c2db85b9003602342d9807902ba052c0a7814101ea047c24880c10df2114c0a2812f09ca0884403813b06f2436c18f94fb024901e603c80a3011a16cc8879315063e030c1b940a3a36a01e62dc85b7221e006c046873d0b66028c92780ad0e56166403c89750b3225642cc8187135502b632f8b61149a2b8461d80ad07f6030410e886f1d2e3a4c2548c0a815b2d846368a4d15c230ec0718c82814702342d9873d003616e439092af22da49fc03592d501de03c40ba408d8b7216dc887801b040e00da00dc5b70016006c9f485e4803716dc00585e50b6e002c03a85b3017e04b439e866d0cbe02b400d91eb05760624388401b8b7216dc005806b00ea16cc05f812d250200dc063817d0e7a02b496a81bd221e1c343888629073608b4275801b036a23cc2ca9512803721cc08580fd092215f441a882d0d82006c26d859916f2023405140ad8b6e002c2d9812d25021cf432f85b900d602b427f80d0815b03dc88780ad0c0e03743888177028502b605681ee817f16dc00585e50b6616e42db800b00d64fa405f80750e7a16dc0058101246a018c22e8a5e820316cc0c885b7250203460638036818716dca83910f0222088a05fc0370b6e002c88785b900d602fc06181610342030474183fb02cd030e33f80c3158e2e945c481871681030e03a80c3167a2b1453e8b8b07f604c41e98ff5163e48d406840c38366030c5a18ac907f61e12061c67f0922030c55f8a6902022b32061c4910cfe04740c3839d168d02fe35d80c32a2628542a88b47017e2b320bac9c902ea16544ce4209a37653148dc420784122ea202cc0c109e2124402c857c82d305a40d1820702c108265938acf17a600ac5c74207805606820ffc1ff22da0f1a0aac2f1178500360068154840b0d0c01d42038ac22a9c28e41ff850a47b20fec723083a093a0a3c6a10df60d72001c003028d03f600180fc81f7000c07d405b8006016a040c0030101056e001815a811b000c04641fb80060a720f8c003069d008e001802283c7000c1c941e1800609f20edc003222d0056001801483af000c16d41d580060f520e7c003048d073600183e28397000c1644065800601920e4c00311b9071e00184d28383000c45d41bd80061a020ddc003166d06e60018b5a82bf000c0af41b780060bda0d7c003035d06d600191b28367000c8d241b1800646120d6c003230506ae0018bce8353000c1f641a780062a320d2c0031709068e0018b2a8343000c569418380062f120bcc003131905d600189e482d3000c5eb416780062d320b0c003172505760018a6082ab000c63e415380062eb20a7c00318f1052e0018c428283000c573413f80062f9209cc00317b904ce0018ab6824b000c5b7411f8006321208ac003177103d60018c9a81a7000c1f840d180060fba059c00315fd028e0018c2880cf000c5d0403380ce0a240f883c70942128c1938032813305bc17c89da81233cfc80e81d31d1d022e00181471691022600180b30556024423e406d8006141c2d480d30b6201b2043c003097e0dac02d406f8006021a035d27f0bc9016641c87992aa2075a02bc44d0799015600185b70b5e0bdc0a5855900ae1c9402a40578006047c0a5818105ee064402b923507d60f54696805480af000c08f818105ee104c0678d3100ab040c2c98086807f000c0a74039800652ba006c00314ce04f459c400991ca000e006800301ea0e2c02b803f000603d40f99369011200e40a083e70f2a002201cc71f04ba05a402a40098072015c01f800301ea07cc9b4800905bd015638f80d08073015c01f800301ea07cc9b480590e3e) (ReplayFast.packedGroup 6 0x3ec03784db00c23bec287902c80c3142c2848ef680bf47849d0858480bb04ac3f984be80b306a403280da80af001c00a4053a46a004a027c75306b5013600d809e809743d4a7b85ca808309fc15e933d088900f600382528073023c13f82a10a76004ca1880848057058c0594027a46a01d200ed50118560102009c039007a00ac01b8063003a00640ea801300964eb4086853b29ca301c35f8090802700ac01e8063003a07540c88037009a006c2df80132232012c7d58e73275a009a026c04d007a06440158063003a07542c1858128621a8c01b804f2232012c9d6908521124d5400093b92a0201fc32480cf06ee0b6428d87d3048a1112027c5b10011013601e802b00c600740ea92652112012e351803713b600d408981c5158201069a38f14803b00f400e86a305f10076015806313b600f4086802b03aa018c0c8818d013a4ee4844807d26aa0004a1880ff0d463ecc00e82170c92179401581d500c6004c1488a84803b01f403f8a590082012c00e87d30c75012e154829b0e7607b2020ca5f056e1f4c10d403d80c600e40f1802b006e0d840b78195275a0714058403983e600ac01d805d00a100c60c986bf007900b62e380550b95004e015803703be06b45a28019005a00ac01880130e42002c03a85ab173613d438880e706a900b601b802b02fe03b401681910056018c0f981591eb100c65e38741003100b62cc802b803201e400fc1c10b6e0052006c00d1e4604ca007c4f5009e12940074007803e00b42d98007081a00ac4ac402d803e10340038101034100ae56485990341007e00d800700321cf4358801e804f074c78a401f823a2b2a003c007003e16cc2dc816112f616645c5401f80a2004401b80070b720b0c00c805300d616dc20583f3018216cc39d802700e600ac00f813d00721c44916826d005a260408a872d1caa0ed4438878a805b014400c800700a616cc008840b0b720b0c035803701821cec2db802700e60fcc015801f027a00e4388837b198e332c37e805909e213940be8181089a03540bc807b2452394c3948083044208443fb83df022d009e2db801107e6009c015c15312fe16645d240278032014c00f802b130e012c5d9401f8032014c4b5804b1645001e00380510022102c16187250032009c00f802d00161d3c1828037010206d402685d11e6500b601b801107e600642e0804102c2069c02f87bf049a0ccc02b401f804e014401b8007003e0b0c00c940f005a00c43a7805f822a161c03340318b82004420587250032467419984b501aa418406b81f8805b009c0288011000e1cec2e18261005a04542c481a4805b00643a78006804f014400880070e76102c1f980190b7a16fc1158027006200b401b82c300320c143a781a300be0584059815302d2069c92a87bf06221bf403987bb0eb2341c6848f330a5a149c36a4031858600640e48019005b08bc0308019005a1d3c0b0402d803204d401b869d058603043a7805f0166054c0b481a506221bf48ec8073234214bc0d58f511a2e2024293814c800f007c02880110e76102c1f982c30032288c00382f5070a060c4748b25281e19fc57b86e9062202242de85bf045e2e9c5c68b7d027a03040158381177e1aec404880f23b21fe43e88799177a17e42fd92530b5a07642168436800f01440088a23003e102c1f982c30032060c592867f000e2bdc116940f09ce00c43868305150a18a41388097177e18fc5de85e9004e2ec40708b8d0b82017c0458f02804f08b427a80a2800f001c02880110816060c51182c30652009c1828a8507b200b42de815100be034c795402d83062a141ec82710022102c59283110dd21c5c3928bb1005a2e9c2e186fd09e216542c880dd16fa2e6c88e8bbc805b040ca58402780a200442058007003e1cec0c18019144607cc009898302a216645d885bf045e04d4064899a800f01440c180110e760c9c00389830b322ec40bd822f0375001e013802d005e0144008873b08160b0c00c8305150a001c57b81fd01d252c2003c271005a2c940c1801107e60b0c18883d9000e07440498bbf014a18a431f867d1779029638a93a70c45024e053816d028d022e0c08982803f007c11685810047008c044c1cd130501863a781a2803f014400883bb02fa1c9400c8061011217040f285bd003e004a044c0190022102c1da81c103e601841dd83bd001615c402f808903be0292044c18303f63c542cc8bb102f64a140cc401f80321d3c0b08115003e019a02fc019010203f43a7813d174d014603a8019803204e42cc89888097060402c4049a9aa0222022c725021d00ce03f8044803300cc00c81ce806700cc09c801908b100ce00c85b3036d00660718bb500320124028803280932ed4025856106aa012484494d10125012e5da8019001203a40bd804b07760042025c325024501265da84f5045a00665a481051752289409c8019176a03d41a981050b6602e40248bc08033002407a835306762ed43918105019a04e4209806f00be022c2d8856123ba012c07d882107420c5409c87170dfa04f47a38f431a1a114429384530e5a1ca443388650fca21f43e791052426210c2fe921906be09dc13c8185126a0062024c079009213b207ac0f5020b2ed42de813917be1d0c2d78bc081eb2ed45d480e3164e03d402f8bdf001216c45c78105063e)))) (q (q (ReplayFast.packedGroup 5 0x1cec00840098012008c00e800703a2004c0f9871103520d0c07882ab00ad008e0048007004616f40c840238012008c0d68037000e05f400e83c9002e059c0d1815307ee1e4440640238e9e0024351801d000e07440c880130b562e6c27a80df02bd007603e801d004e004c19c80230e4605ec054402780120074012c7210e220fa4135401d8012001c39081f30131005e00e8025002e014491d807e802f007400b81a9007a06a439280d300ce1c9401380a302f607940fa85c4804b005c01280d303521c9403d8017004a034c1a181a9068e011450d8052804b00940284053803a094a012c01d03e6009407786a3032900960128027863e0c5c0094025803a0094029926905fd009600e86a3021a00940bd8083026d0096086819125761ff417f401d802e014401286a301020c7c00e8027213605aca6880ef02f61f541c7946f23ae0ed42048375044e550a013c025002e0144351802701a6019e0dc80f2804f009400b801d09fe014404080bf0e3248ec1e781d701b2009c00c401d804a005c033801d012a42c48b685b1031e046c08680ad13b5019e028802501021a8c00b84090e3203cc069401d80da0144012806b00a2009404086a3002e00dc02a83d10406052418980ad03ae019c00e406d804a50fc2f24027836a1d04a934025804a01540288017078617942b58027002606a40ca8348804f005c3929263040205bc0f580d2804b014400b85e3246a034c009800503ae0c7c03b817101b60f1401280ba802f014400b8089004d005e00b8027010201b403392e0804f009c03682fe804f005c03690cb0101005e00b806d24d2004c013808500f1005e013806d011609fc00b408b80da009c0098085082a095c02840858e4a1c8439180ab082a02f4698402780da498c0098019010a066c0ca85e3004d02160369263002601e600c80752476023403c4081810a004a036c01900ea0204036808b002648d40688018811701f4036c06d0113178c91a803b0e2101b6044831f07be020403680a107860524093406d81120f7c39283b500da03c415580cb003101b6114830302e61c4202dc06d0b26016c825803e8113020401b8013062e0e3c91a808529d601cc2b4856b0112065c00c80cb068e4bcc21d80e503f1022620a80ab0faa4bcc18340858d460644041c5810625020602a810700ff004c03ec007001101ee181923480f348d40cd80ee80af032c00fc019003e015c03c40738b6e002c00c406780aa1a8c033806b8bca0f0c599406793b6080c0a4815707760262031c2c1273e062a030c74102b500562d9805b00de16a400a405fa73e017c00c85e30b6616c439181bf00b6) (ReplayFast.packedGroup 4 0x24000805502921a8c00285e302ae0edc4ed40058012000403a85e5000a05dc388400580aa05241168004800301d4004803700aa005c1e1856103ba4a04000851d00660d54873810909ee13e4388816502ee01a401d8395018a03dc007817d0322475c95d84df000e00b401f806100220cdc8f582e5068201342cc800c80230ed405a804120d6181410c400f801201d41e1856100021474019816501ee1c4406280690e1a13dc1408109002e01549408037018e00942dc800700220a642088027093e030c2ff8029001d009e00394df050e54c41b7820c804b002403a83c3000200cc2b0851d0e2201a400b8055250200dc06280c702ca03dc1aa81dd082600b401f84170232060402186b305d201841068235016e11d2000c001001201d41e181712692005c02a9281006e2f6400280c70046104c18c91ef068653aa011c171000a00245ec87732692005c02a928100ea00dc0038025040a0d1401882b700c9000600480170002006c00380ea8003002403a83c3021a05f40b8934900460644a7280ff000216c4001c1dd001200dc02a801705820184209800301f6187417283ab03c1008e004807507865344351817d02e24d240ee856100aa005c18c80610ee61c441b18205068a021c15b86bf051e2a3a00ec05b00dd002600480748023)) (q (ReplayFast.packedGroup 3 0x1d400480170b66006c03980070bca004c208939f044a03dc0d8804700b1000e00480030b66001c0c8400380121a8c0be8001002e00140c880ff01d6033c2d88583002200340ce8015000619b404d92fb28fe0a8c01c400d8012015400b85710d4600dc8c481c50019004603a8009002246240ed80348023178c4634005800201bc0048055002e15c43518075006e004400281c501f235f415782ab054e0a7c9639051009600ac162812105ba018c0274025888e110c057812b00590046000800900aa052435180110776055a008c00900aa005c2b886a300ea00dc00281c5001a003e2f1845c801b01c435f81f6800b) (q (ReplayFast.packedGroup 2 0x1d40008003000a001c2f28215001600740044007801201d40008003000a0154985802f0ee62f649cf8023004a12fc02f81b0800b426c0354003800200240018005000e03c49cf801500ba412a003c00300ea0024007816f0196076c02483b101f20aac01080d2800b0004002806f0b2600fa002c0030002) (ReplayFast.packedGroup 0 0x7c00c800900aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32247 : (runProg 6 (evenMask 217) (s32247,get4 s32247 0) p32247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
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
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5931 := (m.poolC false [39] [48, 60] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6035 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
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
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6187 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6211 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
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
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h96 h104 h110 h111 h120 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32247 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,Z7655,(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z4951 u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1570,Z5670,Z1570,Z1570⟩,⟨Z2599,(R Z6773 u104 104),Z2599,Z2599⟩⟩,⟨⟨(R u68 Z173 68),Z3885,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1059 117),(R (R Z5118 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1848 68),Z5821,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2756 53),Z6972,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4467 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1211,(R (R Z5351 u32 32) u96 96),Z1211,Z1211⟩,⟨(R u121 Z2126 121),Z6170,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z3064 64),Z7173,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨Z603,(R (R (R Z4830 u32 32) u78 78) u96 96),Z603,Z603⟩,⟨Z1398,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1398,Z1398⟩,⟨(R u111 Z2334 111),Z6462,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3417,(R Z7383 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3722,Z7743,(R u65 Z24 65)⟩,⟨Z917,(R (R (R Z4983 u32 32) u79 79) u96 96),Z917,Z917⟩,⟨(R u65 Z1694 65),Z5696,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2660 u123 123),Z6820,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z228,(R Z4016 u78 78),Z228,Z228⟩,⟨Z1108,Z5138,Z1108,Z1108⟩,⟨(R u117 Z1914 117),(R Z5871 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2819 53),Z7038,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z459,(R Z4636 u120 120),Z459,Z459⟩,⟨(R u121 Z1276 121),(R (R Z5434 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6236,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7200,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z657,(R Z4847 u78 78),Z657,Z657⟩,⟨(R Z1445 u96 96),(R (R Z5615 u32 32) u96 96),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u46 Z2362 46),Z6550,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3472,Z7432,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3778,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z968,(R (R Z5008 u79 79) u120 120),Z968,Z968⟩,⟨Z1755,(R Z5734 u120 120),Z1755,Z1755⟩,⟨Z2701,(R Z6872 u104 104),Z2701,Z2701⟩⟩,⟨⟨Z301,(R (R Z4262 u32 32) u96 96),Z301,Z301⟩,⟨Z1128,Z5228,Z1128,Z1128⟩,⟨Z1977,Z6010,Z1977,Z1977⟩,⟨Z2882,Z7071,Z2882,Z2882⟩⟩,⟨⟨Z515,(R (R Z4742 u78 78) u79 79),Z515,Z515⟩,⟨Z1325,(R (R Z5512 u32 32) u96 96),Z1325,Z1325⟩,⟨(R u111 Z2233 111),Z6302,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u64 Z3266 64),Z7255,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z706,(R (R Z4872 u78 78) u120 120),Z706,Z706⟩,⟨Z1496,(R (R (R Z5634 u32 32) u96 96) u120 120),Z1496,Z1496⟩,⟨(R u111 Z2444 111),Z6715,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3543,Z7461,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3830,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1006 68),(R (R Z5052 u79 79) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1813,Z5780,Z1813,Z1813⟩,⟨(R u117 Z2738 117),Z6917,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4434 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1166,(R Z5288 u120 120),Z1166,Z1166⟩,⟨Z2044,Z6082,Z2044,Z2044⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7113,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1367,(R Z5562 u120 120),Z1367,Z1367⟩,⟨Z2280,(R Z6378 u104 104),Z2280,Z2280⟩,⟨Z3353,(R Z7301 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z771,(R Z4896 u78 78),Z771,Z771⟩,⟨Z1533,(R (R Z5650 u32 32) u96 96),Z1533,Z1533⟩,⟨(R u64 Z2474 64),Z6741,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3589,Z7567,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3683,Z7665,(R u1 Z9 1)⟩,⟨Z885,(R Z4955 u79 79),Z885,Z885⟩,⟨Z1590,Z5681,Z1590,Z1590⟩,⟨(R Z2608 u122 122),Z6782,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u1 Z186 1),Z3950,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1067 117),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1860 68),Z5835,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2784 117),Z6980,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4490,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5362,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u46 Z2147 46),Z6187,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3072,Z7180,Z3072,Z3072⟩⟩,⟨⟨Z644,(R (R (R (R Z4834 u32 32) u78 78) u96 96) u120 120),Z644,Z644⟩,⟨(R Z1419 u32 32),(R (R Z5599 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u46 Z2350 46),Z6486,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨Z3424,Z7401,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3729,(R Z7785 u104 104),(R u65 Z29 65)⟩,⟨Z938,(R (R (R Z4989 u32 32) u79 79) u96 96),Z938,Z938⟩,⟨Z1706,Z5700,Z1706,Z1706⟩,⟨Z2666,Z6824,Z2666,Z2666⟩⟩,⟨⟨Z251,(R Z4038 u78 78),Z251,Z251⟩,⟨Z1115,Z5163,Z1115,Z1115⟩,⟨(R u46 Z1935 46),Z5962,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2843 117),Z7044,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z466,(R Z4658 u120 120),Z466,Z466⟩,⟨Z1288,(R (R Z5440 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2198,Z6250,Z2198,Z2198⟩,⟨(R u64 (R u46 Z3170 46) 64),(R Z7221 u104 104),(R u64 (R u46 Z3170 46) 64),(R u64 (R u46 Z3170 46) 64)⟩⟩,⟨⟨(R u46 Z661 46),(R Z4854 u78 78),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1470,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1470,Z1470⟩,⟨(R u46 Z2366 46),Z6594,(R u46 Z2366 46),(R u46 Z2366 46)⟩,⟨Z3493,Z7439,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3787,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z5017 u79 79) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1763,Z5758,Z1763,Z1763⟩,⟨(R Z2714 u120 120),Z6889,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨Z306,Z4286,Z306,Z306⟩,⟨Z1146,(R (R Z5239 u32 32) u96 96),Z1146,Z1146⟩,⟨(R Z2002 u47 47),Z6034,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 Z2918 57),Z7075,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4748 u78 78) u79 79),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1336 u122 122),(R (R (R Z5517 u32 32) u96 96) u120 120),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2248,Z6318,Z2248,Z2248⟩,⟨(R u64 Z3272 64),Z7263,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z711,(R (R Z4879 u78 78) u120 120),Z711,Z711⟩,⟨Z1500,(R (R Z5638 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u111 (R Z2452 u79 79) 111),Z6722,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨Z3550,(R Z7474 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3840,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1013 68),(R (R Z5060 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1817,Z5786,Z1817,Z1817⟩,⟨(R u117 Z2742 117),Z6924,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4443 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1178,(R Z5309 u120 120),Z1178,Z1178⟩,⟨Z2056,Z6110,Z2056,Z2056⟩,⟨(R u57 Z2953 57),Z7123,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4799 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1373,(R Z5568 u120 120),Z1373,Z1373⟩,⟨Z2285,Z6410,Z2285,Z2285⟩,⟨Z3373,Z7334,Z3373,Z3373⟩⟩,⟨⟨(R Z782 u32 32),(R Z4901 u78 78),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1548 u96 96),Z5655,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6748,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3595,Z7586,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3689,Z7695,(R u1 Z14 1)⟩,⟨Z901,(R Z4961 u79 79),Z901,Z901⟩,⟨(R (R Z1600 u79 79) u96 96),Z5687,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2613,Z6786,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z207 65),(R Z3978 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1088,Z5127,Z1088,Z1088⟩,⟨(R u53 Z1885 53),(R Z5843 u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2788 117),Z6999,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4502,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R Z5399 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2156,Z6202,Z2156,Z2156⟩,⟨(R (R (R Z3101 u122 122) u123 123) u128 128),Z7190,(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4838 u78 78),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1429,(R (R Z5605 u32 32) u96 96),Z1429,Z1429⟩,⟨(R u46 Z2354 46),Z6506,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3462,Z7414,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3735,Z7810,(R u65 Z33 65)⟩,⟨Z947,(R Z4994 u79 79),Z947,Z947⟩,⟨Z1729,Z5705,Z1729,Z1729⟩,⟨Z2670,Z6839,Z2670,Z2670⟩⟩,⟨⟨Z270,(R (R (R Z4072 u32 32) u79 79) u96 96),Z270,Z270⟩,⟨Z1119,(R Z5174 u120 120),Z1119,Z1119⟩,⟨Z1957,Z5978,Z1957,Z1957⟩,⟨(R u117 Z2847 117),Z7056,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z487 u78 78),Z4704,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1305,Z5444,Z1305,Z1305⟩,⟨(R Z2215 u47 47),Z6260,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z3206 u122 122) u128 128),(R Z7232 u104 104),(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨(R u46 Z665 46),(R Z4861 u78 78),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1474,(R (R Z5625 u32 32) u96 96),Z1474,Z1474⟩,⟨(R u111 Z2429 111),Z6622,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3505,(R Z7447 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3794,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z984 4),(R Z5034 u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1776,Z5769,Z1776,Z1776⟩,⟨(R Z2718 u120 120),Z6904,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4318 u32 32) u96 96),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1157,(R (R Z5244 u32 32) u96 96),Z1157,Z1157⟩,⟨(R u111 Z2020 111),Z6046,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u57 Z2927 57),Z7083,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4756 u78 78),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1340 u122 122),Z5521,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2268,Z6342,Z2268,Z2268⟩,⟨(R u64 Z3281 64),(R Z7278 u104 104),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z719,(R (R Z4885 u78 78) u120 120),Z719,Z719⟩,⟨Z1508,(R (R Z5642 u32 32) u96 96),Z1508,Z1508⟩,⟨(R u64 (R u46 Z2466 46) 64),Z6732,(R u64 (R u46 Z2466 46) 64),(R u64 (R u46 Z2466 46) 64)⟩,⟨Z3575,Z7504,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3866,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1027 53),Z5090,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1827 4),Z5794,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2748 117),Z6935,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4452 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1182,(R (R Z5340 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z6126,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3002 57),(R Z7131 u104 104),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1389 u123 123),(R Z5583 u120 120),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2291,(R Z6426 u104 104),Z2291,Z2291⟩,⟨Z3382,(R Z7347 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4914 u79 79),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5661,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6755,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3632,Z7638,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3694,(R Z7721 u104 104),(R u1 Z18 1)⟩,⟨Z913,(R Z4977 u79 79),Z913,Z913⟩,⟨Z1659,Z5692,Z1659,Z1659⟩,⟨Z2639,Z6794,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1100,Z5131,Z1100,Z1100⟩,⟨(R u117 Z1905 117),Z5862,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2808 53),Z7007,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4566,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),(R (R Z5418 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2177,Z6213,Z2177,Z2177⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7194,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z653,(R Z4843 u78 78),Z653,Z653⟩,⟨(R Z1441 u96 96),(R (R Z5609 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u46 Z2358 46),Z6534,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨Z3467,Z7425,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3741,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z961,(R Z5000 u79 79),Z961,Z961⟩,⟨Z1738,Z5722,Z1738,Z1738⟩,⟨Z2680,(R Z6857 u104 104),Z2680,Z2680⟩⟩,⟨⟨(R Z279 u78 78),Z4162,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1124,(R (R Z5195 u32 32) u96 96),Z1124,Z1124⟩,⟨(R Z1973 u104 104),Z5994,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u64 Z2876 64),(R Z7062 u104 104),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R Z492 u78 78),(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1317,Z5508,Z1317,Z1317⟩,⟨(R u111 Z2222 111),Z6274,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R Z3237 u47 47),Z7243,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z669,(R Z4865 u78 78),Z669,Z669⟩,⟨Z1481,(R (R Z5630 u32 32) u96 96),Z1481,Z1481⟩,⟨(R u111 Z2435 111),(R Z6654 u104 104),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3534,Z7454,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3809,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z990 4),(R Z5042 u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1789,Z5774,Z1789,Z1789⟩,⟨(R u53 Z2732 53),Z6909,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4426 u32 32) u96 96),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1162,Z5251,Z1162,Z1162⟩,⟨Z2032,Z6062,Z2032,Z2032⟩,⟨(R u121 Z2940 121),Z7107,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1349,Z5531,Z1349,Z1349⟩,⟨Z2274,Z6362,Z2274,Z2274⟩,⟨Z3339,Z7297,Z3339,Z3339⟩⟩,⟨⟨(R Z730 u47 47),(R (R Z4890 u78 78) u120 120),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1518,(R (R Z5646 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u64 (R u46 Z2470 46) 64),Z6737,(R u64 (R u46 Z2470 46) 64),(R u64 (R u46 Z2470 46) 64)⟩,⟨Z3583,Z7520,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3881,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u53 Z1043 53),Z5108,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1834 4),(R Z5812 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2752 117),Z6939,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4462 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1206 u32 32),(R (R Z5346 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2119 121),Z6142,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3013 57),Z7150,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1393 u123 123),(R (R Z5589 u32 32) u96 96),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2295,Z6453,Z2295,Z2295⟩,⟨Z3390,(R Z7364 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4933 u79 79) u120 120),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1566,Z5666,Z1566,Z1566⟩,⟨Z2581,Z6767,Z2581,Z2581⟩,⟨Z3641,Z7645,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,Z7660,(R u1 Z6 1)⟩,⟨Z859,(R Z4952 u79 79),Z859,Z859⟩,⟨Z1571,(R Z5676 u120 120),Z1571,Z1571⟩,⟨Z2602,Z6774,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z174 68),Z3886,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1062 117),(R (R Z5119 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1853 68),(R Z5828 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2757 53),Z6973,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4468 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1229 u96 96),Z5352,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2128 121),Z6174,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z3069 64),Z7176,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z609,(R (R (R Z4831 u32 32) u78 78) u96 96),Z609,Z609⟩,⟨Z1409,(R (R Z5595 u32 32) u96 96),Z1409,Z1409⟩,⟨(R u111 Z2336 111),Z6466,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3418,(R Z7386 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3725,Z7752,(R u65 Z25 65)⟩,⟨Z922,(R (R (R Z4984 u32 32) u79 79) u96 96),Z922,Z922⟩,⟨(R u65 Z1698 65),Z5697,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2661 u123 123),Z6821,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z248,(R Z4026 u78 78),Z248,Z248⟩,⟨Z1110,Z5146,Z1110,Z1110⟩,⟨(R u117 Z1917 117),(R Z5931 u104 104),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2820 53),Z7041,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z461,Z4650,Z461,Z461⟩,⟨(R u121 Z1277 121),(R (R Z5435 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6238,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7206,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z658,(R Z4848 u78 78),Z658,Z658⟩,⟨(R Z1446 u96 96),(R (R Z5616 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u46 Z2363 46),Z6562,(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨Z3475,Z7434,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3780,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z969,(R Z5009 u79 79),Z969,Z969⟩,⟨Z1760,(R Z5748 u120 120),Z1760,Z1760⟩,⟨Z2706,Z6884,Z2706,Z2706⟩⟩,⟨⟨Z302,Z4266,Z302,Z302⟩,⟨Z1129,(R (R Z5235 u32 32) u96 96),Z1129,Z1129⟩,⟨Z1984,Z6022,Z1984,Z1984⟩,⟨(R u57 Z2914 57),Z7072,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z517,(R (R Z4743 u78 78) u79 79),Z517,Z517⟩,⟨Z1326,(R (R Z5513 u32 32) u96 96),Z1326,Z1326⟩,⟨(R Z2239 u123 123),Z6306,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u64 Z3267 64),Z7258,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z707,(R Z4874 u78 78),Z707,Z707⟩,⟨Z1497,(R (R Z5635 u32 32) u96 96),Z1497,Z1497⟩,⟨(R u111 (R Z2449 u79 79) 111),Z6716,(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩,⟨Z3545,(R Z7462 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3833,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1008 68),(R (R Z5053 u79 79) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1814,(R Z5783 u120 120),Z1814,Z1814⟩,⟨(R u117 Z2739 117),Z6920,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4436 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1172,(R Z5294 u120 120),Z1172,Z1172⟩,⟨Z2046,Z6094,Z2046,Z2046⟩,⟨(R u57 Z2948 57),Z7116,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4787 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1368,Z5563,Z1368,Z1368⟩,⟨Z2281,Z6382,Z2281,Z2281⟩,⟨Z3355,Z7302,Z3355,Z3355⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4898 u78 78) u120 120),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1535,(R (R Z5651 u32 32) u96 96),Z1535,Z1535⟩,⟨(R u111 Z2487 111),(R Z6742 u104 104),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3591,Z7568,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3684,(R Z7667 u104 104),(R u1 Z11 1)⟩,⟨Z888,(R Z4957 u79 79),Z888,Z888⟩,⟨Z1592,(R Z5683 u120 120),Z1592,Z1592⟩,⟨Z2609,Z6783,Z2609,Z2609⟩⟩,⟨⟨(R u1 Z188 1),Z3954,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R u117 Z1069 117),(R (R Z5124 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1864 68),Z5836,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2785 117),Z6990,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4492,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5366,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u46 Z2149 46),Z6194,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3098,Z7181,Z3098,Z3098⟩⟩,⟨⟨Z645,(R (R (R Z4835 u32 32) u78 78) u96 96),Z645,Z645⟩,⟨(R Z1420 u32 32),(R (R Z5600 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u46 Z2351 46),Z6494,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3425,Z7402,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3730,(R Z7797 u104 104),(R u65 Z30 65)⟩,⟨Z940,(R (R (R Z4990 u32 32) u79 79) u96 96),Z940,Z940⟩,⟨Z1712,(R Z5702 u120 120),Z1712,Z1712⟩,⟨Z2667,Z6827,Z2667,Z2667⟩⟩,⟨⟨Z254,(R Z4039 u78 78),Z254,Z254⟩,⟨Z1116,Z5169,Z1116,Z1116⟩,⟨Z1937,Z5966,Z1937,Z1937⟩,⟨(R u117 Z2844 117),(R Z7047 u104 104),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z470,Z4676,Z470,Z470⟩,⟨Z1299,(R (R Z5441 u32 32) u96 96),Z1299,Z1299⟩,⟨(R Z2210 u47 47),Z6254,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u64 (R u46 Z3172 46) 64),Z7228,(R u64 (R u46 Z3172 46) 64),(R u64 (R u46 Z3172 46) 64)⟩⟩,⟨⟨(R u46 Z662 46),(R (R Z4855 u78 78) u120 120),(R u46 Z662 46),(R u46 Z662 46)⟩,⟨Z1471,(R (R Z5622 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u46 Z2367 46),Z6602,(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨Z3495,Z7444,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3789,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z978 4),(R Z5029 u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1764,Z5761,Z1764,Z1764⟩,⟨(R Z2715 u120 120),Z6892,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z311,Z4290,Z311,Z311⟩,⟨Z1151,(R (R Z5240 u32 32) u96 96),Z1151,Z1151⟩,⟨(R Z2003 u47 47),Z6035,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2920 57),(R Z7076 u104 104),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4749 u78 78) u79 79),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1337 u122 122),(R (R Z5518 u32 32) u96 96),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2264,Z6322,Z2264,Z2264⟩,⟨(R u64 Z3275 64),(R Z7266 u104 104),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z713,(R Z4880 u78 78),Z713,Z713⟩,⟨Z1505,(R (R (R Z5639 u32 32) u96 96) u120 120),Z1505,Z1505⟩,⟨(R u111 (R Z2453 u79 79) 111),Z6723,(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩,⟨Z3568,(R Z7477 u104 104),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3841,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1015 68),Z5061,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1818,Z5789,Z1818,Z1818⟩,⟨(R u117 Z2744 117),Z6925,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4444 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1179,Z5317,Z1179,Z1179⟩,⟨Z2083,Z6114,Z2083,Z2083⟩,⟨(R u57 Z2954 57),Z7126,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4800 u32 32) u78 78) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1375,Z5570,Z1375,Z1375⟩,⟨Z2287,Z6414,Z2287,Z2287⟩,⟨Z3375,Z7335,Z3375,Z3375⟩⟩,⟨⟨(R Z783 u32 32),(R Z4903 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5657,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6749,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3596,(R Z7599 u104 104),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R Z7699 u104 104),(R u1 Z15 1)⟩,⟨Z903,(R (R (R Z4966 u32 32) u79 79) u96 96),Z903,Z903⟩,⟨(R (R Z1602 u79 79) u96 96),Z5688,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2623,(R Z6787 u104 104),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z208 65),(R Z3986 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1090,Z5128,Z1090,Z1090⟩,⟨Z1893,Z5855,Z1893,Z1893⟩,⟨(R u117 Z2789 117),Z7001,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4504,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),Z5407,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2164,Z6206,Z2164,Z2164⟩,⟨(R (R Z3102 u122 122) u123 123),Z7191,(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4839 u78 78),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1430,(R (R Z5606 u32 32) u96 96),Z1430,Z1430⟩,⟨(R u46 Z2355 46),(R Z6510 u104 104),(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨Z3463,(R Z7417 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z954,(R Z4995 u79 79),Z954,Z954⟩,⟨Z1734,Z5707,Z1734,Z1734⟩,⟨Z2671,(R Z6842 u104 104),Z2671,Z2671⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4138 u32 32) u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1121,Z5176,Z1121,Z1121⟩,⟨Z1969,Z5982,Z1969,Z1969⟩,⟨(R u117 Z2848 117),Z7057,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4716 u120 120),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1310,Z5493,Z1310,Z1310⟩,⟨(R u111 Z2216 111),Z6262,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R (R (R Z3207 u110 110) u122 122) u128 128),Z7233,(R (R (R Z3207 u110 110) u122 122) u128 128),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩⟩,⟨⟨Z666,(R Z4862 u78 78),Z666,Z666⟩,⟨Z1475,(R (R Z5627 u32 32) u96 96),Z1475,Z1475⟩,⟨(R u111 Z2430 111),(R Z6630 u104 104),(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3527,Z7448,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3803,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z986 4),(R Z5035 u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1782,(R Z5770 u120 120),Z1782,Z1782⟩,⟨(R u53 Z2728 53),Z6905,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4320 u32 32) u96 96),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1158,(R (R Z5245 u32 32) u96 96),Z1158,Z1158⟩,⟨(R u111 Z2021 111),Z6050,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2928 57),Z7087,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z546,(R Z4760 u78 78),Z546,Z546⟩,⟨Z1341,Z5525,Z1341,Z1341⟩,⟨Z2269,Z6350,Z2269,Z2269⟩,⟨(R u64 Z3285 64),(R Z7281 u104 104),(R u64 Z3285 64),(R u64 Z3285 64)⟩⟩,⟨⟨Z722,(R Z4887 u78 78),Z722,Z722⟩,⟨Z1509,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1509,Z1509⟩,⟨(R u46 Z2467 46),Z6733,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3577,(R Z7506 u104 104),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3868,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1032 53),Z5095,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1828 4),(R Z5798 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2749 117),Z6936,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1186,(R (R Z5342 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u121 Z2112 121),Z6130,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3003 57),Z7132,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4819 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1390 u123 123),Z5585,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2292,Z6430,Z2292,Z2292⟩,⟨Z3384,Z7351,Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z4919 u79 79),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1553,Z5663,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6758 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3633,Z7641,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,Z7733,(R u65 Z20 65)⟩,⟨Z914,(R Z4978 u79 79),Z914,Z914⟩,⟨(R u1 Z1663 1),Z5693,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2645,Z6798,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z218 65),(R Z4002 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1103,(R Z5134 u120 120),Z1103,Z1103⟩,⟨(R u117 Z1907 117),(R Z5864 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2809 53),(R Z7010 u104 104),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4576 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),Z5424,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6214,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7195,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z654,(R Z4844 u78 78),Z654,Z654⟩,⟨(R Z1442 u96 96),(R (R Z5610 u32 32) u96 96),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R u46 Z2359 46),Z6538,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨Z3469,Z7426,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3756,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z964,(R Z5001 u79 79),Z964,Z964⟩,⟨Z1743,(R Z5728 u120 120),Z1743,Z1743⟩,⟨Z2681,(R Z6863 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R Z280 u78 78),Z4178,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1125,(R (R Z5209 u32 32) u96 96),Z1125,Z1125⟩,⟨(R (R Z1974 u104 104) u110 110),Z5998,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u64 Z2877 64),Z7063,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z493,(R (R Z4739 u78 78) u79 79),Z493,Z493⟩,⟨Z1319,(R (R Z5509 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2224,Z6286,Z2224,Z2224⟩,⟨(R u111 Z3257 111),Z7246,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4866 u78 78),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1485,(R (R Z5631 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u111 Z2438 111),(R Z6666 u104 104),(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3539,(R Z7455 u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3823,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z999 68),(R Z5044 u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1790,(R Z5775 u120 120),Z1790,Z1790⟩,⟨(R u53 Z2735 53),Z6910,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z334,(R (R Z4428 u32 32) u96 96),Z334,Z334⟩,⟨Z1163,Z5257,Z1163,Z1163⟩,⟨Z2033,Z6070,Z2033,Z2033⟩,⟨(R u121 Z2942 121),Z7108,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4773 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1358,Z5535,Z1358,Z1358⟩,⟨Z2276,Z6366,Z2276,Z2276⟩,⟨Z3341,Z7298,Z3341,Z3341⟩⟩,⟨⟨(R Z731 u47 47),(R Z4891 u78 78),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1519,(R (R (R Z5647 u32 32) u96 96) u120 120),Z1519,Z1519⟩,⟨(R u64 Z2471 64),Z6738,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3585,Z7522,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3882,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1053 117),(R (R Z5115 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1836 4),(R Z5813 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2753,(R Z6940 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4464 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1207 u32 32),(R (R (R Z5348 u32 32) u96 96) u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2121 121),(R Z6146 u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3014 57),(R Z7158 u104 104),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1394,(R (R Z5590 u32 32) u96 96),Z1394,Z1394⟩,⟨(R u46 Z2302 46),Z6454,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3412,Z7368,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z814 1),(R Z4935 u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1567,Z5667,Z1567,Z1567⟩,⟨Z2582,Z6768,Z2582,Z2582⟩,⟨Z3642,(R Z7646 u104 104),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3680,(R Z7661 u104 104),(R u1 Z7 1)⟩,⟨Z879,(R (R (R Z4953 u32 32) u79 79) u96 96),Z879,Z879⟩,⟨Z1572,Z5677,Z1572,Z1572⟩,⟨Z2605,Z6777,Z2605,Z2605⟩⟩,⟨⟨(R u1 Z176 1),Z3890,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1064 117),(R (R Z5120 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1854 68),(R Z5833 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2760 53),Z6974,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z395 1),Z4474,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1230 u96 96) u120 120),Z5356,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2131,Z6178,Z2131,Z2131⟩,⟨(R u64 Z3070 64),Z7178,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z611,(R (R (R Z4832 u32 32) u78 78) u96 96),Z611,Z611⟩,⟨(R Z1415 u32 32),(R (R Z5596 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2346 u110 110),(R Z6470 u104 104),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3420,Z7399,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3726,(R Z7754 u104 104),(R u65 Z27 65)⟩,⟨Z926,(R (R (R (R Z4987 u32 32) u79 79) u96 96) u120 120),Z926,Z926⟩,⟨(R u65 Z1700 65),(R Z5698 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2663 u123 123),Z6822,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z249,(R Z4028 u78 78),Z249,Z249⟩,⟨Z1113,(R Z5153 u120 120),Z1113,Z1113⟩,⟨Z1919,Z5954,Z1919,Z1919⟩,⟨(R u53 Z2821 53),Z7042,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z462,Z4652,Z462,Z462⟩,⟨(R u121 Z1279 121),(R (R Z5436 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,Z6242,Z2189,Z2189⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7209 u104 104),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u46 Z659 46),(R Z4852 u78 78),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1450,(R (R Z5617 u32 32) u96 96),Z1450,Z1450⟩,⟨(R u46 Z2364 46),Z6570,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨Z3488,Z7435,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3783,Z88,Z88⟩,⟨Z970,(R Z5010 u79 79),Z970,Z970⟩,⟨Z1761,Z5755,Z1761,Z1761⟩,⟨Z2707,Z6885,Z2707,Z2707⟩⟩,⟨⟨Z303,Z4272,Z303,Z303⟩,⟨Z1134,(R (R Z5236 u32 32) u96 96),Z1134,Z1134⟩,⟨(R Z1998 u47 47),Z6030,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2916 57),Z7073,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z518,(R (R Z4744 u78 78) u79 79),Z518,Z518⟩,⟨Z1328,(R (R Z5514 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2242,Z6310,Z2242,Z2242⟩,⟨(R u64 Z3269 64),(R Z7259 u104 104),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z708,(R Z4876 u78 78),Z708,Z708⟩,⟨Z1498,(R (R Z5636 u32 32) u96 96),Z1498,Z1498⟩,⟨(R u111 (R Z2450 u79 79) 111),Z6719,(R u111 (R Z2450 u79 79) 111),(R u111 (R Z2450 u79 79) 111)⟩,⟨Z3546,Z7463,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3835,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1010 68),(R Z5055 u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1815,(R Z5784 u120 120),Z1815,Z1815⟩,⟨(R u117 Z2740 117),Z6922,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4438 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1176,Z5297,Z1176,Z1176⟩,⟨Z2052,Z6102,Z2052,Z2052⟩,⟨(R u57 Z2949 57),Z7120,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4789 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1370,Z5564,Z1370,Z1370⟩,⟨Z2282,Z6394,Z2282,Z2282⟩,⟨Z3357,Z7305,Z3357,Z3357⟩⟩,⟨⟨Z780,(R (R Z4899 u78 78) u120 120),Z780,Z780⟩,⟨Z1544,(R (R Z5652 u32 32) u96 96),Z1544,Z1544⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6743,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3593,Z7576,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3686,(R Z7676 u104 104),(R u1 Z12 1)⟩,⟨Z897,(R Z4958 u79 79),Z897,Z897⟩,⟨Z1594,Z5684,Z1594,Z1594⟩,⟨(R Z2610 u122 122),Z6784,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u65 Z202 65),(R Z3958 u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1076,(R (R Z5125 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u53 Z1874 53),Z5838,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2786 117),Z6992,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4496,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5368,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2151,Z6197,Z2151,Z2151⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z7182 u104 104),(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z4836 u32 32) u78 78) u96 96),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1423,(R (R Z5601 u32 32) u96 96),Z1423,Z1423⟩,⟨(R u46 Z2352 46),Z6498,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨Z3427,(R Z7405 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3732,(R Z7803 u104 104),(R u65 Z31 65)⟩,⟨Z941,(R Z4991 u79 79),Z941,Z941⟩,⟨Z1724,(R Z5703 u120 120),Z1724,Z1724⟩,⟨Z2668,Z6832,Z2668,Z2668⟩⟩,⟨⟨Z258,(R Z4040 u78 78),Z258,Z258⟩,⟨Z1117,Z5170,Z1117,Z1117⟩,⟨(R u46 Z1939 46),Z5970,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2845 117),Z7048,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z476,(R Z4680 u120 120),Z476,Z476⟩,⟨Z1300,(R (R Z5442 u32 32) u96 96),Z1300,Z1300⟩,⟨(R Z2212 u47 47),Z6256,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u64 (R u46 Z3174 46) 64),Z7229,(R u64 (R u46 Z3174 46) 64),(R u64 (R u46 Z3174 46) 64)⟩⟩,⟨⟨Z663,(R Z4857 u78 78),Z663,Z663⟩,⟨Z1472,(R (R Z5623 u32 32) u96 96),Z1472,Z1472⟩,⟨(R u46 Z2368 46),(R Z6606 u104 104),(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨Z3498,Z7445,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3791,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z5032 u79 79) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1765,Z5766,Z1765,Z1765⟩,⟨Z2716,Z6901,Z2716,Z2716⟩⟩,⟨⟨Z317,Z4296,Z317,Z317⟩,⟨Z1153,(R (R Z5242 u32 32) u96 96),Z1153,Z1153⟩,⟨(R u111 Z2014 111),Z6038,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u57 Z2922 57),Z7077,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z543,(R (R Z4750 u78 78) u79 79),Z543,Z543⟩,⟨(R Z1338 u122 122),(R (R Z5519 u32 32) u96 96),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2266,(R Z6326 u104 104),Z2266,Z2266⟩,⟨(R u64 Z3276 64),Z7267,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z716,(R Z4881 u78 78),Z716,Z716⟩,⟨Z1506,(R (R Z5640 u32 32) u96 96),Z1506,Z1506⟩,⟨Z2454,(R Z6725 u104 104),Z2454,Z2454⟩,⟨Z3570,Z7501,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3854,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1016 68),Z5066,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1822 4),(R Z5792 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),(R Z6926 u104 104),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4446 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1180,Z5324,Z1180,Z1180⟩,⟨(R u57 Z2086 57),Z6118,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2955 57),Z7128,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4806 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1378,Z5571,Z1378,Z1378⟩,⟨Z2289,Z6418,Z2289,Z2289⟩,⟨Z3376,(R Z7337 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R Z784 u32 32),(R (R (R Z4908 u32 32) u79 79) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5659 u120 120),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6752,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3613,Z7633,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,Z7707,(R u1 Z16 1)⟩,⟨Z908,(R Z4972 u79 79),Z908,Z908⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5689 u120 120),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2634,Z6788,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z212 65),(R Z3987 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1093,Z5129,Z1093,Z1093⟩,⟨(R u117 Z1900 117),(R Z5858 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2805 u120 120),Z7002,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4520,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),Z5411,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2166,(R Z6210 u104 104),Z2166,Z2166⟩,⟨(R (R Z3104 u122 122) u128 128),Z7192,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4841 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1435,(R (R Z5607 u32 32) u96 96),Z1435,Z1435⟩,⟨(R u46 Z2356 46),Z6514,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3464,Z7423,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3738,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z956,(R (R Z4998 u79 79) u120 120),Z956,Z956⟩,⟨Z1735,Z5719,Z1735,Z1735⟩,⟨Z2675,Z6846,Z2675,Z2675⟩⟩,⟨⟨(R Z276 u78 78),Z4142,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1122,Z5185,Z1122,Z1122⟩,⟨(R (R Z1971 u104 104) u110 110),Z5986,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u64 Z2867 64),Z7058,(R u64 Z2867 64),(R u64 Z2867 64)⟩⟩,⟨⟨Z490,(R Z4717 u120 120),Z490,Z490⟩,⟨Z1315,Z5496,Z1315,Z1315⟩,⟨Z2219,Z6266,Z2219,Z2219⟩,⟨(R (R Z3208 u110 110) u128 128),Z7236,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4863 u78 78),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1476,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1476,Z1476⟩,⟨(R u111 Z2432 111),Z6634,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3530,Z7451,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3805,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z5038 u79 79) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1787,Z5772,Z1787,Z1787⟩,⟨(R u53 Z2729 53),Z6907,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z330,(R (R Z4370 u32 32) u96 96),Z330,Z330⟩,⟨Z1160,(R (R Z5246 u32 32) u96 96),Z1160,Z1160⟩,⟨(R u111 Z2023 111),Z6054,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u57 Z2929 57),(R Z7089 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4761 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1346,(R Z5528 u120 120),Z1346,Z1346⟩,⟨Z2270,Z6354,Z2270,Z2270⟩,⟨Z3325,Z7295,Z3325,Z3325⟩⟩,⟨⟨(R Z728 u47 47),(R Z4888 u78 78),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1510,(R (R Z5644 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u64 (R u46 Z2468 46) 64),Z6734,(R u64 (R u46 Z2468 46) 64),(R u64 (R u46 Z2468 46) 64)⟩,⟨Z3579,Z7510,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3875,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1038 53),(R (R Z5102 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1831 4),Z5805,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2750 117),Z6937,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1192,(R (R Z5344 u32 32) u96 96),Z1192,Z1192⟩,⟨(R u121 Z2115 121),Z6134,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3011 57),Z7135,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4822 u78 78) u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1391 u123 123),(R (R Z5587 u32 32) u96 96),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2293,Z6442,Z2293,Z2293⟩,⟨Z3385,(R Z7356 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z4924 u32 32) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1564,Z5664,Z1564,Z1564⟩,⟨Z2560,Z6759,Z2560,Z2560⟩,⟨Z3635,Z7643,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R Z7735 u104 104),(R u65 Z21 65)⟩,⟨Z915,(R (R (R Z4979 u32 32) u79 79) u96 96),Z915,Z915⟩,⟨(R u65 Z1689 65),(R Z5694 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,(R Z6800 u104 104),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z219 65),(R Z4004 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1104,Z5136,Z1104,Z1104⟩,⟨(R u117 Z1911 117),Z5866,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2810 53),(R Z7025 u104 104),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z436,(R Z4608 u120 120),Z436,Z436⟩,⟨(R u121 Z1271 121),(R (R Z5431 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6226,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7196 u104 104),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z655,(R (R Z4845 u78 78) u120 120),Z655,Z655⟩,⟨(R Z1443 u96 96),(R (R Z5611 u32 32) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u46 Z2360 46),Z6542,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3470,(R Z7428 u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3763,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z966,(R Z5002 u79 79),Z966,Z966⟩,⟨Z1744,Z5730,Z1744,Z1744⟩,⟨Z2691,Z6864,Z2691,Z2691⟩⟩,⟨⟨Z281,(R (R Z4202 u32 32) u96 96),Z281,Z281⟩,⟨Z1126,Z5215,Z1126,Z1126⟩,⟨(R Z1975 u110 110),Z6002,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2878,Z7066,Z2878,Z2878⟩⟩,⟨⟨Z512,(R (R Z4740 u78 78) u79 79),Z512,Z512⟩,⟨Z1320,(R (R Z5510 u32 32) u96 96),Z1320,Z1320⟩,⟨(R u111 Z2226 111),Z6294,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R (R Z3259 u123 123) u128 128),Z7248,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R u46 Z671 46),(R Z4868 u78 78),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨Z1487,(R (R Z5632 u32 32) u96 96),Z1487,Z1487⟩,⟨(R u111 Z2439 111),Z6682,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3540,Z7456,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3826,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1002 68),(R Z5048 u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1799,Z5776,Z1799,Z1799⟩,⟨(R u53 Z2736 53),(R Z6911 u104 104),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4430 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1164,Z5261,Z1164,Z1164⟩,⟨Z2038,Z6074,Z2038,Z2038⟩,⟨(R u121 Z2943 121),Z7109,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4777 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1363,(R Z5538 u120 120),Z1363,Z1363⟩,⟨Z2278,Z6370,Z2278,Z2278⟩,⟨Z3351,Z7299,Z3351,Z3351⟩⟩,⟨⟨Z758,(R (R Z4894 u78 78) u120 120),Z758,Z758⟩,⟨Z1520,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1520,Z1520⟩,⟨Z2472,Z6739,Z2472,Z2472⟩,⟨Z3586,(R Z7525 u104 104),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3883,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1056 117),(R (R Z5116 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1837 4),Z5816,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2754 53),Z6941,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4465 u32 32) u96 96),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R Z1208 u32 32),(R (R Z5349 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2123 121),Z6150,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3015 57),(R Z7161 u104 104),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z599,(R (R (R Z4828 u32 32) u78 78) u96 96),Z599,Z599⟩,⟨Z1396,(R (R Z5591 u32 32) u96 96),Z1396,Z1396⟩,⟨(R Z2321 u47 47),Z6455,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3413,(R Z7371 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z840 65),(R Z4938 u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1568,(R Z5668 u120 120),Z1568,Z1568⟩,⟨Z2585,Z6769,Z2585,Z2585⟩,⟨Z3644,Z7647,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3682,Z7662,(R u1 Z8 1)⟩,⟨Z882,(R Z4954 u79 79),Z882,Z882⟩,⟨Z1573,Z5680,Z1573,Z1573⟩,⟨(R Z2607 u122 122),Z6781,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u1 Z180 1),Z3930,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1065 117),(R (R Z5121 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1859 68),(R Z5834 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2763 53),(R Z6976 u104 104),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z396 1),Z4486,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1231 u120 120),Z5361,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2136,Z6185,Z2136,Z2136⟩,⟨(R u64 Z3071 64),Z7179,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z615,(R (R (R Z4833 u32 32) u78 78) u96 96),Z615,Z615⟩,⟨Z1418,(R (R Z5597 u32 32) u96 96),Z1418,Z1418⟩,⟨(R u46 Z2349 46),Z6474,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z3422,Z7400,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3727,(R Z7757 u104 104),(R u65 Z28 65)⟩,⟨Z935,(R (R (R Z4988 u32 32) u79 79) u96 96),Z935,Z935⟩,⟨(R u65 Z1703 65),Z5699,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2665 u123 123),(R Z6823 u104 104),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z250,(R Z4032 u78 78),Z250,Z250⟩,⟨Z1114,Z5158,Z1114,Z1114⟩,⟨Z1924,Z5958,Z1924,Z1924⟩,⟨(R u53 Z2822 53),Z7043,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z464,Z4656,Z464,Z464⟩,⟨(R u121 Z1280 121),(R (R (R Z5439 u32 32) u96 96) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2191,Z6246,Z2191,Z2191⟩,⟨Z3158,Z7220,Z3158,Z3158⟩⟩,⟨⟨Z660,(R Z4853 u78 78),Z660,Z660⟩,⟨Z1469,(R (R Z5618 u32 32) u96 96),Z1469,Z1469⟩,⟨(R u46 Z2365 46),(R Z6578 u104 104),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3489,(R Z7438 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3786,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z973 4),(R Z5011 u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1762,Z5756,Z1762,Z1762⟩,⟨(R Z2713 u120 120),Z6886,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z304,Z4274,Z304,Z304⟩,⟨Z1135,(R (R Z5238 u32 32) u96 96),Z1135,Z1135⟩,⟨(R Z2001 u47 47),Z6033,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2917 57),Z7074,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z535,(R (R Z4746 u78 78) u79 79),Z535,Z535⟩,⟨Z1331,(R (R Z5516 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2243,Z6312,Z2243,Z2243⟩,⟨(R u64 Z3270 64),Z7260,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z710,(R Z4878 u78 78),Z710,Z710⟩,⟨Z1499,(R (R Z5637 u32 32) u96 96),Z1499,Z1499⟩,⟨(R u111 (R Z2451 u79 79) 111),Z6720,(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩,⟨Z3547,(R Z7468 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3837,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1012 68),(R Z5056 u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1816,(R Z5785 u120 120),Z1816,Z1816⟩,⟨(R u117 Z2741 117),Z6923,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4442 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1177,(R Z5308 u120 120),Z1177,Z1177⟩,⟨Z2055,Z6106,Z2055,Z2055⟩,⟨(R u57 Z2950 57),(R Z7122 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4794 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1372,Z5565,Z1372,Z1372⟩,⟨Z2284,Z6402,Z2284,Z2284⟩,⟨Z3359,Z7333,Z3359,Z3359⟩⟩,⟨⟨(R Z781 u32 32),(R (R Z4900 u78 78) u120 120),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5654,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2507,Z6746,Z2507,Z2507⟩,⟨Z3594,(R Z7582 u104 104),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3688,(R Z7691 u104 104),(R u1 Z13 1)⟩,⟨Z899,(R Z4959 u79 79),Z899,Z899⟩,⟨Z1597,Z5685,Z1597,Z1597⟩,⟨(R Z2611 u122 122),Z6785,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z3976 u78 78) u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1087,(R (R Z5126 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u53 Z1879 53),(R Z5839 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2787 117),(R Z6995 u104 104),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4500 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,Z5394,Z1235,Z1235⟩,⟨(R u46 Z2154 46),Z6198,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R (R (R Z3100 u122 122) u123 123) u128 128),Z7186,(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R (R Z4837 u32 32) u78 78) u96 96),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1424,(R (R (R Z5604 u32 32) u96 96) u120 120),Z1424,Z1424⟩,⟨(R u46 Z2353 46),Z6502,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3430,Z7413,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R Z7806 u104 104),(R u65 Z32 65)⟩,⟨Z942,(R Z4992 u79 79),Z942,Z942⟩,⟨Z1726,(R Z5704 u120 120),Z1726,Z1726⟩,⟨Z2669,Z6837,Z2669,Z2669⟩⟩,⟨⟨Z264,(R (R (R Z4070 u32 32) u79 79) u96 96),Z264,Z264⟩,⟨Z1118,Z5173,Z1118,Z1118⟩,⟨(R u46 Z1942 46),Z5974,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2846 117),Z7053,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z482,Z4682,Z482,Z482⟩,⟨Z1302,Z5443,Z1302,Z1302⟩,⟨(R Z2214 u47 47),Z6258,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R (R (R Z3205 u110 110) u122 122) u128 128),Z7230,(R (R (R Z3205 u110 110) u122 122) u128 128),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩⟩,⟨⟨Z664,(R Z4860 u78 78),Z664,Z664⟩,⟨Z1473,(R (R Z5624 u32 32) u96 96),Z1473,Z1473⟩,⟨(R u111 Z2428 111),Z6610,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3500,Z7446,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3792,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z982 4),(R Z5033 u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1770,Z5768,Z1770,Z1770⟩,⟨(R Z2717 u120 120),Z6902,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨Z323,Z4302,Z323,Z323⟩,⟨Z1155,(R (R (R Z5243 u32 32) u96 96) u120 120),Z1155,Z1155⟩,⟨(R u111 Z2018 111),Z6042,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u57 Z2926 57),Z7080,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z544 u79 79),(R (R (R Z4755 u32 32) u78 78) u96 96),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1339 u122 122),(R (R Z5520 u32 32) u96 96),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2267,Z6330,Z2267,Z2267⟩,⟨(R u64 Z3278 64),(R Z7272 u104 104),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z717,(R Z4882 u78 78),Z717,Z717⟩,⟨Z1507,(R (R Z5641 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u46 Z2465 46),Z6731,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3574,Z7502,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3861,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1023,(R (R Z5075 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u4 Z1825 4),Z5793,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2747 117),Z6934,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4450 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1181,(R (R Z5327 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u57 Z2089 57),Z6122,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2956 57),Z7129,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4811 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1379,(R Z5582 u120 120),Z1379,Z1379⟩,⟨Z2290,Z6422,Z2290,Z2290⟩,⟨Z3380,Z7341,Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4909 u79 79),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R Z1551 u78 78),Z5660,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6753,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3620,(R Z7637 u104 104),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3692,Z7716,(R u1 Z17 1)⟩,⟨Z911,(R (R Z4975 u79 79) u120 120),Z911,Z911⟩,⟨(R (R Z1604 u79 79) u96 96),Z5691,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2635,Z6791,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1098,Z5130,Z1098,Z1098⟩,⟨(R u117 Z1903 117),Z5860,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2807 53),(R Z7003 u104 104),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4564,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1265 121),Z5416,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2171,(R Z6211 u104 104),Z2171,Z2171⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7193,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4842 u78 78),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1436,(R (R Z5608 u32 32) u96 96),Z1436,Z1436⟩,⟨(R u46 Z2357 46),Z6526,(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨Z3465,Z7424,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3739,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z958,(R Z4999 u79 79),Z958,Z958⟩,⟨Z1736,Z5720,Z1736,Z1736⟩,⟨Z2677,Z6856,Z2677,Z2677⟩⟩,⟨⟨Z277,Z4150,Z277,Z277⟩,⟨Z1123,Z5192,Z1123,Z1123⟩,⟨(R (R Z1972 u104 104) u110 110),Z5990,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u64 Z2868 64),Z7059,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4736 u78 78) u79 79),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1316,Z5500,Z1316,Z1316⟩,⟨(R u111 Z2220 111),(R Z6270 u104 104),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3211,(R Z7242 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u46 Z668 46),(R (R Z4864 u78 78) u120 120),(R u46 Z668 46),(R u46 Z668 46)⟩,⟨Z1479,(R (R Z5629 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u111 Z2433 111),Z6646,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3531,Z7453,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3806,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u4 Z989 4),(R Z5040 u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1788,Z5773,Z1788,Z1788⟩,⟨(R u53 Z2731 53),Z6908,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4422 u32 32) u96 96),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1161,Z5247,Z1161,Z1161⟩,⟨(R Z2026 u104 104),Z6058,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u121 Z2939 121),Z7095,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4764 u78 78) u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1347,Z5529,Z1347,Z1347⟩,⟨Z2271,Z6358,Z2271,Z2271⟩,⟨Z3337,Z7296,Z3337,Z3337⟩⟩,⟨⟨(R Z729 u47 47),(R Z4889 u78 78),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1517,(R (R Z5645 u32 32) u96 96),Z1517,Z1517⟩,⟨(R u46 Z2469 46),Z6736,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3581,(R Z7516 u104 104),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3880,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u53 Z1041 53),Z5103,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1833 4),Z5809,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2751 117),Z6938,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4458 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1205,(R (R Z5345 u32 32) u96 96),Z1205,Z1205⟩,⟨(R u121 Z2117 121),Z6138,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3012 57),(R Z7146 u104 104),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4825 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1392 u123 123),(R (R Z5588 u32 32) u96 96),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2294,Z6450,Z2294,Z2294⟩,⟨Z3386,Z7360,Z3386,Z3386⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4930 u79 79),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1565,Z5665,Z1565,Z1565⟩,⟨Z2576,Z6764,Z2576,Z2576⟩,⟨Z3637,Z7644,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3721,Z7739,(R u65 Z22 65)⟩,⟨Z916,(R (R (R Z4981 u32 32) u79 79) u96 96),Z916,Z916⟩,⟨(R u65 Z1692 65),Z5695,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,Z6819,Z2658,Z2658⟩⟩,⟨⟨Z225,(R Z4010 u78 78),Z225,Z225⟩,⟨Z1105,Z5137,Z1105,Z1105⟩,⟨(R u117 Z1913 117),(R Z5869 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2818 53),Z7037,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z440,Z4613,Z440,Z440⟩,⟨(R u121 Z1274 121),(R (R Z5432 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2186 u122 122),Z6234,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7197,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4846 u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1444,(R (R (R Z5613 u32 32) u96 96) u120 120),Z1444,Z1444⟩,⟨(R u46 Z2361 46),(R Z6546 u104 104),(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨Z3471,Z7429,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3775,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z967,(R Z5005 u79 79),Z967,Z967⟩,⟨Z1749,Z5732,Z1749,Z1749⟩,⟨Z2694,(R Z6869 u104 104),Z2694,Z2694⟩⟩,⟨⟨Z290,Z4226,Z290,Z290⟩,⟨Z1127,(R (R Z5222 u32 32) u96 96),Z1127,Z1127⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6006 u104 104),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u64 Z2879 64),Z7070,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z514,(R (R Z4741 u78 78) u79 79),Z514,Z514⟩,⟨Z1322,(R (R Z5511 u32 32) u96 96),Z1322,Z1322⟩,⟨(R u111 Z2228 111),Z6298,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u64 Z3265 64),(R Z7251 u104 104),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u46 Z672 46),(R Z4869 u78 78),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1495,(R (R Z5633 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u111 Z2441 111),Z6713,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3542,Z7459,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3829,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1004 68),(R (R Z5051 u79 79) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1803,(R Z5779 u120 120),Z1803,Z1803⟩,⟨(R u117 Z2737 117),Z6915,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4432 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1165,Z5263,Z1165,Z1165⟩,⟨Z2042,(R Z6078 u104 104),Z2042,Z2042⟩,⟨(R u121 Z2944 121),(R Z7112 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4780 u78 78) u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1364,Z5559,Z1364,Z1364⟩,⟨Z2279,Z6374,Z2279,Z2279⟩,⟨Z3352,Z7300,Z3352,Z3352⟩⟩,⟨⟨Z762,(R Z4895 u78 78),Z762,Z762⟩,⟨Z1531,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1531,Z1531⟩,⟨(R u64 Z2473 64),Z6740,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3587,(R Z7555 u104 104),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3884,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1058 117),(R (R Z5117 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1838 4),(R Z5819 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2755 53),Z6944,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z387,(R (R Z4466 u32 32) u96 96),Z387,Z387⟩,⟨Z1209,(R (R Z5350 u32 32) u96 96),Z1209,Z1209⟩,⟨(R u121 Z2125 121),Z6162,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3052,Z7165,Z3052,Z3052⟩⟩,⟨⟨Z602,(R (R (R Z4829 u32 32) u78 78) u96 96),Z602,Z602⟩,⟨Z1397,(R (R Z5592 u32 32) u96 96),Z1397,Z1397⟩,⟨(R u111 Z2332 111),Z6456,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3415,Z7381,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4939 u32 32) u79 79) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1569,Z5669,Z1569,Z1569⟩,⟨Z2598,Z6770,Z2598,Z2598⟩,⟨Z3647,Z7650,Z3647,Z3647⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32247 ok32247)
