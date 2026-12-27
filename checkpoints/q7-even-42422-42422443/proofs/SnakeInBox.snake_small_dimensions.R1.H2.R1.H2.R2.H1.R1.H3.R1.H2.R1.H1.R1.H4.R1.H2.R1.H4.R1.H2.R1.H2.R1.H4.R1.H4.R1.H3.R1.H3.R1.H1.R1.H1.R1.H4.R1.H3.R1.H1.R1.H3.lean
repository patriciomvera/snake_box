import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s32710 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227973) (lf 90117) (lf 90117)) (node (lf 1035923583082487942) (lf 12482723870) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13624729795) (lf 1135019264605880396) (lf 13624729795) (lf 13624729795)) (node (lf 1080992019110232232) (lf 6789077437138304417806) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1384581) (lf 3375481) (lf 1384581) (lf 1384581)) (node (lf 1433647) (lf 126456320278586) (lf 1433647) (lf 1433647)) (node (lf 51132727140365) (lf 1022401787338113038) (lf 51132727140365) (lf 51132727140365)) (node (lf 141303419363561) (lf 8117288050842128351254) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11879456911) (lf 1106046) (lf 11879456911) (lf 11879456911)) (node (lf 33538661720085) (lf 954875276826345502) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726246480931749908) (lf 1022420480244023328) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 66528306077785) (lf 6936768495413189017636) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12416393365) (lf 112159112216652) (lf 12416393365) (lf 12416393365)) (node (lf 846779546229620890) (lf 1080959576537169966) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1712289) (lf 1022435875286089788) (lf 1712289) (lf 1712289)) (node (lf 3227925) (lf 1153042463637340222) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335429) (lf 3260753) (lf 1335429) (lf 1335429)) (node (lf 15637749927) (lf 11543363628) (lf 15637749927) (lf 15637749927)) (node (lf 954875284410613892) (lf 1035944470984310868) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1958125) (lf 1153011674090078222) (lf 1958125) (lf 1958125))) (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (node (lf 131404458762415) (lf 819278) (lf 131404458762415) (lf 131404458762415)) (node (lf 130306960629901) (lf 1022401787740766228) (lf 130306960629901) (lf 130306960629901)) (node (lf 9445818464106941382832) (lf 8117504223624242528278) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10403094675) (lf 810743599364210734) (lf 10403094675) (lf 10403094675)) (node (lf 9002839869819446395028) (lf 8456699934) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254343) (lf 1022435873675477028) (lf 65426915254343) (lf 65426915254343)) (node (lf 14020088509751603462204) (lf 7010591507102250238000) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 17044242358287) (lf 8926462030) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100906021037) (lf 1080962875072053300) (lf 139100906021037) (lf 139100906021037)) (node (lf 811075) (lf 140752723673156) (lf 811075) (lf 811075)) (node (lf 3277089) (lf 1153042464845299792) (lf 3277089) (lf 3277089)))) (node (node (node (lf 303109) (lf 3244381) (lf 303109) (lf 303109)) (node (lf 11745452195) (lf 11677761582) (lf 11745452195) (lf 11745452195)) (node (lf 5436416071) (lf 126451891093604) (lf 5436416071) (lf 5436416071)) (node (lf 8389501029) (lf 1153035863346249742) (lf 8389501029) (lf 8389501029))) (node (node (lf 112711552835723) (lf 442375) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288702993) (lf 983126) (lf 3288702993) (lf 3288702993)) (node (lf 101553901283135817486237712) (lf 1022401787874983958) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023603) (lf 1153040262198132762) (lf 2023603) (lf 2023603))) (node (node (lf 117110136316053) (lf 98965106835508) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772813353) (lf 94566456148012) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691900403601495359512) (lf 1022418282294476848) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1720444884832141374) (lf 1153042462697816112) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 11208532131) (lf 9060515926) (lf 11208532131) (lf 11208532131)) (node (lf 8523341871) (lf 1135033558256894006) (lf 8523341871) (lf 8523341871)) (node (lf 131407277777063) (lf 140752253313116) (lf 131407277777063) (lf 131407277777063)) (lf 3457327))) (node (node (node (lf 204807) (lf 3359083) (lf 204807) (lf 204807)) (node (lf 97318390292645) (lf 12080627764) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564335817) (lf 1022407284762116108) (lf 14564335817) (lf 14564335817)) (node (lf 7584210991) (lf 8560117993903508357140) (lf 7584210991) (lf 7584210991))) (node (node (lf 79174434898054) (lf 15436144742) (lf 79174434898054) (lf 79174434898054)) (node (lf 3691421747) (lf 16912466044) (lf 3691421747) (lf 3691421747)) (node (lf 1728707) (lf 1022408385213284378) (lf 1728707) (lf 1728707)) (node (lf 16980549845) (lf 7305766425083811184672) (lf 16980549845) (lf 16980549845))) (node (node (lf 1253401) (lf 131950321729590) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 94566456410156) (lf 1531963) (lf 1531963)) (node (lf 2072797) (lf 1022431476971077688) (lf 2072797) (lf 2072797)) (node (lf 3293449) (lf 8117540271112959230008) (lf 3293449) (lf 3293449))) (node (node (lf 6641602578041397330052) (lf 138547391594596) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228325425) (lf 954875276960628812) (lf 4228325425) (lf 4228325425)) (node (lf 66527500755017) (lf 8560081960708442816524) (lf 66527500755017) (lf 66527500755017)) (lf 3309881)))) (node (node (node (node (lf 155655) (lf 3162439) (lf 155655) (lf 155655)) (node (lf 3288670247) (lf 704542) (lf 3288670247) (lf 3288670247)) (node (lf 1613893) (lf 138546787303502) (lf 1613893) (lf 1613893)) (node (lf 909421) (lf 1153003977508569102) (lf 909421) (lf 909421))) (node (node (lf 1646737) (lf 3473785) (lf 1646737) (lf 1646737)) (node (lf 61026184060967) (lf 12483280954) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827885064449117683724) (lf 1022413881966198798) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 141303419347177) (lf 7010591492808599076886) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14026940557) (lf 94566925910060) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740181) (lf 116556286296094) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704738771141) (lf 1022431475360464928) (lf 134704738771141) (lf 134704738771141)) (node (lf 13872496543863466033208) (lf 6936804524210208047140) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14564139161) (lf 112159246549068) (lf 14564139161) (lf 14564139161)) (node (lf 4094124077) (lf 98964502659124) (lf 4094124077) (lf 4094124077)) (node (lf 14832836769) (lf 140750105632828) (lf 14832836769) (lf 14832836769)) (node (lf 3162391) (lf 1153030369411907652) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335431) (lf 3490133) (lf 1335431) (lf 1335431)) (node (lf 12416589993) (lf 126455380754476) (lf 12416589993) (lf 12416589993)) (node (lf 56630687948871) (lf 1135023662652391508) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958115) (lf 6936804512115580141582) (lf 1958115) (lf 1958115))) (node (node (lf 10403045515) (lf 3506559) (lf 10403045515) (lf 10403045515)) (node (lf 131404458745999) (lf 16912449614) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898132620) (lf 1022413882368851988) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958547) (lf 1153049058022850582) (lf 958547) (lf 958547))) (node (node (lf 14161207443) (lf 95666437734446) (lf 14161207443) (lf 14161207443)) (node (lf 34638441930791) (lf 9297942734051098345516) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104419557713788950) (lf 1022413883576811558) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141304224653501) (lf 7231970450385677025328) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10551816850933027127318) (lf 116557158842452) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 138551150198964) (lf 1135009369000722486) (lf 138551150198964) (lf 138551150198964)) (node (lf 1859747) (lf 1044959921408114758) (lf 1859747) (lf 1859747)) (node (lf 3227941) (lf 1153049062720471132) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1351813) (lf 3514795) (lf 1351813) (lf 1351813)) (node (lf 1417261) (lf 11677974574) (lf 1417261) (lf 1417261)) (node (lf 5973286981) (lf 8456700004) (lf 5973286981) (lf 5973286981)) (node (lf 8389500973) (lf 6051252713483388846100) (lf 8389500973) (lf 8389500973))) (node (node (lf 7527046280383705464964) (lf 13691297868) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91882494582086001678942224) (lf 16107044964) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16174948557) (lf 1022418280549646358) (lf 16174948557) (lf 16174948557)) (node (lf 1108019663920054450) (lf 6936714450018637217824) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 954862087049461892) (lf 98962757812231) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524279136297) (lf 918828890037256236) (lf 66524279136297) (lf 66524279136297)) (node (lf 119311240331416) (lf 1022425978875985968) (lf 119311240331416) (lf 119311240331416)) (node (lf 17249042672) (lf 7969840217733447778360) (lf 17249042672) (lf 17249042672))) (node (node (lf 8338730055520019054755) (lf 8926462038) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 69823216705567) (lf 8456699958) (lf 69823216705567) (lf 69823216705567)) (node (lf 135805189808295) (lf 1152999579327774732) (lf 135805189808295) (lf 135805189808295)) (lf 3375413))) (node (node (node (lf 335889) (lf 3285391) (lf 335889) (lf 335889)) (node (lf 97318390243469) (lf 14227767350) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302231115) (lf 846753702403866636) (lf 5302231115) (lf 5302231115)) (node (lf 8523735119) (lf 1153040261795479572) (lf 8523735119) (lf 8523735119))) (node (node (lf 1140973581) (lf 16107233392) (lf 1140973581) (lf 1140973581)) (node (lf 92484965266054652776169490) (lf 810743593928343582) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 48933972369477) (lf 1022420479841370138) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023543) (lf 1153025968949411872) (lf 2023543) (lf 2023543))) (node (node (lf 5972893719) (lf 138547391594550) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550665770) (lf 1080958477025542188) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832804045) (lf 1044959920468590648) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 7969849227131725791292) (lf 3244301) (lf 3244301))) (node (node (lf 810742502202318980) (lf 126451891093509) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 4094107681) (lf 954875279242330188) (lf 4094107681) (lf 4094107681)) (node (lf 62129454227497) (lf 8117396131735627300876) (lf 62129454227497) (lf 62129454227497)) (lf 3473723)))) (node (node (node (node (lf 286731) (lf 3342663) (lf 286731) (lf 286731)) (node (lf 3825541157) (lf 983070) (lf 3825541157) (lf 3825541157)) (node (lf 97926681115941660810297348) (lf 1135023662652112980) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 892971) (lf 1153006176531857422) (lf 892971) (lf 892971))) (node (node (lf 7379454317793767374980) (lf 3375485) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943850287122169870) (lf 13691027532) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 112713566560397) (lf 1022424877082640398) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303419314385) (lf 7305766419586253045782) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7674638256168252850316) (lf 954857687928700972) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702859493557) (lf 131948912345118) (lf 134702859493557) (lf 134702859493557)) (node (lf 134704470204565) (lf 140752723378208) (lf 134704470204565) (lf 134704470204565)) (node (lf 1040507) (lf 1153024869706203172) (lf 1040507) (lf 1040507))) (node (node (lf 12550627467) (lf 112158239719431) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860077) (lf 1080962874132250676) (lf 68723570860077) (lf 68723570860077)) (node (lf 17248755921) (lf 1022431477373730878) (lf 17248755921) (lf 17248755921)) (node (lf 3326231) (lf 1153040265016705092) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597579) (lf 3473751) (lf 1597579) (lf 1597579)) (node (lf 3154485291) (lf 11543756844) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821735768226848774) (lf 131948912345174) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859755) (lf 1153024868229808142) (lf 1859755) (lf 1859755))) (node (node (lf 13624369291) (lf 11543830572) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 126458065109076) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920481182758551622) (lf 1022421578950361108) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 811059) (lf 1153009475872096282) (lf 811059) (lf 811059))) (node (node (lf 46732801155093) (lf 1035923580867362862) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638307680279) (lf 7822230229749414133804) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526426882133) (lf 1022421580158320678) (lf 66526426882133) (lf 66526426882133)) (node (lf 139104127525053) (lf 1153025970023153712) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1318945) (lf 1080980467727859796) (lf 1318945) (lf 1318945)) (node (lf 4228341815) (lf 1135023662652096566) (lf 4228341815) (lf 4228341815)) (node (lf 107598678076773038304280612) (lf 1044959922079203408) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211559))) (node (node (node (lf 188423) (lf 3457381) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 12080234548) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047159881) (lf 131949852033136) (lf 7047159881) (lf 7047159881)) (node (lf 16175177901) (lf 6789140490831622602772) (lf 16175177901) (lf 16175177901))) (node (node (lf 25840603766799) (lf 14227767303) (lf 25840603766799) (lf 25840603766799)) (node (lf 132503030833321) (lf 131956831289446) (lf 132503030833321) (lf 132503030833321)) (node (lf 16174948497) (lf 1022425977131155478) (lf 16174948497) (lf 16174948497)) (node (lf 8121131093) (lf 7010591498306157215776) (lf 8121131093) (lf 8121131093))) (node (node (lf 30238650327059) (lf 98964099989511) (lf 30238650327059) (lf 30238650327059)) (node (lf 8120639513) (lf 1080958476085739564) (lf 8120639513) (lf 8120639513)) (node (lf 1663131) (lf 140749300326448) (lf 1663131) (lf 1663131)) (node (lf 3416479) (lf 7674701319752812838968) (lf 3416479) (lf 3416479))) (node (node (lf 88253503491431971867082756) (lf 131950321729636) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819316910) (lf 102263037739066) (lf 12819316910) (lf 12819316910)) (node (lf 9076870067985174806694) (lf 1153003977374351372) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522869))) (node (node (node (lf 598057) (lf 3457393) (lf 598057) (lf 598057)) (node (lf 103915460010125) (lf 983094) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663171) (lf 1022425976460066828) (lf 1663171) (lf 1663171)) (node (lf 16175194287) (lf 6789095455934860443670) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214731789) (lf 1106040) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 1080962874132037662) (lf 12550824099) (lf 12550824099)) (node (lf 46734814781461) (lf 1022435873004388378) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 8117459193125526880288) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825475609) (lf 954865384510095418) (lf 3825475609) (lf 3825475609)) (node (lf 105016045559979) (lf 8855247898978539700270) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810649) (lf 855787289937690684) (lf 1810649) (lf 1810649)) (node (lf 3162383) (lf 1153035866433257532) (lf 3162383) (lf 3162383))) (node (node (lf 88858040197222780681601030) (lf 126452897923174) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1441185969646010400) (lf 1035940071327170636) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 66528037642281) (lf 1153030365653811212) (lf 66528037642281) (lf 66528037642281)) (lf 3375425)))) (node (node (node (node (lf 548899) (lf 3457359) (lf 548899) (lf 548899)) (node (lf 7046897705) (lf 98967589650476) (lf 7046897705) (lf 7046897705)) (node (lf 117111747322053) (lf 116556689080404) (lf 117111747322053) (lf 117111747322053)) (node (lf 811051) (lf 7674566188674247294990) (lf 811051) (lf 811051))) (node (node (lf 2885787659) (lf 3473789) (lf 2885787659) (lf 2885787659)) (node (lf 105015240155303) (lf 138552156323916) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724033677) (lf 1022438071222370318) (lf 114912724033677) (lf 114912724033677)) (node (lf 9445818464107210014928) (lf 1153025968278323222) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1812127763) (lf 1080958476085460997) (lf 1812127763) (lf 1812127763)) (node (lf 134702859460757) (lf 1135033558256893982) (lf 134702859460757) (lf 134702859460757)) (node (lf 9002984002601856041108) (lf 1022420480512458788) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14020088513050675347516) (lf 1153024869840420902) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 34636831121435) (lf 6711525381) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570810925) (lf 1080962874132316212) (lf 68723570810925) (lf 68723570810925)) (node (lf 1153042465383121056) (lf 1022431477776384068) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3522847) (lf 1153040265150922822) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7158066364012550996100) (lf 3277145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959775243) (lf 112161863598126) (lf 3959775243) (lf 3959775243)) (node (lf 126457260597382) (lf 1135039055815114838) (lf 126457260597382) (lf 126457260597382)) (node (lf 7584194661) (lf 1153025967741452302) (lf 7584194661) (lf 7584194661))) (node (node (lf 9887797105876965343236) (lf 12080021511) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288719401) (lf 14228111444) (lf 3288719401) (lf 3288719401)) (node (lf 62127843434573) (lf 1022435872601735188) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007251) (lf 7969849208440028119066) (lf 2007251) (lf 2007251))) (node (node (lf 10182981059645284720644) (lf 98964972421172) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93696104730989123407757334) (lf 954857684640120876) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426865737) (lf 1022435873809694758) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153060608667254972) (lf 1153029268558086192) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 10805772432) (lf 1135023663256404052) (lf 10805772432) (lf 10805772432)) (node (lf 4228309039) (lf 131948912345142) (lf 4228309039) (lf 4228309039)) (node (lf 108203214782563847118798918) (lf 140751984681048) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375405))) (node (node (node (lf 1237127) (lf 3457383) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 126455917625396) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012103) (lf 1022398488668962828) (lf 15638012103) (lf 15638012103)) (node (lf 1957999) (lf 6936804515414115024916) (lf 1957999) (lf 1957999))) (node (node (lf 81604190059559036492267526) (lf 1106006) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1080961229026328720) (lf 138554572243056) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5704933395) (lf 1044959918186889238) (lf 5704933395) (lf 5704933395)) (node (lf 8389566517) (lf 7010609512704666730528) (lf 8389566517) (lf 8389566517))) (node (node (lf 84023517546404981246148614) (lf 8926117942) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416614552) (lf 954857687056285740) (lf 12416614552) (lf 12416614552)) (node (lf 191321265045580) (lf 1022420481854636088) (lf 191321265045580) (lf 191321265045580)) (node (lf 3178761) (lf 7969876246530466807864) (lf 3178761) (lf 3178761))) (node (node (lf 95119098552483) (lf 8926462052) (lf 95119098552483) (lf 95119098552483)) (node (lf 1564846) (lf 9298239979323086733370) (lf 1564846) (lf 1564846)) (node (lf 57731273498697) (lf 1153009474932572172) (lf 57731273498697) (lf 57731273498697)) (lf 3473719))) (node (node (node (lf 1384583) (lf 3424627) (lf 1384583) (lf 1384583)) (node (lf 8707655931444491223180) (lf 12482887738) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 42336231399437) (lf 1044959917515800588) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577312605488510992464) (lf 6789122477532624715798) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5436088337) (lf 16912539772) (lf 5436088337) (lf 5436088337)) (node (lf 29140480991253) (lf 8053506078) (lf 29140480991253) (lf 29140480991253)) (node (lf 51132995510293) (lf 1022408385615937568) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986798679) (lf 1153040262600785952) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805780631) (lf 1135009369605242938) (lf 10805780631) (lf 10805780631)) (node (lf 105015911211163) (lf 1135002771931119662) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777873) (lf 891816086956720188) (lf 1777873) (lf 1777873)) (node (lf 3293455) (lf 1153029269497610302) (lf 3293455) (lf 3293455))) (node (node (lf 127005338427555) (lf 138546787581959) (lf 127005338427555) (lf 127005338427555)) (node (lf 4765294659) (lf 1035940072535146572) (lf 4765294659) (lf 4765294659)) (node (lf 108807751488355205353373736) (lf 1153049057351761932) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3522881))))) (node (node (node (node (node (lf 286725) (lf 3260741) (lf 286725) (lf 286725)) (node (lf 1035923583015338118) (lf 13690830878) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14161600707) (lf 1135019264740130892) (lf 14161600707) (lf 14161600707)) (node (lf 128108541313192) (lf 7010438366023221690382) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1646725) (lf 3408249) (lf 1646725) (lf 1646725)) (node (lf 26941189349415) (lf 131953878499386) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132458639373) (lf 1022405085873045518) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507192074449) (lf 1153009475603660822) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14026940559) (lf 8926511134) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025198314593337380) (lf 112158239719454) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311307530437) (lf 1022421579755667488) (lf 119311307530437) (lf 119311307530437)) (node (lf 66527500640313) (lf 7010555471708161441828) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14563877013) (lf 112159246434380) (lf 14563877013) (lf 14563877013)) (node (lf 855786745484361882) (lf 95665968316462) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2105505) (lf 990895278759051324) (lf 2105505) (lf 2105505)) (node (lf 3277077) (lf 1153049060707205182) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597573) (lf 3342673) (lf 1597573) (lf 1597573)) (node (lf 11879653541) (lf 116559775957036) (lf 11879653541) (lf 11879653541)) (node (lf 954875284611965060) (lf 1080980466855444564) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1941731) (lf 7010510423617259749390) (lf 1941731) (lf 1941731))) (node (node (lf 10403029131) (lf 3408255) (lf 10403029131) (lf 10403029131)) (node (lf 131403519221903) (lf 15435874382) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132676) (lf 1022405086275698708) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9445818463007429755056) (lf 1153035863883120662) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14161191059) (lf 95666437537838) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 138546921832478) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 1022438072698765348) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304224719085) (lf 7231952435987167510576) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 34636696870935) (lf 138547391594574) (lf 34636696870935) (lf 34636696870935)) (node (lf 139100905971885) (lf 98964503199796) (lf 139100905971885) (lf 139100905971885)) (node (lf 811043) (lf 1022431477910601798) (lf 811043) (lf 811043)) (node (lf 3326241) (lf 1153049061915164752) (lf 3326241) (lf 3326241)))) (node (node (node (lf 565253) (lf 3277149) (lf 565253) (lf 565253)) (node (lf 12550791339) (lf 131953073193006) (lf 12550791339) (lf 12550791339)) (node (lf 5973286983) (lf 126452293746788) (lf 5973286983) (lf 5973286983)) (node (lf 7315693645) (lf 1153040261392826382) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552868493) (lf 1105974) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703085) (lf 16912449622) (lf 7583703085) (lf 7583703085)) (node (lf 12396716465226540187664) (lf 1022405086409916438) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1859795) (lf 1153042461221421082) (lf 1859795) (lf 1859795))) (node (node (lf 810731505810817156) (lf 954862085975212084) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 66524279136309) (lf 7822257251347178405932) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691900403601361141784) (lf 846773493613166640) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 1720444884832075838) (lf 1153049059767681072) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 11476967587) (lf 126452897726550) (lf 11476967587) (lf 11476967587)) (node (lf 8523341855) (lf 1135039055815114806) (lf 8523341855) (lf 8523341855)) (node (lf 135805324288167) (lf 140753059471464) (lf 135805324288167) (lf 135805324288167)) (lf 3260721))) (node (node (node (lf 335879) (lf 3391851) (lf 335879) (lf 335879)) (node (lf 97318390292621) (lf 12482723894) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638077641) (lf 1022408384273760268) (lf 15638077641) (lf 15638077641)) (node (lf 8523735143) (lf 1153024868632461332) (lf 8523735143) (lf 8523735143))) (node (node (lf 95667176464518) (lf 16107044869) (lf 95667176464518) (lf 95667176464518)) (node (lf 3959857203) (lf 94561624227870) (lf 3959857203) (lf 3959857203)) (node (lf 1728659) (lf 1022413882771505178) (lf 1728659) (lf 1728659)) (node (lf 16980549813) (lf 7674701306558673305632) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677910037) (lf 8926462006) (lf 1677910037) (lf 1677910037)) (node (lf 34638710399003) (lf 94566456524844) (lf 34638710399003) (lf 34638710399003)) (node (lf 14832804045) (lf 1022435875017654328) (lf 14832804045) (lf 14832804045)) (node (lf 3326217) (lf 8560280143281303289912) (lf 3326217) (lf 3326217))) (node (node (lf 774711505958748292) (lf 138547525812324) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 4228325409) (lf 954875277900152908) (lf 4228325409) (lf 4228325409)) (node (lf 66527500754985) (lf 1153018271025725452) (lf 66527500754985) (lf 66527500754985)) (lf 3359035)))) (node (node (node (node (lf 286727) (lf 3211591) (lf 286727) (lf 286727)) (node (lf 3825541159) (lf 819230) (lf 3825541159) (lf 3825541159)) (node (lf 55531042086981) (lf 8456421454) (lf 55531042086981) (lf 55531042086981)) (node (lf 893027) (lf 5903651735997144842254) (lf 893027) (lf 893027))) (node (node (lf 1384601) (lf 3539321) (lf 1384601) (lf 1384601)) (node (lf 34637904994319) (lf 13690847308) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939109294114947084) (lf 1022418280012775438) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057856721) (lf 7231952421693516349462) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11879587985) (lf 837764097616855084) (lf 11879587985) (lf 11879587985)) (node (lf 103915996995749) (lf 1135023662652096542) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311307415701) (lf 1022435873407041568) (lf 119311307415701) (lf 119311307415701)) (node (lf 13872496543862660726840) (lf 7231952429390097743908) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1269787) (lf 1035940073541779532) (lf 1269787) (lf 1269787)) (node (lf 8389107771) (lf 837768495193604148) (lf 8389107771) (lf 8389107771)) (node (lf 17248788689) (lf 140752723607612) (lf 17248788689) (lf 17248788689)) (node (lf 3211543) (lf 8560226106682844512324) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597575) (lf 3359063) (lf 1597575) (lf 1597575)) (node (lf 15637815465) (lf 131952938975276) (lf 15637815465) (lf 15637815465)) (node (lf 98530627489893313900199942) (lf 116556689244244) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958091) (lf 7010591488410552565774) (lf 1958091) (lf 1958091))) (node (node (lf 11476787339) (lf 3539327) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 1032270) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854107422429315212) (lf 1022418280415428628) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958515) (lf 6789122479731647971354) (lf 958515) (lf 958515))) (node (node (lf 14161240211) (lf 954858787440328750) (lf 14161240211) (lf 14161240211)) (node (lf 34638441930775) (lf 783720901618548780) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104419007622332438) (lf 1022418281623388198) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141304224522429) (lf 7969840213335401267248) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10551816850933027127310) (lf 116554944118791) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 138551150198956) (lf 1135019264605519926) (lf 138551150198956) (lf 138551150198956)) (node (lf 64328477483045) (lf 140752723689542) (lf 64328477483045) (lf 64328477483045)) (lf 3260709))) (node (node (node (lf 1613957) (lf 3375461) (lf 1613957) (lf 1613957)) (node (lf 24741897609229) (lf 12080037940) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047028805) (lf 138546921832548) (lf 7047028805) (lf 7047028805)) (node (lf 7315497005) (lf 6789122476433113088020) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828891447050372) (lf 1105998) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318524526761) (lf 983140) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027432081) (lf 846759199962005526) (lf 14027432081) (lf 14027432081)) (node (lf 2007157) (lf 1153011675298037792) (lf 2007157) (lf 2007157))) (node (node (lf 954862087250813060) (lf 1080962874132037637) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8120639541) (lf 9298077842039919706156) (lf 8120639541) (lf 8120639541)) (node (lf 1810643) (lf 1022431476434206768) (lf 1810643) (lf 1810643)) (node (lf 3162371) (lf 8117414170323392626744) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 126452763508836) (lf 1351717) (lf 1351717)) (node (lf 69823216672815) (lf 138546921832502) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076870068535266394310) (lf 7231799293808627335180) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391797))) (node (node (node (lf 598033) (lf 3375473) (lf 598033) (lf 598033)) (node (lf 130304007577765) (lf 704566) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980291) (lf 1022420478901846028) (lf 13758980291) (lf 13758980291)) (node (lf 8523735087) (lf 1153042460818767892) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214731791) (lf 983045) (lf 2214731791) (lf 2214731791)) (node (lf 12550840499) (lf 95665565057054) (lf 12550840499) (lf 12550840499)) (node (lf 48933972369429) (lf 1022424877887946778) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523817079) (lf 7969876233336327274528) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214797333) (lf 138546787041287) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550665754) (lf 94566456688684) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353237) (lf 140749837197368) (lf 16980353237) (lf 16980353237)) (node (lf 3260685) (lf 1153025970828460092) (lf 3260685) (lf 3260685))) (node (node (lf 1368103) (lf 126452763656294) (lf 1368103) (lf 1368103)) (node (lf 4094042145) (lf 1035940071327055948) (lf 4094042145) (lf 4094042145)) (node (lf 66527500738633) (lf 1153024868095590412) (lf 66527500738633) (lf 66527500738633)) (lf 3522875)))) (node (node (node (node (lf 548875) (lf 3375437) (lf 548875) (lf 548875)) (node (lf 7046766629) (lf 16912449566) (lf 7046766629) (lf 7046766629)) (node (lf 97926681115943860034904068) (lf 1035944469373681748) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 909411) (lf 6789122473134578204686) (lf 909411) (lf 909411))) (node (node (lf 1138699) (lf 3391869) (lf 1138699) (lf 1138699)) (node (lf 91277957943850287122137102) (lf 126457528238156) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121509793849485) (lf 1022425976594284558) (lf 121509793849485) (lf 121509793849485)) (node (lf 141303419314353) (lf 7674701301061115166742) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1204243) (lf 94566926172204) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 8053882910) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406084) (lf 1022408385884373028) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007675) (lf 1153049058962374692) (lf 1007675) (lf 1007675))) (node (node (lf 102264984453258) (lf 112159246712908) (lf 102264984453258) (lf 102264984453258)) (node (lf 4094074925) (lf 954862083760619572) (lf 4094074925) (lf 4094074925)) (node (lf 14564335777) (lf 1044959920871243838) (lf 14564335777) (lf 14564335777)) (node (lf 3162395) (lf 1153042464039993412) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335443) (lf 3178841) (lf 1335443) (lf 1335443)) (node (lf 3959791659) (lf 98967723868206) (lf 3959791659) (lf 3959791659)) (node (lf 109964519030918) (lf 8456536150) (lf 109964519030918) (lf 109964519030918)) (node (lf 1663147) (lf 7674701296663068655630) (lf 1663147) (lf 1663147))) (node (node (lf 7453250302387237781643) (lf 11678031918) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450033) (lf 131955623329876) (lf 1450033) (lf 1450033)) (node (lf 12322920481182758551566) (lf 1022424877485293588) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 111830139851395718072385586) (lf 1153018271965249562) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10182836929063844724740) (lf 1080959577006932014) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638307581975) (lf 8855247897879028072492) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603545) (lf 1022424878693253158) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153060609204256988) (lf 7674728336952530599984) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 2214846489) (lf 116557159006292) (lf 2214846489) (lf 2214846489)) (node (lf 4228341807) (lf 116556688949302) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076771388835266596) (lf 140752723771472) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227943))) (node (node (node (lf 319495) (lf 3506533) (lf 319495) (lf 319495)) (node (lf 33538393350157) (lf 116560312827956) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490512069) (lf 1135039055949430896) (lf 13490512069) (lf 13490512069)) (node (lf 16980484301) (lf 6789194534027151147028) (lf 16980484301) (lf 16980484301))) (node (node (lf 43432789811215) (lf 14228185172) (lf 43432789811215) (lf 43432789811215)) (node (lf 132503030833297) (lf 15436021862) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080978823225868432) (lf 1022431474689376278) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8121131061) (lf 7231952427191074488352) (lf 8121131061) (lf 8121131061))) (node (node (lf 47832447049751) (lf 1135006071070359604) (lf 47832447049751) (lf 47832447049751)) (node (lf 94300641405253634983526424) (lf 94566456344620) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 120960373571738) (lf 140752723509296) (lf 120960373571738) (lf 120960373571738)) (node (lf 3514795) (lf 8117423177522647384120) (lf 3514795) (lf 3514795))) (node (node (lf 88255274378863047984037892) (lf 131948912345095) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819316910) (lf 1135009369000951866) (lf 12819316910) (lf 12819316910)) (node (lf 1908841) (lf 1153006176397639692) (lf 1908841) (lf 1908841)) (lf 3359031))) (node (node (node (lf 79791760605869320014184452) (lf 3482023) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304812884109) (lf 16912449590) (lf 130304812884109) (lf 130304812884109)) (node (lf 1663115) (lf 1022431474018287628) (lf 1663115) (lf 1663115)) (node (lf 16040911023) (lf 7010456384819777716246) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473613) (lf 16912449541) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 98964099989534) (lf 12550824083) (lf 12550824083)) (node (lf 51133264076869) (lf 1044959918455324698) (lf 51133264076869) (lf 51133264076869)) (node (lf 8523800679) (lf 7969930276531855818784) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972959257) (lf 102263507681338) (lf 5972959257) (lf 5972959257)) (node (lf 105016045559963) (lf 95665967775790) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810641) (lf 1022421581634715708) (lf 1810641) (lf 1810641)) (node (lf 3211535) (lf 1153040264479834172) (lf 3211535) (lf 3211535))) (node (node (lf 88859811084653856798556166) (lf 1135039056419192944) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441185969645944864) (lf 1080976068271964236) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 108807456308923179341512744) (lf 1153035863212032012) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3408193)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 11543167020) (lf 11342766245) (lf 11342766245)) (node (lf 7822338331541218279556) (lf 8855473099850629562452) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1007659) (lf 7969714093854136991758) (lf 1007659) (lf 1007659))) (node (node (lf 5033271307) (lf 3506557) (lf 5033271307) (lf 5033271307)) (node (lf 97318524477583) (lf 13691240524) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510062301325) (lf 1044959917650018318) (lf 121510062301325) (lf 121510062301325)) (node (lf 9445818464107210014896) (lf 7674728322658879438870) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3422740499) (lf 1080958477495304236) (lf 3422740499) (lf 3422740499)) (node (lf 6936804533563976614036) (lf 126452293746718) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002017000365523092) (lf 1022424878559035428) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14020088513050675216444) (lf 1153025969352065062) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 18144022421519) (lf 8926298190) (lf 18144022421519) (lf 18144022421519)) (node (lf 11658900734477227950124) (lf 1080962874132430900) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1859683) (lf 1022435875822960708) (lf 1859683) (lf 1859683)) (node (lf 3178785) (lf 1153042464174211142) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1089541) (lf 3293529) (lf 1089541) (lf 1089541)) (node (lf 11745468587) (lf 11677581358) (lf 11745468587) (lf 11745468587)) (node (lf 126457193447558) (lf 131949851967574) (lf 126457193447558) (lf 126457193447558)) (node (lf 8389533805) (lf 1153029266276384782) (lf 8389533805) (lf 8389533805))) (node (node (lf 81000834017446539126980612) (lf 12080701492) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719377) (lf 819286) (lf 3288719377) (lf 3288719377)) (node (lf 44535523155985) (lf 1022438071625023508) (lf 44535523155985) (lf 44535523155985)) (node (lf 2007219) (lf 1153025968546758682) (lf 2007219) (lf 2007219))) (node (node (lf 99516071190675) (lf 837768495663366196) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730988573316399126) (lf 1080958476085542956) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526426865689) (lf 1022438072832983078) (lf 66526426865689) (lf 66526426865689)) (node (lf 1139544861982818492) (lf 1153030368069730352) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 2617548835) (lf 116557159055444) (lf 2617548835) (lf 2617548835)) (node (lf 4228309023) (lf 8053882934) (lf 4228309023) (lf 4228309023)) (node (lf 108203214782563847118798886) (lf 140752723837016) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391789))) (node (node (node (lf 1368199) (lf 3260777) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651596) (lf 131953475846196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027399365) (lf 1022399588180606988) (lf 14027399365) (lf 14027399365)) (node (lf 7584211047) (lf 7231952420594004721684) (lf 7584211047) (lf 7584211047))) (node (node (lf 81605370651179753903570950) (lf 819205) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1080961229026295952) (lf 16107159664) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1745107) (lf 140752723296278) (lf 1745107) (lf 1745107)) (node (lf 7852564565) (lf 7969840204539308245024) (lf 7852564565) (lf 7852564565))) (node (node (lf 83573018345606) (lf 116557158711350) (lf 83573018345606) (lf 83573018345606)) (node (lf 101716906541208) (lf 954857687458938924) (lf 101716906541208) (lf 101716906541208)) (node (lf 1567320846287667276) (lf 1022421581366280248) (lf 1567320846287667276) (lf 1567320846287667276)) (node (lf 3211529) (lf 8117450199120411656248) (lf 3211529) (lf 3211529))) (node (node (lf 99517145063587) (lf 8053882887) (lf 99517145063587) (lf 99517145063587)) (node (lf 4228358201) (lf 1080966173606936634) (lf 4228358201) (lf 4228358201)) (node (lf 57731273498665) (lf 6789140486433576091660) (lf 57731273498665) (lf 57731273498665)) (lf 3522871))) (node (node (node (lf 1646727) (lf 3473779) (lf 1646727) (lf 1646727)) (node (lf 8707709976289488486540) (lf 116560715481146) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132458688525) (lf 140752723214348) (lf 51132458688525) (lf 51132458688525)) (node (lf 13577312605488510992432) (lf 7010483406417541988374) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5436219409) (lf 1032197) (lf 5436219409) (lf 5436219409)) (node (lf 33538930286629) (lf 138546787041310) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762974726248130400632900) (lf 1022413883174158368) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986798647) (lf 1153042461624074272) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416393367) (lf 112159112151116) (lf 12416393367) (lf 12416393367)) (node (lf 855787295844221098) (lf 954858786970566702) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 2105561) (lf 936852083230507068) (lf 2105561) (lf 2105561)) (node (lf 3326223) (lf 1153030369009254462) (lf 3326223) (lf 3326223))) (node (node (lf 783718705347707014) (lf 11543085086) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13356277955) (lf 9298194953222417596492) (lf 13356277955) (lf 13356277955)) (node (lf 132506789404873) (lf 1153002877996924942) (lf 132506789404873) (lf 132506789404873)) (lf 3547567))))) (node (node (node (node (node (lf 548869) (lf 3293509) (lf 548869) (lf 548869)) (node (lf 1384489) (lf 639006) (lf 1384489) (lf 1384489)) (node (lf 14161633475) (lf 131948912230478) (lf 14161633475) (lf 14161633475)) (node (lf 1080992019110232232) (lf 7674521152677973508110) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1253521) (lf 3424633) (lf 1253521) (lf 1253521)) (node (lf 34637904994343) (lf 12483231802) (lf 34637904994343) (lf 34637904994343)) (node (lf 59929625468941) (lf 1022407284896333838) (lf 59929625468941) (lf 59929625468941)) (node (lf 132507192074417) (lf 1153018271696814102) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805715085) (lf 783720902088310828) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025198314593337364) (lf 1135019264605519902) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510599237829) (lf 1022424878290599968) (lf 121510599237829) (lf 121510599237829)) (node (lf 13872496543863466164312) (lf 7231916400593078714404) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12416458905) (lf 112156897542149) (lf 12416458905) (lf 12416458905)) (node (lf 1548349) (lf 1080962874132054068) (lf 1548349) (lf 1548349)) (node (lf 14832836817) (lf 1044938474623098940) (lf 14832836817) (lf 14832836817)) (node (lf 3293461) (lf 7674737355146901635140) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1138823) (lf 3391829) (lf 1138823) (lf 1138823)) (node (lf 12416524453) (lf 11543429164) (lf 12416524453) (lf 12416524453)) (node (lf 1630279) (lf 9298239993616737894484) (lf 1630279) (lf 1630279)) (node (lf 1941707) (lf 1153012773601722382) (lf 1941707) (lf 1941707))) (node (node (lf 11476770955) (lf 3441023) (lf 11476770955) (lf 11476770955)) (node (lf 105015105904783) (lf 16107044942) (lf 105015105904783) (lf 105015105904783)) (node (lf 8117504253868195217548) (lf 1022407285298987028) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974965) (lf 1153040261929697302) (lf 974965) (lf 974965))) (node (node (lf 10403111059) (lf 837765197128482862) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424645268) (lf 6641611587432091074604) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254295) (lf 1044959919126413348) (lf 65426915254295) (lf 65426915254295)) (node (lf 141304224719069) (lf 7969822198936891752496) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 34636696870927) (lf 116557292945492) (lf 34636696870927) (lf 34636696870927)) (node (lf 103916332548268) (lf 1135006070600597556) (lf 103916332548268) (lf 103916332548268)) (node (lf 1892579) (lf 1022435875957178438) (lf 1892579) (lf 1892579)) (node (lf 3178789) (lf 1153042465382170712) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1155205) (lf 3342685) (lf 1155205) (lf 1155205)) (node (lf 12550758563) (lf 11677925422) (lf 12550758563) (lf 12550758563)) (node (lf 7047028807) (lf 131949851967588) (lf 7047028807) (lf 7047028807)) (node (lf 7315693613) (lf 1153042460416114702) (lf 7315693613) (lf 7315693613))) (node (node (lf 774698310208405636) (lf 12483338298) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7583703081) (lf 1032278) (lf 7583703081) (lf 7583703081)) (node (lf 12396716465226405969936) (lf 1022407285433204758) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1859763) (lf 1153049058291286042) (lf 1859763) (lf 1859763))) (node (node (lf 954846693886673028) (lf 98964972683316) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825655833) (lf 8855274919476792344620) (lf 3825655833) (lf 3825655833)) (node (lf 14564368585) (lf 1022420481317765168) (lf 14564368585) (lf 14564368585)) (node (lf 14093884496544902529086) (lf 7010609525898806263864) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013838499) (lf 131950321729622) (lf 12013838499) (lf 12013838499)) (node (lf 69823216705591) (lf 131949851967542) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108608413863) (lf 5903597691702104670220) (lf 128108608413863) (lf 128108608413863)) (lf 3309873))) (node (node (node (lf 598023) (lf 3457387) (lf 598023) (lf 598023)) (node (lf 103915460059277) (lf 13690830902) (lf 103915460059277) (lf 103915460059277)) (node (lf 15638143177) (lf 1022413881831981068) (lf 15638143177) (lf 15638143177)) (node (lf 7449927759) (lf 1153029266679037972) (lf 7449927759) (lf 7449927759))) (node (node (lf 95667109314694) (lf 16107217008) (lf 95667109314694) (lf 95667109314694)) (node (lf 3959873587) (lf 1080958476085461022) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 1022418280818081818) (lf 1744981) (lf 1744981)) (node (lf 16443416757) (lf 7969849211738563002400) (lf 16443416757) (lf 16443416757))) (node (node (lf 2214797335) (lf 9060679734) (lf 2214797335) (lf 2214797335)) (node (lf 34638576115755) (lf 1035922480751755308) (lf 34638576115755) (lf 34638576115755)) (node (lf 16980353237) (lf 990893079735795768) (lf 16980353237) (lf 16980353237)) (node (lf 3178765) (lf 1153042463234687032) (lf 3178765) (lf 3178765))) (node (node (lf 810740302977712260) (lf 1080990361923141639) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 4228259873) (lf 8486457149184428113996) (lf 4228259873) (lf 4228259873)) (node (lf 66528037642341) (lf 7231952416195958210572) (lf 66528037642341) (lf 66528037642341)) (lf 3391803)))) (node (node (node (node (lf 548871) (lf 3227975) (lf 548871) (lf 548871)) (node (lf 7046766631) (lf 15435874334) (lf 7046766631) (lf 7046766631)) (node (lf 97926090784102505085681668) (lf 138546787582030) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1007725) (lf 6789095451536813932558) (lf 1007725) (lf 1007725))) (node (node (lf 1646745) (lf 3187075) (lf 1646745) (lf 1646745)) (node (lf 34637770711055) (lf 116561923440716) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939107644646129676) (lf 846754801915494414) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057856689) (lf 1153022669743390742) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14027071633) (lf 918828890909671468) (lf 14027071633) (lf 14027071633)) (node (lf 103916265447589) (lf 8456421406) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771093) (lf 1022438072430329888) (lf 134704738771093) (lf 134704738771093)) (node (lf 13872496542763149099064) (lf 8117396144929766834212) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1270031589404983306) (lf 1080976069681348684) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 33539064504365) (lf 8855355988668131672116) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832771233) (lf 140750105829436) (lf 14832771233) (lf 14832771233)) (node (lf 3227927) (lf 1153035866970128452) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204363) (lf 3408215) (lf 1204363) (lf 1204363)) (node (lf 15637881001) (lf 11543707692) (lf 15637881001) (lf 15637881001)) (node (lf 98531217785703672605851654) (lf 1135023662786642004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958059) (lf 7231952417295469838350) (lf 1958059) (lf 1958059))) (node (node (lf 13624270987) (lf 1105950) (lf 13624270987) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 14227783764) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898083468) (lf 846758100450377748) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974947) (lf 7010483408616565243930) (lf 974947) (lf 974947))) (node (node (lf 7748434236364146507923) (lf 95666437799982) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 810742494550982700) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 846767996055027750) (lf 1777753) (lf 1777753)) (node (lf 139104664527037) (lf 8117414165925346115632) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10551816850933027094542) (lf 116557293060180) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 138551150149804) (lf 138546787237942) (lf 138551150149804) (lf 138551150149804)) (node (lf 57731139018789) (lf 1022435876628267088) (lf 57731139018789) (lf 57731139018789)) (lf 3309861))) (node (node (node (lf 1105927) (lf 3391845) (lf 1105927) (lf 1105927)) (node (lf 33538124898317) (lf 102266661453876) (lf 33538124898317) (lf 33538124898317)) (node (lf 5973352521) (lf 9298240003512342544486) (lf 5973352521) (lf 5973352521)) (node (lf 16980517101) (lf 6936696429023057936404) (lf 16980517101) (lf 16980517101))) (node (node (lf 918828891648401540) (lf 14227767301) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132503030849709) (lf 16912449636) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178579089) (lf 1022420479572934678) (lf 132505178579089) (lf 132505178579089)) (node (lf 8389599349) (lf 1153018272367902752) (lf 8389599349) (lf 8389599349))) (node (node (lf 1237015) (lf 1080962875541815348) (lf 1237015) (lf 1237015)) (node (lf 66524279119913) (lf 918828890439909420) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810587) (lf 1022435874480783408) (lf 1810587) (lf 1810587)) (node (lf 3195139) (lf 8560136028093227171896) (lf 3195139) (lf 3195139))) (node (node (lf 55528894308389) (lf 126452897726564) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823216672799) (lf 9298077849736501100602) (lf 69823216672799) (lf 69823216672799)) (node (lf 9076870068535266394278) (lf 7674521151578461880332) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424565))) (node (node (node (lf 335897) (lf 3408241) (lf 335897) (lf 335897)) (node (lf 103915728511117) (lf 819254) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679563) (lf 1022421578413490188) (lf 1679563) (lf 1679563)) (node (lf 7449731119) (lf 1153049057888632852) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288473615) (lf 1089656) (lf 3288473615) (lf 3288473615)) (node (lf 12148170915) (lf 95665967710238) (lf 12148170915) (lf 12148170915)) (node (lf 51132995625029) (lf 1022425977399590938) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147495) (lf 1153029267484344352) (lf 8121147495) (lf 8121147495))) (node (node (lf 3825410069) (lf 9060728886) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550600218) (lf 1135001672554086444) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353229) (lf 140752723574840) (lf 16980353229) (lf 16980353229)) (node (lf 3293453) (lf 1153029269363392572) (lf 3293453) (lf 3293453))) (node (node (lf 56628540153895) (lf 126451891093511) (lf 56628540153895) (lf 56628540153895)) (node (lf 3825606689) (lf 1135019264605601868) (lf 3825606689) (lf 3825606689)) (node (lf 66527500738601) (lf 1153025967607234572) (lf 66527500738601) (lf 66527500738601)) (lf 3244349)))) (node (node (node (node (lf 286739) (lf 3457357) (lf 286739) (lf 286739)) (node (lf 3825606697) (lf 1032222) (lf 3825606697) (lf 3825606697)) (node (lf 117111478853827) (lf 1080980466318475348) (lf 117111478853827) (lf 117111478853827)) (node (lf 909355) (lf 7010483402019495477262) (lf 909355) (lf 909355))) (node (node (lf 1006739467) (lf 3416479) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510375) (lf 131955086458956) (lf 97318524510375) (lf 97318524510375)) (node (lf 121510062301381) (lf 1022431474152505358) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506789224625) (lf 7969849206241004863510) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1543675923) (lf 94566926286892) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025317) (lf 8456536094) (lf 134702591025317) (lf 134702591025317)) (node (lf 8117540287063797563540) (lf 1022418281489170468) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2072701) (lf 1153018272770555942) (lf 2072701) (lf 2072701))) (node (node (lf 18144022454295) (lf 1135019265209892940) (lf 18144022454295) (lf 18144022454295)) (node (lf 8389107765) (lf 954862085505450036) (lf 8389107765) (lf 8389107765)) (node (lf 17248755873) (lf 140750239850558) (lf 17248755873) (lf 17248755873)) (node (lf 3244315) (lf 1153049061109858372) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3211609) (lf 1597587) (lf 1597587)) (node (lf 3959808043) (lf 11677384750) (lf 3959808043) (lf 3959808043)) (node (lf 1035937878814244998) (lf 1135033558256894038) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1071986468854513834) (lf 7969849201842958352398) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 1155085) (lf 12080021509) (lf 1155085) (lf 1155085)) (node (lf 3288719405) (lf 14228062292) (lf 3288719405) (lf 3288719405)) (node (lf 12322920480632667160590) (lf 1022425976996937748) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2023669) (lf 1153022670011826202) (lf 2023669) (lf 2023669))) (node (node (lf 10182981044251920580612) (lf 95666438078510) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93696104730989123407855654) (lf 810742498980167724) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882121) (lf 1022425978204897318) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153060609204256956) (lf 8117450194722365145136) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 2214846481) (lf 116556286296071) (lf 2214846481) (lf 2214846481)) (node (lf 4228341791) (lf 138546787303478) (lf 4228341791) (lf 4228341791)) (node (lf 1892455) (lf 1022438076188426328) (lf 1892455) (lf 1892455)) (lf 3260711))) (node (node (node (lf 581639) (lf 3539301) (lf 581639) (lf 581639)) (node (lf 33538124849165) (lf 12080300084) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027399367) (lf 124807724097604) (lf 14027399367) (lf 14027399367)) (node (lf 16980484269) (lf 6936768486617095995412) (lf 16980484269) (lf 16980484269))) (node (node (lf 43433863553039) (lf 704517) (lf 43433863553039) (lf 43433863553039)) (node (lf 797232803100295312) (lf 15436071014) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1728595) (lf 1022435872735952918) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 7969822190140798730272) (lf 8389566565) (lf 8389566565))) (node (node (lf 84022336846697872777953286) (lf 102263507337270) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716906541208) (lf 954857685714108460) (lf 101716906541208) (lf 101716906541208)) (node (lf 1810525) (lf 140749300523056) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 1153025970560024632) (lf 3547567) (lf 3547567))) (node (node (lf 88255274414891845003001860) (lf 131950455947364) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564858) (lf 102263037919290) (lf 1564858) (lf 1564858)) (node (lf 62129454243941) (lf 7674566187574735667212) (lf 62129454243941) (lf 62129454243941)) (lf 3408183))) (node (node (node (lf 1187975) (lf 3359091) (lf 1187975) (lf 1187975)) (node (lf 6936768500368374268044) (lf 1032246) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679437) (lf 1022435872064864268) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 7969687076654419230742) (lf 1974385) (lf 1974385))) (node (node (lf 5435957261) (lf 16912523388) (lf 5435957261) (lf 5435957261)) (node (lf 1482805) (lf 98964502642718) (lf 1482805) (lf 1482805)) (node (lf 51133264076821) (lf 140752723329050) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523800663) (lf 1153035864554209312) (lf 8523800663) (lf 8523800663))) (node (node (lf 5973155865) (lf 1080966174076698682) (lf 5973155865) (lf 5973155865)) (node (lf 103916399648923) (lf 837765196658720814) (lf 103916399648923) (lf 103916399648923)) (node (lf 2105565) (lf 882808887701962812) (lf 2105565) (lf 2105565)) (node (lf 3244303) (lf 1153042463503122492) (lf 3244303) (lf 3244303))) (node (node (lf 88859811120682653817520134) (lf 138546787581957) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441185969377509408) (lf 112158239916108) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 108807751456828358694338600) (lf 1153040261258608652) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3440961)))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 1138821) (lf 1138821)) (node (lf 11879653543) (lf 102266124582956) (lf 11879653543) (lf 11879653543)) (node (lf 918844288368394372) (lf 1035944470581657684) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 614443) (lf 8117288046444081840142) (lf 614443) (lf 614443))) (node (node (lf 1812062219) (lf 3539325) (lf 1812062219) (lf 1812062219)) (node (lf 131403519221927) (lf 14227767374) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306155323533) (lf 140752723230734) (lf 130306155323533) (lf 130306155323533)) (node (lf 8892402629997261095088) (lf 8117450180428713984022) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5570256915) (lf 94566926450732) (lf 5570256915) (lf 5570256915)) (node (lf 9002857885867424759972) (lf 1135039055815114782) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834291348) (lf 1022425978070679588) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 14020088513050138345532) (lf 1153049059096592422) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 34636831121431) (lf 131950321729614) (lf 34636831121431) (lf 34636831121431)) (node (lf 103916399665325) (lf 98964503035956) (lf 103916399665325) (lf 103916399665325)) (node (lf 827491) (lf 1022438074846249028) (lf 827491) (lf 827491)) (node (lf 3211553) (lf 8117540284307098763344) (lf 3211553) (lf 3211553)))) (node (node (node (lf 106501) (lf 3342681) (lf 106501) (lf 106501)) (node (lf 11611234467) (lf 116559910174766) (lf 11611234467) (lf 11611234467)) (node (lf 1646665) (lf 138546921832534) (lf 1646665) (lf 1646665)) (node (lf 7584194637) (lf 8560181040999756775438) (lf 7584194637) (lf 7584194637))) (node (node (lf 9887797121270128132100) (lf 442373) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7583703087) (lf 15435874390) (lf 7583703087) (lf 7583703087)) (node (lf 62127843434513) (lf 1044959918052671508) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023651) (lf 1153029267081691162) (lf 2023651) (lf 2023651))) (node (node (lf 117108257235091) (lf 918833288956182580) (lf 117108257235091) (lf 117108257235091)) (node (lf 1515577) (lf 94566053494828) (lf 1515577) (lf 1515577)) (node (lf 12691760790363645214744) (lf 1044959919260631078) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1720444884832141422) (lf 1153035865627951152) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 3422871587) (lf 8926298198) (lf 3422871587) (lf 3422871587)) (node (lf 8523341879) (lf 1080990361923141686) (lf 8523341879) (lf 8523341879)) (node (lf 108203214782563297027211302) (lf 1044959922884509788) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457325))) (node (node (node (lf 1630343) (lf 3309929) (lf 1630343) (lf 1630343)) (node (lf 90673421238057828838834188) (lf 12080578612) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564270277) (lf 1022401787203895308) (lf 14564270277) (lf 14564270277)) (node (lf 8523751535) (lf 7969822183543728963604) (lf 8523751535) (lf 8523751535))) (node (node (lf 81605370723237347941498886) (lf 1089636) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1080961228892078224) (lf 16912449656) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14295916739) (lf 1022405086678351898) (lf 14295916739) (lf 14295916739)) (node (lf 7852564533) (lf 8560136014899087638560) (lf 7852564533) (lf 7852564533))) (node (node (lf 10201784454) (lf 8926298166) (lf 10201784454) (lf 10201784454)) (node (lf 12416516248) (lf 1080958476085805100) (lf 12416516248) (lf 12416516248)) (node (lf 1810645) (lf 1022424879901212728) (lf 1810645) (lf 1810645)) (node (lf 3227913) (lf 1153029269094957112) (lf 3227913) (lf 3227913))) (node (node (lf 99517413499043) (lf 9060679780) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228358193) (lf 1135009369135480890) (lf 4228358193) (lf 4228358193)) (node (lf 66528037642343) (lf 1153011673955860492) (lf 66528037642343) (lf 66528037642343)) (lf 3178809))) (node (node (node (lf 1187973) (lf 3539315) (lf 1187973) (lf 1187973)) (node (lf 8707709974640019669132) (lf 12482953274) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132727140421) (lf 1022398488803180558) (lf 51132727140421) (lf 51132727140421)) (node (lf 13577312605488510795824) (lf 7674566193072293806102) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9731956877) (lf 1089662) (lf 9731956877) (lf 9731956877)) (node (lf 33538930286613) (lf 1135009369000722462) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762974726248130400632852) (lf 1022418281220735008) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986667575) (lf 1153049058693939232) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563877015) (lf 112159246368844) (lf 14563877015) (lf 14563877015)) (node (lf 855787295844221082) (lf 1135002771931185198) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1777825) (lf 1022431477239513148) (lf 1777825) (lf 1777825)) (node (lf 3178773) (lf 1153035866567475262) (lf 3178773) (lf 3178773))) (node (node (lf 8486285992611741450374) (lf 12080021534) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13624713411) (lf 1080976068808933452) (lf 13624713411) (lf 13624713411)) (node (lf 131957033582792) (lf 5682272792713718054926) (lf 131957033582792) (lf 131957033582792)) (lf 3178821))))) (node (node (node (node (node (lf 90119) (lf 3342661) (lf 90119) (lf 90119)) (node (lf 2751782949) (lf 14227767326) (lf 2751782949) (lf 2751782949)) (node (lf 8338874188302428700867) (lf 8053768270) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131957033337000) (lf 8117243010447808053262) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 1384593) (lf 3449251) (lf 1384593) (lf 1384593)) (node (lf 26941189316623) (lf 138550948364346) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947140) (lf 1022408384407977998) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507191877809) (lf 6936804516513626652694) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879456909) (lf 810742499852582956) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740197) (lf 1080980466318344222) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510599237781) (lf 1022425977802244128) (lf 121510599237781) (lf 121510599237781)) (node (lf 13872496543863466164280) (lf 1153018272636338212) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14563942553) (lf 112159112331340) (lf 14563942553) (lf 14563942553)) (node (lf 4094124085) (lf 98964100005940) (lf 4094124085) (lf 4094124085)) (node (lf 17248788697) (lf 1044959920737026108) (lf 17248788697) (lf 17248788697)) (node (lf 3326229) (lf 8560181070686570725444) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204359) (lf 3424597) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 11543543852) (lf 15637749925) (lf 15637749925)) (node (lf 47834058006599) (lf 1080980467258097748) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941675) (lf 1153018271159943182) (lf 1941675) (lf 1941675))) (node (node (lf 13624254603) (lf 3473791) (lf 13624254603) (lf 13624254603)) (node (lf 105015105872015) (lf 983118) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707800064226900869260) (lf 1022408384810631188) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958563) (lf 1153042460952985622) (lf 958563) (lf 958563))) (node (node (lf 12013723795) (lf 918829990421299246) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796967) (lf 8855220876281263800364) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104419557713788998) (lf 140752723410980) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 141304224719037) (lf 1153022671488221232) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 34636696838159) (lf 116554944118789) (lf 34636696838159) (lf 34636696838159)) (node (lf 1135011022429913260) (lf 102260353220662) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1859779) (lf 1022438074980466758) (lf 1859779) (lf 1859779)) (node (lf 3195173) (lf 1153049062452035672) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1220741) (lf 3318163) (lf 1220741) (lf 1220741)) (node (lf 12550758539) (lf 138550143057966) (lf 12550758539) (lf 12550758539)) (node (lf 5436416069) (lf 138546787582052) (lf 5436416069) (lf 5436416069)) (node (lf 8389501005) (lf 1153049057485979662) (lf 8389501005) (lf 8389501005))) (node (node (lf 918813498284261508) (lf 12483354682) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7583703057) (lf 15435874404) (lf 7583703057) (lf 7583703057)) (node (lf 14027432137) (lf 1022408384944848918) (lf 14027432137) (lf 14027432137)) (node (lf 1728691) (lf 6789140497428692369440) (lf 1728691) (lf 1728691))) (node (node (lf 7822230218758660702340) (lf 98964972798004) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120639543) (lf 837764097147093036) (lf 8120639543) (lf 8120639543)) (node (lf 14564368537) (lf 1022424879364341808) (lf 14564368537) (lf 14564368537)) (node (lf 17249050865) (lf 7231970454783723536440) (lf 17249050865) (lf 17249050865))) (node (node (lf 11476983971) (lf 131950455947350) (lf 11476983971) (lf 11476983971)) (node (lf 69823216705583) (lf 138546787582006) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407143297191) (lf 7674485122781442850828) (lf 131407143297191) (lf 131407143297191)) (lf 3309875))) (node (node (node (lf 204817) (lf 3506539) (lf 204817) (lf 204817)) (node (lf 103915728511141) (lf 639030) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663051) (lf 1022418279878557708) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 1153035863748902932) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187857) (lf 16107044871) (lf 1187857) (lf 1187857)) (node (lf 3691405347) (lf 1135001672419213342) (lf 3691405347) (lf 3691405347)) (node (lf 51133264076883) (lf 846761398985261082) (lf 51133264076883) (lf 51133264076883)) (node (lf 138554908508340) (lf 8117423164328507850784) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 3825410071) (lf 138546787041285) (lf 3825410071) (lf 3825410071)) (node (lf 32439015923739) (lf 9298239971626505338924) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980353229) (lf 1022438074040942648) (lf 16980353229) (lf 16980353229)) (node (lf 3195149) (lf 1153049060304551992) (lf 3195149) (lf 3195149))) (node (node (lf 810742502000967812) (lf 1080990363466727526) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4094107697) (lf 8855392030659290234956) (lf 4094107697) (lf 4094107697)) (node (lf 62129454227529) (lf 7674674273965792755724) (lf 62129454227529) (lf 62129454227529)) (lf 3440955)))) (node (node (node (node (lf 155659) (lf 3260743) (lf 155659) (lf 155659)) (node (lf 3288670245) (lf 16107044894) (lf 3288670245) (lf 3288670245)) (node (lf 97926681079912863791333380) (lf 8456699982) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 893003) (lf 7010456380421731205134) (lf 893003) (lf 893003))) (node (node (lf 1646761) (lf 3219847) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122169894) (lf 13690912844) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724082829) (lf 1022420479036063758) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057660081) (lf 1153024868766679062) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14027202705) (lf 94566926106668) (lf 14027202705) (lf 14027202705)) (node (lf 103916265447573) (lf 126450683117598) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510330671253) (lf 1044959918857977888) (lf 121510330671253) (lf 121510330671253)) (node (lf 1024123) (lf 1153022670682914852) (lf 1024123) (lf 1024123))) (node (node (lf 12550627475) (lf 112159112495180) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860085) (lf 1035926877187457076) (lf 68723570860085) (lf 68723570860085)) (node (lf 17248788641) (lf 1022424880303865918) (lf 17248788641) (lf 17248788641)) (node (lf 3277079) (lf 8560262135479863541828) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335435) (lf 3424599) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 138550008840236) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 126450683117654) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859787) (lf 1153022669206519822) (lf 1859787) (lf 1859787))) (node (node (lf 11476885643) (lf 11543814188) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959783715651726) (lf 14227898452) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535523106831) (lf 1022420479438716948) (lf 44535523106831) (lf 44535523106831)) (node (lf 974899) (lf 7969714100451206758426) (lf 974899) (lf 974899))) (node (node (lf 1220629) (lf 95666437914670) (lf 1220629) (lf 1220629)) (node (lf 65424767508519) (lf 6862999537914772619308) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106603593) (lf 1022420480646676518) (lf 48934106603593) (lf 48934106603593)) (node (lf 139104664395965) (lf 1153024870511509552) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10551816850382935736334) (lf 1035944471588290644) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564735) (lf 116556286296118) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280644) (lf 1022438075651555408) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162407))) (node (node (node (lf 122887) (lf 3424613) (lf 122887) (lf 122887)) (node (lf 33538393350181) (lf 112162266251316) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047094345) (lf 126452293894246) (lf 7047094345) (lf 7047094345)) (node (lf 16175177933) (lf 6493992585651732906004) (lf 16175177933) (lf 16175177933))) (node (node (lf 1171471) (lf 14228168788) (lf 1171471) (lf 1171471)) (node (lf 132503030849681) (lf 1032292) (lf 132503030849681) (lf 132503030849681)) (node (lf 16174948553) (lf 1022424877619511318) (lf 16174948553) (lf 16174948553)) (node (lf 8121131109) (lf 6936804522011184791584) (lf 8121131109) (lf 8121131109))) (node (node (lf 47830836387863) (lf 98964972961844) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639529) (lf 94563771990060) (lf 8120639529) (lf 8120639529)) (node (lf 1728667) (lf 1044959919931719728) (lf 1728667) (lf 1728667)) (node (lf 3326211) (lf 1153024871048380472) (lf 3326211) (lf 3326211))) (node (node (lf 55528894341157) (lf 131948912345093) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216607263) (lf 1135009369000886330) (lf 69823216607263) (lf 69823216607263)) (node (lf 8781695141208057757862) (lf 8117243009348296425484) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473717))) (node (node (node (lf 598041) (lf 3441009) (lf 598041) (lf 598041)) (node (lf 130304007577741) (lf 16107044918) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980235) (lf 1022424876948422668) (lf 13758980235) (lf 13758980235)) (node (lf 16175194343) (lf 5903651740395191353366) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957263) (lf 983047) (lf 5435957263) (lf 5435957263)) (node (lf 12148170899) (lf 98959670804510) (lf 12148170899) (lf 12148170899)) (node (lf 51132995624981) (lf 1022431474957811738) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147479) (lf 7969885240535582031904) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972893717) (lf 918836587491065914) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124557991190806554) (lf 810743594062610478) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139103053717709) (lf 140749837393976) (lf 139103053717709) (lf 139103053717709)) (node (lf 3326221) (lf 1153030368875036732) (lf 3326221) (lf 3326221))) (node (node (lf 56628540203047) (lf 126452897874022) (lf 56628540203047) (lf 56628540203047)) (node (lf 1441185969646010416) (lf 112158642454604) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 66528037642313) (lf 1153029266142167052) (lf 66528037642313) (lf 66528037642313)) (lf 3350935)))) (node (node (node (node (lf 548883) (lf 3440975) (lf 548883) (lf 548883)) (node (lf 7046832169) (lf 95669054717996) (lf 7046832169) (lf 7046832169)) (node (lf 117111747289283) (lf 116556286427220) (lf 117111747289283) (lf 117111747289283)) (node (lf 811083) (lf 7305631307199385174030) (lf 811083) (lf 811083))) (node (node (lf 1812045835) (lf 3441021) (lf 1812045835) (lf 1812045835)) (node (lf 97318524510351) (lf 13691191372) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323589) (lf 1022435872199081998) (lf 130306155323589) (lf 130306155323589)) (node (lf 141303419117745) (lf 8117423158830949711894) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1812111379) (lf 1035922481221517356) (lf 1812111379) (lf 1812111379)) (node (lf 103915996881045) (lf 1080990361923141662) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406036) (lf 846766896543399972) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14020088513050675347548) (lf 1153022670817132582) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 18144022454287) (lf 1135019265344110668) (lf 18144022454287) (lf 18144022454287)) (node (lf 8389107757) (lf 98962758090804) (lf 8389107757) (lf 8389107757)) (node (lf 17248690337) (lf 1022425980218163268) (lf 17248690337) (lf 17248690337)) (node (lf 3490079) (lf 8560226107782356140102) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597603) (lf 3227993) (lf 1597603) (lf 1597603)) (node (lf 3959775267) (lf 102266258800686) (lf 3959775267) (lf 3959775267)) (node (lf 1035937878814244998) (lf 126452293746774) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941613) (lf 8117423154432903200782) (lf 1941613) (lf 1941613))) (node (node (lf 9887652990688889487364) (lf 12080685108) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62125695688749) (lf 138552693194836) (lf 62125695688749) (lf 62125695688749)) (node (lf 1712209) (lf 1022431474555158548) (lf 1712209) (lf 1712209)) (node (lf 2007267) (lf 1153024869035114522) (lf 2007267) (lf 2007267))) (node (node (lf 83418980840614172431630340) (lf 95666572345390) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855638) (lf 810742499382820908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882073) (lf 1022431475763118118) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153060609204125884) (lf 8560172052492199690288) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1297054836638023696) (lf 116557293224020) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 8523341883) (lf 8456421430) (lf 8523341883) (lf 8523341883)) (node (lf 57731273252903) (lf 1044959922616074328) (lf 57731273252903) (lf 57731273252903)) (lf 3309863))) (node (node (node (lf 1171591) (lf 3424615) (lf 1171591) (lf 1171591)) (node (lf 90671650296583557193433100) (lf 12080414772) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564270279) (lf 1022395190134030348) (lf 14564270279) (lf 14564270279)) (node (lf 15906480301) (lf 1153018271562596372) (lf 15906480301) (lf 15906480301))) (node (node (lf 43433863667727) (lf 1089622) (lf 43433863667727) (lf 43433863667727)) (node (lf 1080961229026328744) (lf 16107110512) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 5839167571) (lf 1022438071759241238) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 1153022670414479392) (lf 8389566549) (lf 8389566549))) (node (node (lf 84023517438318590189256710) (lf 112159112134710) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416614568) (lf 8855392013067104190508) (lf 12416614568) (lf 12416614568)) (node (lf 68725718556749) (lf 846777891659677752) (lf 68725718556749) (lf 68725718556749)) (node (lf 3383707) (lf 7674728341350577111096) (lf 3383707) (lf 3383707))) (node (node (lf 88255274414894044227608580) (lf 8053882885) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819316910) (lf 9298194943326812946490) (lf 12819316910) (lf 12819316910)) (node (lf 66527500755045) (lf 7969714092754625363980) (lf 66527500755045) (lf 66527500755045)) (lf 3424567))) (node (node (node (lf 1253511) (lf 3391859) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488486564) (lf 112162668904506) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388921869) (lf 1022438071088152588) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454063665) (lf 1153006177068728342) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288604689) (lf 16912449543) (lf 3288604689) (lf 3288604689)) (node (lf 31339638579237) (lf 116553870131230) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972254741) (lf 1022407286104293408) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800631) (lf 8117540257918819696672) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268893333) (lf 102263507845178) (lf 10268893333) (lf 10268893333)) (node (lf 103916399583387) (lf 9298077843139431333934) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810593) (lf 1022424880169648188) (lf 1810593) (lf 1810593)) (node (lf 3260687) (lf 1153049060572987452) (lf 3260687) (lf 3260687))) (node (node (lf 127005338443943) (lf 138547391594616) (lf 127005338443943) (lf 127005338443943)) (node (lf 1597507) (lf 8855473095452583051340) (lf 1597507) (lf 1597507)) (node (lf 108807751488355205487591464) (lf 1153042460281896972) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3473729)))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 1204357) (lf 1204357)) (node (lf 12416524455) (lf 112161729380396) (lf 12416524455) (lf 12416524455)) (node (lf 954873085387358340) (lf 9298194957620464107604) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 109412288176133264657432618) (lf 1153009475066789902) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5033287691) (lf 3359103) (lf 5033287691) (lf 5033287691)) (node (lf 105015240155279) (lf 704590) (lf 105015240155279) (lf 105015240155279)) (node (lf 121509793800333) (lf 1022399588717477908) (lf 121509793800333) (lf 121509793800333)) (node (lf 9445818464107209818288) (lf 1153029266813255702) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10134659219) (lf 1135001673023848492) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 131949851967518) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106587159) (lf 1022431475628900388) (lf 48934106587159) (lf 48934106587159)) (node (lf 114852565098911132447113276) (lf 6936804530807277813808) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 34636831121423) (lf 131950455947342) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100906021045) (lf 8855473082258443518004) (lf 139100906021045) (lf 139100906021045)) (node (lf 843875) (lf 1044959921273897028) (lf 843875) (lf 843875)) (node (lf 3244321) (lf 1153040265822011472) (lf 3244321) (lf 3244321)))) (node (node (node (lf 172037) (lf 3195229) (lf 172037) (lf 172037)) (node (lf 12550774955) (lf 11677646894) (lf 12550774955) (lf 12550774955)) (node (lf 4899528773) (lf 1080990361923141732) (lf 4899528773) (lf 4899528773)) (node (lf 7584194605) (lf 1153030365788028942) (lf 7584194605) (lf 7584194605))) (node (node (lf 9887797121270329483268) (lf 1089590) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3288703017) (lf 16107044950) (lf 3288703017) (lf 3288703017)) (node (lf 12396576851988690042896) (lf 140752723279892) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023635) (lf 1153035864151556122) (lf 2023635) (lf 2023635))) (node (node (lf 117110136283283) (lf 98964972617780) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825655861) (lf 1135001672419295276) (lf 3825655861) (lf 3825655861)) (node (lf 103972048106303450790821912) (lf 140752723427366) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 14093884496544902529086) (lf 1153040263674527792) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3422904355) (lf 6711590919) (lf 3422904355) (lf 3422904355)) (node (lf 4228243487) (lf 126451891093558) (lf 4228243487) (lf 4228243487)) (node (lf 131407277777095) (lf 140752723869788) (lf 131407277777095) (lf 131407277777095)) (lf 3522861))) (node (node (node (lf 139271) (lf 3342697) (lf 139271) (lf 139271)) (node (lf 90673421238059478307602444) (lf 138550545711156) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15638012101) (lf 1022405085738827788) (lf 15638012101) (lf 15638012101)) (node (lf 7584211023) (lf 8117396136133673811988) (lf 7584211023) (lf 7584211023))) (node (node (lf 783705509597364358) (lf 1106020) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1466419) (lf 1032312) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 1022407285701640218) (lf 14295916691) (lf 14295916691)) (node (lf 7852433461) (lf 1153024869437767712) (lf 7852433461) (lf 7852433461))) (node (node (lf 10134634630) (lf 126452763508790) (lf 10134634630) (lf 10134634630)) (node (lf 101716906541208) (lf 1135001672419557420) (lf 101716906541208) (lf 101716906541208)) (node (lf 1810637) (lf 1022425979412856888) (lf 1810637) (lf 1810637)) (node (lf 3260681) (lf 8117504242315940200504) (lf 3260681) (lf 3260681))) (node (node (lf 99517413531813) (lf 138546787418117) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228358177) (lf 112155958034508) (lf 4228358177) (lf 4228358177)) (node (lf 62129454243913) (lf 7231916387398939181068) (lf 62129454243913) (lf 62129454243913)) (lf 3277113))) (node (node (node (lf 1253509) (lf 3252619) (lf 1253509) (lf 1253509)) (node (lf 8707709976289488437388) (lf 12483067962) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388872717) (lf 1022399588314824718) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312604388730732592) (lf 7969714098252183502870) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10805715087) (lf 1032199) (lf 10805715087) (lf 10805715087)) (node (lf 31339638464533) (lf 102263037575198) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974708232082422267924) (lf 846764697520144416) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023654) (lf 6789194542823244169252) (lf 2023654) (lf 2023654))) (node (node (lf 10805780629) (lf 954875276826345479) (lf 10805780629) (lf 10805780629)) (node (lf 855787295844155546) (lf 9298239972726016966702) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 2105553) (lf 972880880249536572) (lf 2105553) (lf 2105553)) (node (lf 3195157) (lf 1153040264614051902) (lf 3195157) (lf 3195157))) (node (node (lf 1035920284480454790) (lf 442398) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14161584323) (lf 1080976069211586636) (lf 14161584323) (lf 14161584323)) (node (lf 131957033582760) (lf 5903633721598635327502) (lf 131957033582760) (lf 131957033582760)) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p32710 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10de5bf82b516cd100e21b85a708061b22059c6c9025a18c431780b32089206e76f8f4f07da3cba3a9c6630b751d16388866909661d143a9881aa21f040c886c0ad01c1442e32281cf04b13c6e71c82871e353b867708e15095e3b8a881cfaf1095199e2cf86670df6440a884c6d5220f08d444fc3c7113d44162e9869aa20707bc2dd489f8cd61f8e387889e8eaf1d5c3f151018daa190438cc70f0e311ef643987bca1ff3c4473182ff1e9d43f6022804b099212b287dc7d7112d40a61de83c112453ec67d883f08e371c3c38d4fbd846a3ef244fc7192052227a40cc873103143e61e083b7124943de44e875507dd415e38790570e3143d61718302a1e70c0c428c85110e61f3a878c2330712423a877c04500920b3411d8278a1db0b8419f8334a1d718b434f50e9840e34f2866d0cd00e5439e14b829f0705439603990cd017d438e02280490d3618b413c50e18cde173286fcfd30fe1437643988508b73198c2dc475d90fe1d7403947a3904606dc3f787a2a1b7130c856d0ad00e542de03990b703a143664278887112d435e14c81fca1ab20cc3c4c88d0f1121de44a88770d6543060db90c10f19434e41a877f911e1dfa868c2e30609433e2248542a19b42f43ad50cb822a055a80fc17d02b51d9e80f8766a1930cdc45287d7910e1f5a863c6dd10f3221c43c86b28f9722543e5483790fe20da862c79b0ee322343b850c3906e430643f879e90631be429388310b7142fe40e90bd911e1d9a85dc40909f542e603981d3216f1e9c3ad50b58a861d7e039875f107142ce03984c5215b42b43ae50b1889a05cc2a184c5215f20dc856c87f103d1ea643f87a8a157040c04850a99f620fba853c1890121429616690a38ce20aba850c16702ea14a228ec20f03a1145628a86b90a39427e20183fb0a2540e638983c520c920be443882e90c3187c33c903910c14276424881aa137043c04850998ff61faa3ecc7d910b321cc42c502f8e260f148175097856a0a4244fc89f0fc61cfe388873f0d5e0da284ac8912127228444f873ca1233f4c448508f8e260ec4817508da08a18d2845c3c31125422637986630e79421e08080e0a10b18bc3618552a10710a42dc50818bfe41fe114835ea0fb19ac3a1507b88be024283cc46d09b6158c2a9446f89c60e047d582f108dd3f3e39b87390d763f3a3c9c88d0f2541de3af807289c718cc122824709c51f8642387e08eaf1d5c3dc50758cba1cf2432c8650c3d41ce33882aa91271c3c37a87408ea31d444495071897219f2837c651099212a2836c2430c69416e82d882e8e871c443a1506b848e06441c050698cd21d0a833c893112a1fca832c6f70e81418e092815ea0c3197482fc6f70e79137e370851685b3137426f803885af0b6404382d6a0bb19ac38886f707961cfa82dc88711494166388871720af40c482ac7110de6198c39f45bd8b3e16f2390c6470dae1c82829c5a50b5207f2828c75710c2187a827c61f11222284430504d8ca2404413b82cd03f911be179847308dd412e058818f08df11c401c440588de11ac01c412b816210140958038a0930e8432a8276a08f0b0c33d50458b4e16a401c50438dea1cf240ac873102941062b686530e7140fe33d903d91262254436503b9f5e21aa81cc8a110d540de32b900ca06b1974819c7110e7d40c6814889e90af221c42b435986b2187a418c85910e620c2817c2e506d140b626b85268e7b1c4439e502b8ad61b84399502991422242149c7110e8a409c14947c190e61f02813c7c110e6229a812c0730fbe1d7e434875e8b830fec21a429d80b6170414e81fc864b012410d81c103c90c6e18d86bb0649408e02d821d053207ea062c04504da0312810c77f203f223c3ce501d85d60dea80dc5830b021a7a80cc0470302024280bc5c508b23fea2e3c5a50b8e18d280ac1c103c5404e2d3841ca023087410d8276a01f341c2208d0888031004219500d847e18d2805c18908ca40227fbc23b1fed3fee02d8ffaa013016c10f8090a00f04840a1500583260de4801c5510c694006090818102853ffe11d86571ffb11b431a4ffb83fe00dc21b4ff9830a06e27fbc67305593fd602e845901213fce77e86771de93fc613682dc9fdf09c47f04fed82420c4c0a14feb9fc2031c7f4c65704ed3f9e1b981929fcb04140dc4fe388c61a443024fe1808a03123d3c88f0f4d3f7e10d805b038207fa000c013000e0004039842b0eb2202644688089fbb1c4437b83cd0e893f6e23180909fb33f5c38f88910eae1f8c43a83690c321aca7ebc60b0c221acc1b48879110e1f9a7eac47108693f4e45087e29f77167436e86451f753f4619f83f09f9f189c1bd4fcd85d60c8a7e5c6270e753f2623685528ff31ae42a947558eaa1fe27e3c15303513f1636c864907321c627dfc4db0aa53ee63888fc48fcb1c447df875711223ee43f2875111463f163a087430d4a182438c4fb986d61aac7dc4fc391463f0644a87e49f7f1c443f1889f06d61abc3a04fbd85c60da27ddc1cf0b653ee61b686110e31218e388866b04621cfc30f88a306b32254431435786b2022c1ab4fb78d9a191c38c4fb58da60d2c3844fb3856a19ac1e083ef0e7e3ec63f88faf9142227a7d6c6e10e751d4e3a988a89f57154c363838089c7154c27084e3007117fe042808b05b917f62fe808f0bfd) (ReplayFast.packedGroup 6 0x52a8e7c6bb0701473608280cca39705e40ae51c981fe038a8e3c77f0f15471633590329c2b068470a51c38dc60e7c17587350c4e0e028dac3bb236947061099076a37f1b3438d518389ae460a8dec643231946ee3b5878286d70b8c1c3836aa373021416d51b78dd61d028dac1530dfa46c28d9c6470e3946c619f91af85c20cda8d6c3bf04620a428d5c6550e6946a63759188a34f02140a251a5839616c28d1c4650c0d46860e786dd0b61467e1e68864a0fb0f3c83e519d871e21ca8cdc6d70e35466637187348e3f184438f5197847609ea8cac23b055d464e11d8634a323073c181518f81ae10a425a518d881616ca7e8c3951fa1462e1a38708a3131c5c8188740904b20944515187814200e28c2c6f70de231428c1c153230314c4294517f8a6213ea8bec153085214aa3ecc17702b50dfe3ec8334848f091c1bf517b909e1c22148c0d70cda0a4274ac19503323a528bcc63304f545de172836aa2eb05f40ae51738fa21aca846c191031e0de48465171811210728b7c41d0a2945b615a83eea2d706141ae516985d60c7a8b3c17902b544c626b9130a2cb0e7c39d5163871208cc1b6516189ae13ea8afc37307a9457611f837aa2b70bac364515984860f628abc8a30ea21c5a8aac6410daa1c5a055c0ab01c9454e11f901ca2a302947f051478dd6451a8a7c1dd04ed45361e19068a2970ffc20d51498c920e5c38c514787861d0282dd05b0a5145162e984250b95450e26d8512a28340c438c513f8ce6172a44dc829113544f61fd8432a27706542945139832a3a6289bc41d0a2544d611081faa26710344038072a26314c4293512f89b610642b18512a25b0cf418e512b8152037a894c7511105449e092912582f6056a891c6cf0bae1c1a890c75b0f6e07c288fc56b0a2d4476106875ca23706040a1511984860dea88bc0a901c944562eb8fb38c863eca7bfce990a463dfa889c5690b31439610c820b0ea5435e2b08732a197194c39950b18152421a841c0a901c141963238716a09b194c2b387329fe3040c0714fed8ca615bc3994feb8ade107a7ecce1f033a38227ebc22303d13ef6092815a9f67102c2d74b6784561812450c10101c522562988704911f00f4872488d8e1e3f62443c05716cd20c62cf8830910b016c82642938cd60a4a43fc0451fd518363068fd690fb1c447d9487b81f242c243ac6f921051d4e2cf875290e71c4c7de487180a2432a2dcc59f0b7121a602d90d68a3b010428e486782f60d52432c71120c9216e0c08fec909b041c7f8436d8e260db22d7c59d0b5d04ce01f813283a701040e941d5808207520e8c04103a1103e021840e881b010c20644118086104205dc03d017502f601e80bc816f00f405b40b9807a02e205fc03d017d0566028815882af01440ab415580a2055209bc03f026d036602780d881bb013c06e40db809e036a0f9c05303e507d602981f483e3014c0f84139807e04e2209c0430825075e02081d6826b00fc09a442d80aa10b2217c055085d10ae02a842a8863015421847418e221d022ddc59f0b751eee44a87ba904b22544124849912a21323b0c8a10ec120ae450882a8fa722843e9480390d2200a3dac8690f691eae43487aa8ed721a43b5482190d2216a3e1c8690f851dde4348776901f21a4410480d90d2203a400c87f10011ece43f87b28f1b21fc3c6478190fe1e023fdc87f10191f6e3fd87da8fa31fec3e847bf8ff61efa3ccc7fb0f3120a642488288f2f21243cb485f90e6219242ec87310e1213e44388848f9b221c3e64827910e209a422c887109d1fbe3f78844900f1fbc40348478fde217a41ec7ef1079208e3f7882290231fbc40842e9908e0ba241fc84710b91f1642387c48f6f211c3db47ad908e1eb23a6c88f0e991ffe447883e8f8f223c3ff474b911a1d2a3d7c88d0f5d1ace43e86b28ec721ec359476190ea1aca30fc8670c3d0ba63e382e880e71d8c039475b8ec201ca3acc75b00e51d3e3ac807280371d3c00d474d8e9a006a3f5c7eb0ff622ac81950698e2241a21b4c71306d10dbe389836e86d71c4c1b547178e1e1c5a38fc70f0e3d1c76387871c9f6f1c3c7db45b18b3a16c22d9c59d0b653f5602e8fd4a21b015c886501f80b2407a843c057210d43862d290e0a1fb193c87e50a58476429214ec21d0539031608380c48b8301742e05049847e4122831c05920c5410e334904288030174200501584364052800c0472001405e1109016a00f011c8034fe3845a3f8a888c0a31fdd07ee02d81fa83fb016c0fe41ff80b607fa101c05b040510ee02e843a886b017421a443380ba10ca21cc05d0871080602d820083c701240f140cb808a032a063c045018d07262d481c8880f169c2034149808e05220a2c0470289050e023814281cb015c07245d18b4a17420afc05902bd057602c815c81c7015c07140df80ae037a070c05701c1032602280c8819b01140664147808e051a0adc05902b5052e023814a8b9f16942e745cd8b4a17322e5c5a50b95078602481e083d301240f441e5809207920f3c04903cd1076025841c8837012c20d44218096108220fc04b083d108e02584229f8b1c3c7e2510f80ae443a877c65121dd414e02d9052a027012c8094ddd84a6093c6ee474b8e96006a5b3c0df015602b431a4b2980e604cc3bf875a886f10dc15e82c31651)) (q (ReplayFast.packedGroup 6 0x391c2d689ab137e14c44ed4ffb811a022c7fd52c7843e07fa3ecc11f0fb14b160bb817b1bf60bfc7174fed8dc23fb2961c1071fc14b06178824506f54afe0bf8142a57b174489a85caa577195c13e52778d9e49da95cc64f099a0414254517b877a21941a3917b1149424e37b9032947f424c440435986b228fa84ac66921294ade32085d722594a3e28c849f0a2d291e326839f233129068a0873c8d47073c8b946a18d461884350435986b229243348a3a8e5f193c264869886b30d645238a490dea1cf4397864114811cbe4518751251e1cba43ac59f10e9153e363854b0a9e138c1c152b590ba411a81ed149207a411a959c2e10dfa1d822efc2130bbd4ac60bd815ca553077493f52a38ea21c6294dc54f08dd1cbe3978718a4f317943824a3385f616c2397c8a3072a1cbc5194dc18ca628f62b3873a8adf15bc7d64a398aca3eb250bc4090b5d21b6322834b039e49e2397c2eb0ea21cbc9479149142e08fc3e7c3d906f51cbe947839d2292285a1acd28f06b21b843718a41147a28cc522872f0f9e1d1c39287231492290c375865d0696179431c87071112437442e85af0b6219ec33c90470812102c0e582b3096e285c51c863309451f3e39787cf0ac21ce432a864d1486285c16b82c31e5d1f3e2b083590e5e1b8c51987390caa0e4c50b472f86b2291439392a90e5e0e1452086e314661b8451e834b10da28dc1d08a41142e073c322928f2536167418187cf0f921f4486e888b0b661c2427984e91b821d82436d2a905c621b43f388a514920edc93ed0330c2a0da2436c2e30e260d2c954859d251e1eee3e6884f10f20c14275870886b329141ac87471492290c2b092a30e760e144368a37073e0e845198a170f7649f2957c707255b213c437527d8cba1bac93e88a50e7949f694787cd241228d2436c65d0dd60edc819927d10d94a961618258a1eb0d2c87a486d914a213c453885d251e411c3838a17069621b2951c65d0c6e19549518a17148228dc1618233071217941db873f10d619ea823c63f208d4a8e32e86eb251e189c31b86550e52285c52082c30bca19ec437886b108a3ebc2d89033039e0ebc80e8a3290db0e8c51943678c320d9c43b47bb839e29021acc35914861cc632690d686b30d642b0873686b3413451c838521ae19543988a17254628dc3898233148a29042f2859d142e18f433a82d705863d04952867b10da1eec1ac847b04b54aae38184faa5531bbc51f52a7a3ba40ca952c65d14914a8e1248675148a0e7c51982d706960b0c1ab8f26a2e748241709172a543089c0f4529f88be108a94ec2e10ec14a6e1708a34a533117c20e52978e8e435a94ac65d076e4852949c4292086229c40c84b0a5230d1c1d890f121bf437c1f7528f948a1b3c520528d876e1d02945c23306d14a2632e92878dd61cf2935c65d0dd617949359032a50b11c420e5283879a3f1a896c8a7114a437442785b10e0e072c89646c18d820c72940d273114d49fe1758fcd063a06040a24849909221b2902d205114949f62f28a40a4f7179493cc5b124ea1c1a93bc5e50b5d49d64248882a34b43748d2527390ba19ea938d1030b6149be36c838f0e3149b681d873ca4d740ec33c526985fe0742933c129024e1b22256d25b0e9d129608a8136894312b431284a48927128424986348f4703e43d184bea4cb05fc0a2525388920bfc92981d124c71eb440252618b6e07ca92fc007017149760bd821f06b5496e3d781f10502037a24bc49708394966078803d00a2045492bc7590efe04d20a3c313028d49562328602a473193c91c479190221e42929c4f724a30fe420647c58eb61f1416445df80a601040dd85df03e61ebc3d2874f0bce074a927c40d100e1dba8dcc08b237149360aa801503e1492e35a86bf0a2d4926310862b0951491e32b9192a1731fc41f845df8082177c2ea90b8a48b049480f503f8c7640fa921c4450eb949067e89067247f18ec36c83950e3118ce312863304ed48f632a86e30e75123e247849d0c6948ee108804100a2059c83b5239845a468a284c16f022a148c0ac45038a061424364523788da12a291ac115026907160e281e4a467086c0fd52318a160512917c06f00d601c40e887ad0f0a1db4916c133001e02da915c121028918162e28604a45346ec09a5227822e04d2912c0a3018d488e3d68784a4430cb40dd81f4a43f025406d80b9217a1dca90ec3fb0835486e04a80dca433141c0a24795823206340ab878d0f29485e05080fd01c11cfe7d78fd30e7d485638992130fd3217c3f488a70e7d484e35686b1242340cc907cfc306d1483611181e4a07f40fc38b520b844a078a904c2e1067e0c0a903c1bb03ea16d4301507b809641ea86dc44d01f2436a902c84f0e0d480e3049032a4031d84440488d85ca22328ffc11902a947f60c091fb861e0d7a8fcc09d01b547de15383d8a3eb19ac11a87e2a3e711346d851f183020c8a8f7cda51a7216dc6db51ed89ea04d22fcc75b107e17e28f5c08d011e0d728f1c08723c547a60bd835ca3cf192436b8718a3cb47945d186df1855479636886d31729478e042835ca3c302341ae45c188a617028efc6f320aa448c8eec84f1149476e0dd81d0a3b309a40f151d7997a0c0469251d5853e040416a51d3872e0e2c1ca8b2ea2b30e048ac837c8e3b192438e51d18306) (ReplayFast.packedGroup 6 0x1adc20484f70a324b3a9a1cca302de342a609c5dd18252e3e2db8b8e982f058c08a815497fb16949a18c1708162ff49aec5d517f14d0e2f285d717ee102c60d533fa67e367c2238db0a1d34d0c8748d24a6b70c048ed53598d2617f29abc17302d632e29aac049008a09f29a9c56b02894d461f48d86a69f03c49a6c097016d35166a28d5907d635026a2c3e907da3512906c5a924193fae7f5841c82ef05dc08f8144a6971d1c39a4d199a3232bc17d8ca49a330bf417f8d18a15b195485686b726654d2667e8d0107ce33ea9a3c5a5045a478430153458936031a8f8c35723e20d729a1c213041a344a9a0c0430082346a99fc44f0896366285bc1bb216d4cf607880f918e54cee3ae87590ed248b63bf922ca6732a4c2eb8a90a66f143c24f8420a66b00fc0218cb2a6671cd42ba873aa663009403a80c6a65f0c4c6fd532d83024cae114835ca653013c64353278142037a992d01103fd4c8e9298db6a5d319dc9744d299a52353c1048d3c9a53085c1068d28a643115c975531fa4a636c2989ccb50a46327a985d2531b854bf6043808506bd4b96046808f06bd49ae31c926aa4a7169492952db82ca05ac66a8065197142b685683a306ad435e2cb858d0e6542b635b8655215a435a92ac179037142b62c190ac983b05fc0a54c178b4a308c60b85d5183946e65f48be50bae2f8a86ac15721aa14f2856c3a30b4e1adc32a91b919fa4b6c3a3904d2056108497292f51a2a25446ae80430cea16942d4826d04560b3434a8c670c0607f492a8d61262603c421e8d2b1ac61314029820702e642b2972c6b725b61d1c82685a70caa40ac21091b90c5216942d48d690d321a6c97284cf04ce0b4416684351ff607f46af8c410b6e34aa96dd1b925b54b760908148a5b716942fe8d6924a74b6c97c92fca3730e8c32a925323724b7498592e58c521adc3a386990e66161497f52dda4a64b743a392e515954b768dc83a325b94c6e803807712914b7698592daa373494c6e192531a1e05c41d186550e8e4b7498d91b904da49728dcc06519b218c41248279237231e2032c17700c946e60788047263a33cc803812100ee46e48228281012602a405b8c9b0eca066c3b880d8a63b03c404b8195016e1d9e3b381b6a63716a498e52dd9a1e16a498d92dd263b0794111925ca637169452d8a5914ae29841f683e30cb6415431c9280a4a7169492987470bf9494e92985a50c0608ac4a8525388be11642318465011e02341d192f50c5216942d48655049217f43a3869f205609b4166814b03fa36846938c7b1b7636ac6d98cbf1a7e084423f81bb24a54c662208758a027116c80953178b4a08b4301808d06bd37ee2d48dfaa5cb1adc32a92e50e654c567e987c8a62735846ae847f18cd4c4601680c6a61f339466f82ff19414c362d68d04a6170d2c966530982ca055a983c18906bd4c1602a805119a14c0e1f68d46a60300b40a152ff9b8636ec3818d6ca4ab18a42d286990d3e0b4492a52fd8b4a4bee56885d715914be62ee85e5158d4bde1f68d4aa5eb16a4979c22703c94bc61138278a5df368427b8dbaa027169c20f8fed202514162d38505083d4bb641f875aa5d716942d38434a5d30a1c3e252e7916e22ec04852e58c52169c34c869b1b86099c69385ad1b42125624a845b08394b8e1968cc2a5c318bc36192df8aa625260238948a5bb349465e82ff1ad14b6e2d292d995962b5c2ea8ad2a5af06040a552cf8b4a4b3c55952d580e6201c20952cf9562175455752cd8b4a296c52c85d514ad4b160908552984f169460c8c270baa308292ecd6907da353a7fdcd150b5a357271fc189012208a411282789c431ebc3a74dfb844a07924dfccfd19ee0bfc65149519a2235b41f68d52929304843afc0a320891726046808b0c01144628391d08a1b062c2a945038cba1bac819406180a2018470443158ebe14f2030c06100a6389492e8e2f193a015471f89bf0b920c5493385c51c8e0c9471085031c861c0c4a892c505fe050c6fd450380a6389464e80551c7e26fc2e4831524ce407a18ac0551c7e014c71289bf0b8a391c2e48061062a327435d925d064a38bc71085111c86140c2868e3b129237ea4dfc0531c4a015471f92cd03fe00cc7fd815a8a2326fc3818e3b12a2144417f8dfaa59b015471f808f011610d401a815a80cb047c0a1406180a6389402a8e3f00c24b340bd817d1ff638bc72185c50e06391a030c31505ea13940048061259a05040328dfb106a1dfc09b52cda59a0c5437280531c4a015471f8c9d259d019618a84e500c201940be85431c854b4e08f815aa59b0c54047808d0dca4b324dfc7030b5a276a4dac3fb083d26ae4018838862b014c71280551c7e405c72392d31c860c54046808f08a6056c71d811f1bf613dc4da870306ba38ba18ad2d31c86015471f80531c4a405c723815f137e00d408f8dfb25aa107c71d84f7136a26ac38185ad1c5e0c5471052d580a6389492e8e2f0e0626d427b841f1c754b4e02a8e3f02fa4b4622b854892930bfc2d68948937f014c71280551c7e32744df817d08ae4b3e0ad803524ce172421a52cd80a6389496681ff0066056a966c0531c4a015471f8c9d0b92499c0ad49bf937e015471f8c9d00a638942e492cba4ce057a964c79d0efe04ca4dfce4300a6389402a8e3f0b8238ec7ef90171c42))) (q (q (ReplayFast.packedGroup 6 0x5192a33c651047e09daa32c5e5262b481428152818cba18e428185e525010e361c381cf071a4c5487a54638cba0e4c161923c96af193432a8b56a8c30e4c15a82312215199e1c5823522024244847437f83de0dfc2eb8666a8bf0e2c38c88911fa60edc37b908f0c2a4502a2ec23b0ca218d2a2dc45908655166818919ea7f71b742f29432a55f19ac06b93fb20654a2e957867aa4df191436e85e5286649d48d05141a28240ca8ced26f212246721c6c2e3071a4a2a609c5e5182550ce1a186f10e0d481e1039206a6bf14b49af51578c76455aa12c16b284926ae22489aaa76b05949da537d80aa4df28bdc6eb22f540860b5902090db1b7443650db82e6436a201c05d08051fae37b87eaa1bf0e1c86f53f3810a48aa9e8c4512865458636b9160a7170e249c541578232055a9d7c6eb27e5063608c818ca73303c49d75373813a4e6294dc16527a14a4e3119372a4b3059492c461b8cd24a4a1b3c61b06cd152e2a5929aa427184c90951838dfa460aa26c2e52899424e32e9092a85b1144a16542982da50a2302c16d0c09127624d849ca73703bc9cd40bb81e602ea9cac44b27294e260b49388a7f311c49fc535b840e4d6a96dc17325b54c760b2931c8ebf01143af4d73867a35caa2bc16b0269487e074921ea4c308349305269842249a2891c6ed22455156113943a892f118c24b45bf88b216faa02c39f280948c60c19230a8a708b498353c984424f228edc20723b549de31c9276a6c7188c9b141478302051a43ac66510e9486e074921aa3b3088c8ec50e58de643923a9c6f30ea521c60b188708b731bcc2dc4869843a21a242dc04710b52136114884c946f0d6451b54078e8e501a9c8c0a1272151460bf922a80c3013c03049b588a626d2a27c0fd264d141622e85048adf194c2b74fd588aa3f5280ac04920291fae1e287eb205d513611983c506d1512e1c382bd21bd455e8ab9092a8330bbca0c5449868e1c1a87ac6d321e9434e0b790d2a1bf0ecc86f8872a32f0b348cb519987464662a23c6090c224842853c229214d511633985cea887088c0f0544188c61a541158606a87f113407d874ea87b04240665263889616b40638fe108ea09242099263286d10e622a8438a877117c301543980a205a43ae5437841a16b40dd81d2a86b040c84151ed822e05bc8f65433843250c60ba875ca85f194434e542d82ea1c0c2a1400d808620043ae800d081950ae08393f4a8530bfc09c5427a17a4f92a12c4f92041508e084849b244950863b58842a83f065c9bc541d8c4218b413b4fdb84563f6aa0dc0b1015e18d22dfc5bf08694f5e08493d6a8330bb401c5417806e078a919c1c1246550560c78038a827111c279847d135726ac2065411872a0d2c880912922454a461c49290a81f0a5c0808886a2c3155c8b0448788d2121aa06c4550869502e0bf81b8a813145428986e5200d501e326902aa80b40743718fcaa807228c7e091768f334a0c3cc88ab1fb9127624e80a3210a02929f8d3f1094550062d3841ea7f74fec0d553ff81fe420a094c1291f7a154a9fed19f25064fee3cb88a8824705fc0a2922b0246154a9fcc031006a13840c98552a7ef04149fac0a31fc14fce3668a40a7e3195c7f084a0a7df19bc2e548318852175c418523582c648d29f6d077107215029f5d0bd21814fa612481e6a7cf12049f2c09501d202e29f1c08b010e06e29f0c48f018d4f7e021844720ed1e560ca87948ecf03c404b876701714f7622b8090a73702749cd418d812e00f407c8165032a01443a7879303194f6e22a8432a7b30bd41ab53d78932031a9ead0770f4206da9a2c10926894f4e08180e0a7a306540db427f8342063213ac2750c4e09fa9e7c57b0d3d4f362a68516a79700b47f049ab935614f29e4c5c503fd4b2696481b6a78f06241ae53c5893e031a9e1c189278311942a453bf820a031a9dec0f508fe02e2860c0970171055e0b281952182055a9ddc22d01214ee60c49008a76f115c21953b5822a40829d9c0a101fa031a9d8c2271fe94ebe85e87c7275b120c2068013017121fe051887ea433048490c53ab80aa490a9d4c01f004e0242916d0bd24594e9e24180b8a74b08b430153a3861e446a9d0c16b244d4e7e1879000814b02940538634a73b117c20f539b895e036a9ccc1a1050e03629cbc1a123f1495e01f9256a72b0fe42db842ca463048491853938ad61b8439b539181fa3f829c7c045020a0242439c387076621ca9c6c6cd0e314e2e1db82330e7d48f637b83bd067e42a481943ff874648f2151c3ff08410a5e14b82a30c694e2629181568c0b045c17f81328177094405d425f81160234302425784ae184412f538788be181a861c1b7218614f29c2c03703c94706020816900a211448e0538382ca04640ca90c102a94e0608b816f09ea434e09a90d30a7904a6094815aa433060c90c537f840e06ec0ea537d901a41dc002842aa04306dc8108134a27b114c89e4fdb821e3f6a9bdc043089241da9bcc09d01b14dde37181e49ae74dac1f18d72a6eb09dc13e8107018d4dce31885a926c6031c043810703ca09da9b8c52319b14dbe1f48caaa6db03c405f536b87d20f7c6ad5369815241123afd3310ebd4d8e31893629a33346468a8d59060232aa9b3c0eb19294d967d78740a6c709f4906827aa6c319dc684535f8d86) (ReplayFast.packedGroup 6 0x2e82795cbdd0e8e2f6a44ac6d111292cae3688b2a9c5b135c8bf4de78cbe1c925cec40b24ed1efe2f287be96c300b40a24b3788da15fc25148958dde225242acde708fa37923dfc63f0b62215442287bf10de0964424c6150cf51f6e3de825a8d5f18fc0e785e517fe16c435790f28e4b12e433c43678cbe179431c840b097249dc4248678826329d409881db0fb60e943ed8357068e04c433a87490da2076c1b3872516c24a4459b8b63070e38b4a4d84ef1e952d865a38b8b24de2f523edc6f1068e04c433a87490da2076c3718367070a1f6c38982e525222d8426b85310e12220c7e08f5910ed2e261ea8f528feb17fc99543679b822a249488b4d29022d8a098ca750fea2e243ed8249173a0e1453083670fce423c09884d715892e763ed87f506ae2e2433a874903b645cc11d85610caa1b445ce81cb04ee0acc1d88a61159e0e1c7954b9d8de21c4c3688bff173a0e1c87a90711e961f44273888b0e1145ce1d8835717120f4c7a28e5f870e29823fac6751cc21d223edc1db151113f629884fc86cf0ec41c387f507de0b1ca2582e30da21f6a098c3b1070e1fd41f782c71cbe1bc4a2582e30e261b4430c83670d6645cc3ea88830fa204c272fd44b070e0b8c36883b10fea45dc1f787e7058e1f6e3e687d7109e43d4098c3050262397a3e5c38705c60d2c1da86d10de21fd41f88195066e1f543ed8fc10f96222c84783050e1213ac1b347f58de20e1c171834b0e261fd43f987bb1f823d6630c908e8f771b443dd4e5f8de251242ef90ec9cbb3d6472e8e5ea5230b0c948549d8092011413a54818da2102ca39927524ed38b62ce871305ca38b2999c4770cf949ee1c48a2ea3cb00c401a8192a3031bbc8c044c7898e107a7afc40b16a537a67af847f1bd13ff63278ffca2a74bf47fc50719aae45ca7ebc08b010a0b527d5cbb703ba412c84640c9820e03220edc1db0e8e2b827b1c64b10bd3d6672f84f509f23d6272ece5b09e6397279bc18124553cce11f82eb073a0e02796c39d22a53b4e32f90708e1b0d1c5da41db83b62b8456d870d1cc315841ff4bff8c7249ea386cbff1da6158427292dd16420d5c8f28acf0c722b7c2f2870d05662aac32f867b10de213ca398a748e1b0e8411f8655209209ec0e58325242e3fdc2fe8f630b62398486e84f511121c32769c3a1047e19541c086bb26653a2e05280c697ff15845ff4e2d8de24804a3947d3866e1f4c4404c5195be1bc453a4bff874208fc32a873b17931aec3e74bb7a6ea028c13e4b538c72179493b8b41909219ea0edc1db15c12c3608380cc87fb188431584a283b715840ed437d87fa10820edcb0d03b617fca5082d726560acc2728b4116a62edc6228c51178a0d1c5e482eb06fa1b8c14f8dc1163e2ffc2058f2d063e38b4a2881211da6056c0cd8e8a979331142ff8ba120fe0e4c0e78fd71e112ede0ed94a10bfe13945db82eb0dc6063c93f814504460d7418f4bb785662d0459082b317920fbc3fb90dd29392d4e0ed94a105ae090c1c086bb0e7618947d54b4196c62da45b58b410db618e42f294731112217433d865f16a5076e2b08bb72942076a796c2eb0842108c01b808d011e078c1ae831c9e570d1ca3983ef0eaa222a0edc4e51e561b8ca408dc10e7600dc01780330c6e1084065927f03b63cb456d82c3159e2b7c54d85e508163cd479b8ddf0c0e12042318f329e5b2d8c5b48b6b169a1b6c2f2840b0b5e4374444949e9e57139496e8a3117923cac1618ada9e573cb472a84f50af63caa5dbc56129422edc17586e31f973f2c1c054a1873e2edaa4fcb6316d22daca398b40a93b18fc5678adf14c217948d046618cc219eaa4dc34b28e60b8444187cb06092ede56d8a31159e2b7c5db8a60a9330ff420d4ed594c20e4c5184bc9872629825d1c089011a06e25c0cadf158a2cae37785310e112c8e5c08b2b16d12c865c48ba3067e2f22586ced5075e2c3411f837b0d762c8c32a9332961b3b5457083af09ca0df48f28357164215842bd8b0ca92f023c2a4549582124fd276aced51645524e25b84a0a91717fc7b0c10b03713c9611582dc97030b0c15a8b809dab15ec1cf872b16420d5c27291e507422c365c4948b09ca160c58686ef0a621c247b08ed5111217fc86e814b1e4a13e472e4f25a4ee2b3a621c5dd1885173633981f903924a842e640b18162028c2544e5f9ec2397c27b8f5a976f49bc53a4b0d961a0eec5db4ed59e4a0f9476a4b8986960d1c5c4519584f64ecc8ca4b2b857a2caaa48c6730dfd523e15590870561523601880e096432f241dd8b20a9172f141dd8b1ea91318fc12d548786ba0c825e5c10105b92c8e59183bb1795521605180caa907411c828886a8cff179431c90dd0f7a217493b825b08fe19fa8d2c5e50d9e18e494085030566229c8d28276a9030baca40437d8dc64b04175915306fa5206a4081211f9a482c18f548185d649fc0f1808b044a051418f547f8ca21a7a360c6b50d81453e11e914ea8fb090c80e547b857a4a02a3cc6f71f5e3f4c8198615211d51de236864f21192ebe37586f7175d51d632086d50b6151ce2f29448868b22ac3aa88a50fae0d141f88165066d51263789448a8e311b481b546f80920204023807f06ba0c6aa36d1f1063926be2d289af208951ae31c85e521ba217493b847d0cf151a694086eb07ce)) (q (ReplayFast.packedGroup 6 0xf1437882e5068e51e43599211295e1fc444084d70fae0fc41f78e89066e0cd40b2820901ee14e427380510ac22e241d18c052a064264455850312321f12a81c79516b9301694882330fd619a46024e6b8da23a2427384eb2a060c3c7354b89878a0d841ab8b88a20b441437195078c9a4a5a882c3570c9a1b441c287472a0a0f141b0834728f23d5444083d3289219c41669104aa0b0d841d255038da20d1c74484e71ec92e4628190330cd22e42a80c6f1296d53fe07d875896f319ac5bc54b785ca0f14a5b54fd84760ab258ccc3527f62c62573cb5f27f62b9a135c26104d618d25bcc66916f150fe33d8679287e1c12a5ec66f0b9d4fee1e694bc8fa71bc41a182e10fa5460e58a9183186549d65ce927527f546be1a191aea9f708fc16a54f98aa24232a59c6d12965049e093815ea9ef194434d47d38fa62caaa5ed183105e52f2a7ac7cd060553ce337852689fb1b4427e54f18c761c5aa77c229203149fe1758323024249fa1b7c3c505ca154c0c5836f0e8153b68798502a9d708cc3f5471f9f821d4438f8368a9d3485ca1a84a8a9cf19748ab4f6388d23d8a88ac6d122290dbe7e1836ea9cb16942fe8dc2a77f028c9df5211878e19ac11a921085ef179431c86eb0da2229c45290f321ba213c2d882f70e0d43ce2f2859d0dd61c4436888a7114a437442790f310f1538e316827aa9c3194413c5203a4061c5a93ecfaf1fa649f2a6fc6690e791d4e2eb8752a9bb194413d51458bae46822dec6630b79227e1c882330c92227a293c6ef0a62135c417884f0a4e451444a54db8722479aa6cc63910bd535e07f80e0a9ab1adc80a831ca9a7155c83254d19ee63ddc3818f4e814f032ca4280a70aa5533ea1e8b0d0d3d53361e19188a9974e2c3dc487d86961bac43e54c58c965312a64c827112e4192a63c049008e0c8aa62c66908d24852a61c64928bd45b6833916ca9830f048e251ad856a46b2a5fce6b1f4a13dc7c95195847619441669194a97b22944324a3d8ca61b8c1cf8a3ca97719a481954b99f5e46da359c7110d6552dea23945ea53b135c94e86b18e263f043584ea59df23a940ca8ec0a96b197431d9140a967179493b84f30e0952c63388ffe90fb0e4c43e5213876e1bac388834b05c60e1c90987bb295f1f9ca5746b3a4261acc43c9099295f229493e52138c32484a836c67120d952b67b98f6d09ee398aa55c649072e4502a2ec67128b9512e0c8818f20894a764418b2aa4031eec44b437786ee18d2358c6b110ed45b61cb916c9dcf38dc74b819b1dcd464e22d8422a31b0e848ae518ba3163a22357c34b0d5d462e44086f12539460638982e50de2480474451738caa42b48c94661857a198287ac45d084543161a5944a8d5f0e4c3574e898de2462a5a6c19b1d1104c656f8131169a29d41c586d707623b7611c90c50e3513f626b84fc9c6b1c0c76e4b8189ae46025a6ca8922e638d433884e5048646345a684c90c9e157c2368b371ffa12a42d39085273a50ac34e4b4da94e04c436b918d21ea2d3444b884f170146368b98e350ce2139432882cd231a13242af846d1ffe50bc25185a7273945fe264864f0abe48da71aca8922e604c436b8e3522fe1324327855f08da12a405a90f5146e1f6c518517fa2fe529e1a38a74a2ff04c436b8e3521ea2d3444e8755146e28c48b68a749c6b52ac59094ab22e646342af81311c6a4214a38866f14c22b1456a8acf0dde504271ad18d0abe45cc32884c908da12a406080c301be43f409886d7146e2b1450a917f1556529c29880d70af638d2a55d18d22e6157c87e8f2d1e66240451b8ac5155651dc26b85310cda19bc56a8831159d529e4808b81158a2aaca3b888109ae14c4377866f1056149c2148ad4a31b45cc0988651231a2c848c6949b294e225c4278b2b158952a62ab8a9aa94f3edc54d518d847e3ccc1ce8bb703961b5c54d8acf0aae191c8aa90d923191f6e3249149056a08c43ed8898969b45247db8b4ca94b1c1427985aea9470ec486252ab9f66102c955488d87160ec444654a1856609ea8b6c3b922d9527e33883d8a9370e5453052c98a7214ec9ea526f868e51241f785d305661a72263c4a9098e12aa358c6190d620da28c2d20907de072c1598278a2ff28541df8a36a2e704c438a8748890f102c24350f5872e28c2306d091229108e61c586d70c1a08e4308938c8c1b0e2c36b83470de20b9484782390fce4e34427860d09ce1c22812d02506a51ed63da87a0a1e71c142749276a18b0e2c36b8238a17f016c02e85d0a0e307c43da878e8f2b0d1c37882e50762076c59583f107de0cdc1638156847322743aa88911fa6225c42787d7068e1bc417281db211e2cac1f88709066e08e429d8794911b1bc44464f59868e2caa5b8cb71056a2cca7a9c0f70f893cae1df82909c4342fc25f45bb8cb6177437685ba85cf0cdc19c82e700a638840f94d65a18a06da5e2c11702652e8608b816b25912da62ee86ed0e0d04c60988ade963f11cc23894190072077418e436d876608d41b647cb8c8a16ba098c1310ac22b820edc3b122ed04c60ed81311e562da45d08ae10e8e0e1c171834b0e262f141ab9185076235943f391770f962c7a6b2c6d10f9a213c3dd83050e1213d46b24b6983b604c47958ae10e8e0ffc5b48bc5068e43c43f3884f165630ea5d0cba50e8e) (ReplayFast.packedGroup 6 0x76c1d483d51e89076e9b99407288e000c30681db0da629820edd3730caa40ac12494070006183472f8357068e0ec4172836114c22b6c862833503b6062c83c8aab153615fc25c83d51ea10cd61a386f10fce3f4c3e687d7109e1fc41818305066a51241f883ef02d60b1c2ef460da6e6000ca2686670c1a1b34570460d800628c43068ae08ccf4dcca26947b0cea0924001888d068e0ec417286f111f623fc57086cd253a423c3ea87f311060cdc19a83f107de51240b2820901ee11443e28667159d51ee9b9944d00062b6c57086cd211e220ca398acea89b15aca0383ff288f000c56d9291146150ce1c48a30a6e7000c11c8ab898a7193c62944dd8a2a137420e52b7822a495a847c38b211d183630690f0a53b1b347448883211f3f043a8908f0c221c628a2c645228949ee36294d4a37b0e2c93d51a1878251ea8c1c0ed26e5460637a94baa2ef1b6c8de45bd8de616f2896c6d729a53ece36d8fb2a19719148d044ad80a612b281cc6d5256d3b76367912c9da7021c3034e6b8caa3eb26dcc16b24ad365626484a909424924235939d0e5d314e264869e987b11742a44c33896e12a25abc53109ae1b442728b5697df2b0c2ab8a8e96af2cac44188771ad636e40c4949706b51f4e0a987d296ab1b8c865482d811a20b2598c4f31cc920b604284d28e3f1794567423987621b444168edd0e3e000c098823907620d1c1b0864d0ac21ccc371835707aa3d52416c00316ae22323cac63d1da51c7e0018ae08c33000c56d42398006186411c888d0aaa0ec436882e50f2a1c7c001861915c11e560018619047222342aa86d118a6528c38d42398c321d2411c83b10da2000c1b083d5187a365426b853123011c7e38d871f11221f543f988831fa61e5230cc00302620ec41a386d10de20b945aa86190ac220b47e086b122ee13540c58fc9186630ec605836717dd20b6368882d11062cc48c14b5782622d561c3838916a922361c58ae084730ec41a386d105ca0e2c11c888d0e3e3d947ba88831cd60d5a5aaca3110762982598d47318751866368929c8b730b341564003800640e21b7d0d90e2d0476166942e80072294451884f1f8204748788003068e2cac51240038006228c7e090f1023a16e42b28a228007228c7e090f1023a000c3678a26800716e40018b310e76189417286f1078a22943eb8347066e228c7e090f1023a213c7448b5505ca1c4c26d836f0c3221e428f8a2496ab2d54a398b56966322943eb83c505ca1bc41a38335066e228c7e090f1023a16e419d88ab0eaa213c3e686cb0dc21b8ca248e89166211441068169288d2e5e32687470e710476a19811d0d9e1b44557411d8b7239844528347023a213c59592130b72195400185610e722e5c3a39473173104762dc8e61114a213c744944908a20b9437883c50fae0d1c19b943311561d544518fc1289a45dc1f886b3023a065428f90d4a89b0e1c5295447870e0dac1f783f10d660c1408e80f724ad51161c38302a86716e432a8003147116e6a19838b0b7150cea1986cf159950ce452884f1d121f5c1e282e50de20d1c19b8713159a167443c851f15854bce1fd841c982330440a98b0aa52f174ca2252798cba19e2901c63d16953d8e3348f629fff16943398ffe90af175c42b51998c8e19045484a178d3a128c2e98a16a20b220c44087511f5e480a86ac16921a90cee02980510675252e37285130a2e10644a5502f8a2e146c2a2841c980b07049794b9382a6380a5c8c7130cd608d442f4b898dc61cda5a8d27715d21024296851295d31b3c93c49df909e52ba4a5c1410121215e36786430b6120ee32a9198868b11443ae42c9868e0cda001c385078a0b9437894af109e215c3eb85b92422000c6028aa90cd21fac8198237114622ac7e0875522ee0d1c1f783f1068a0cdc19a80f70232065416447c38ce20ab22dcc6f10d9a52da001c3c5068e0e14a3c87f107de0fc407b82e50de252bc3eb833702ca0cd400183a3220a252c4278857242216e44518fc122ee40bc08c8195046e0b2616481b68e17177443a45b98a0640cc3348b50800720ec4a580030da60e141e282e50de252bc3eb921106c22e4445188ab1f821d548bb902f031608bc1a383f1066e0cd40ca81eb13bd0b26104879b0f421e243d787c303e60b242ee85b927121c2a4efc56509b6154c315847307aa523c574483ba20a277ca23883a96d30d1c1f8494b8c9a000c36592969077277c00186d30d9e2e4a001cb89070a1bc41e282e50d6652bc42787d72422277ca199105068e51e47449449066e0cd43f88451041a014428f816907de0fc407b894b074614f418a883b00062da448c494b878a0b94a198347070a51e43f883ef07e203dc37894af0fae0cd44278e89066e05a4359851f00a2512410684512422277c29e83151076000c4a58b698f6e2da40f95433a80e2e2488289df2866511e1d18a22a867277c5295105870a3016a269099115640e25c4c3850de20f1417286b3295e213c3eb87cd13be0d0ca1983050e120cdc08a84510a3e434a4efc385078a1bc417283610da22e241a394790d6652bc42587f111021f5c1f883ef1d120cdc0b280f70a7213a41d582e50de20f14a5787d7066e014419a8209288e4844a80824913be1d3c3e287af0cba2da43f5823703e5277e02085b313bd2e2688286d1070a)))) (q (q (q (ReplayFast.packedGroup 6 0x1b2c45388a521ba209c42787cb11ae265c2eb9123112a1c324cbcbfb186a193c264855f08da14c426b90bb0945235e20591151c5a30d242bc5d728911f2e3e588570d6a0a4c1ac88a529e618343718bb490af1ad41498359114a53cc337884f0c1a1b8c37286cb10ae51242e985cb136a2fb4327855f166e1cba42bc6b505260d6445294f3114e437419a860d0e223eac2ce86e308ea190c205917703962edc5af824b181110de306829306b23eac37188d710ae0e743a483d9086e0b5c79883cb079e2bea42bc8a70c1a0a4c1ac8fab0dc61b94365866b10ba43744cb86390bca308c33d82b70b620cf41598ae703960c6c13a8f33047e215a46bc8a5109e2dfc2f2889516f91f2e30688d30dc60a4c1ac86eb1f561ad45e78bd30cd2537c29884d710622294a798bd6866b1b8c14983590c1a0cd423a8a1314e64fec5f743359f560a4c1ac87cb0c1a234c3718997066a2bf45d493fb17a51f2e5a99288866b183414983590dc6235c19a8b0517564fec5f643358aaa0a4c1ac84c90c9e3eac32282490c1a1bac37186cb0d721adc236943f20da128c5bc84090e7a229c86e83350f9619bc2eb8b191781265e58e8a6f27f630e246bc60d05260d6437188d7073a2b9a46bc2930dc61aec35b946f22b2235c1ec83790ce23ff44cb8af71695235e7968ae68c1b234c14983590dd63eac36586bb0d6e19045d88c1f0aae309445388a316a643743a8910122920e14306917b0a6213cc2d981cb14fa456481b8abf08da2af446b945d144940de55f8bb7143d18365378a630d7651bc8ac88c314ca286c3068f2c984b30443a04c1f8d963eac14986eb0c824624608c3c3077a27fa5d8c6410dd6175c84488a7114a228c86e884f0ea252948aa4af78ca21c1246bc6eb146e235c46c866b23420f04a558abf144a19bca3b8f2c91a70a4c3758fab15ee234c88088911f5e4a32585c00314e52bde1c588d38526000c8b6435985260d6400186e514d10d661ac944690ff195c2514857a7e621fa1acc6e50dc60d645859037114a1f5c4278bb10dca1b8c58583c305261bac7d586cb0d6a51cc1a39449184a448c2e98c1f21c207ac608833886b30a4c3758fab0d9619041ac94a323120ef457b43598dca281c3728fab052640dc451875122020e141e188a721ba1554365835908ea233c469914928d211bc5118ab31e5a19445db87050cde072c42b8ab0a06f451c14943598dca0f0c546855505261bac3a088a5109e1ae47e4818b08da3eac14991010dd61b9436586b7229251a454e8a231566517481b83590cde4abc55883e92245528e14986eb1f561b2c32094cca8f71bac94491dd15d1511e3728a7aa2db1b8c5394af78dca2bda3a1c3c10e8541be1de88649ec740c43a14c078aee154a125c81508d2092c7b1461d8c3a092a575c1072449224e8b68ab48527301c5428adf052651ec3728ab50aae51ec7d5915511223ebc508908b15810a4e54b86b928f62b7c7d5889311461d448aa85551f92062c35d9101070a41ac3659149114e4374a23864f0d6e11b4836864105ea0d6447588ef158228b483783c10992284437a947101864fc4553866f0812035c9578ad30b6616bc1f581b5036617647e782929127511c32786b708da41b4a3d8adf11260f041e18aea976f08fc5db4c07a8f60e2c7d58adf076e44044488faf1127224c8348c06976f1944799839d176d525e30186a0a0fb229c83e52078f6e481aa0ec651283a1a7a3f4c7110cd211a43f4548f8f561f7aa23d44715be2b5ca3d8ac1154e410c4518751225a2a5c3658fab0c72197437a8a41154e410c451875122aa525c2148ad30d7228442aa88a90f2e3f240c58397145a3ffc52283cf01ae523c0d7549794222a9c82188a5105e1bd426b852b291f054c538547b8dc62b72a26c65d0e85511e3728ab4a2db155c54b4fab9f562b2a848d16d22910db61c5836d21224e32902c6711ff93eae7d586e5155d3eae9028ace8e0b0de47d5468d8d1a18d22dec05500a616f22ddc64f20d914e637685bb0f8a178429c8704a87f157c7e453bba9823f0c1b645bb8b7617740f887af287d2d4e45388a521ba213c9dd4b3f8c7217945a94ae795ce2cfa902cabb14164fec5364c238dd648149444b538cf62d4c43784f3109e2ba260acc151846175c60d52ed90963ebc8c0424b849612322fbd2ed0bed4eee37594b2a6e7067c722534f857a1e5294ec3c31f6246da93ac463277549361a586d30e0d43361618794a18b40c489650b79f5e5302847c21d038e0a540fd4fd387862a227e7c207216d3d963c687b324993d4604a80d89e8b09b4a154e5f80a641da6b7c45d0096015c08090a69ad73cfc72b84f71e712f6e1d08e6a974b05fc8034b578f0604da3e9c64f09921a723e8ca6116ae1f4c1c286d106ae076c54483a10fa24824445ca31039e2b3a3e8c2e10da20d1c37887c90fa2222c74481311ade35ac3b084e70ac23d925abc3470de204c45628a6105c22b843878b568fa71f4c0988357068e3d3c5d2839515c12e963e9949b17491f4e3e98a608fcf07bc56a47d38fce04c40ed85610e7219345ed8fcf075e28543e98ac497b72f6c93a8bd48fcf1f9c54d46a387261a8a3f3c13120811f561ec901c8ccf53d444b460da93e51da19ac4a92856285a172d0cd269d076e1a383b100060d8430683571cbe) (ReplayFast.packedGroup 6 0x30b41c28c2a92db4d1c6e18747147124de4b689f103de24da627cdc3184f313c56d4a39947208946fd83130d861adc61393c70a31309e8eb8a391bf60c4c6138fe91b424bbc65f84f90ae236fa8ebc5a9147208940f190ad268e1d246e14c4389ee2ae25cacd870d8a1adc19191d7197a13dc5ca4a3995b6313c62193470262349436186b7157228e43a490ad0e56222c28d830f14c128e6621813115721d243118a38a94b0c3c96b51619b8636842d68d26988b45846874c43a68e370c6d08d270b5a310c62254a38296446c2b4931096e730840f78bb295db2dcc1dd8aeca90f11948094fab845a3eaa809c22b15ed2d9634b901296c716945b28b62a90716a4849547798de12046cc54698c5e188c2d38feb09521072a23c34b21bd1f4e31485a7011e08a43e9841ca8771694116943aa8434a3c20e4c2b8b4a04c4615512998d635dc23f8d7c985730646108c2b22524402977d2ef197d4fce63c8cd9263a33ca894d12922454f7662f8cfb04a233da9d8ccc11902066c66e41fd844207f29b4ccdf19c6094462e536199ee33f417d8d00a61b4c341f48d690d2635b29a4c08100fa0b52986cd870d26362a95ec089010e2bda957cd411a2a094463352ab88121462954c6290c461a6c2cb869ca51b0124318862304f6077c0848090a517126420e4d139a2616b469951378c4618a434d869d0d86169c35b81310fa644da943c50b215549ce2e986230c521a6c34e86c30b4a169c35b87d3099e162c2c88131083a144c8c44b6596d6175c5b251378b16164489b8c18a41f1b0c2d386b720fe4b940c481810a32473e28b91978ad210728c4cc210bae30aa8b6d0f7220145869868cf6989718c43118279059a0b448294b6d9896073c5b6513185fe34821b7c36f0b5d447e07e80909f5b188c2b58fad0d861adc187857b0a2d445663c90f3a7220ab2876cd271ada0bfc65f50e58442414a86cc5a5217702240438600a16f1b5432d903ca07f196c36a903e989f169462750ab88ba5002627cc430bca17546274c438b4a310c6244d538cee354a84bcd452691099e2d482672127088c0f1508f81fe06e2844cd0f26c233ea827c62f0d86188c2d386b708b61174254851708410b966828c6f19d603c40b582e4a06f003ca2b501f824a4da27f4c131184d3eae2318af6899b158c83c846d0c9e128c25584cd27e93d7e370911e9ddf2b7c56785d715a93996313862d0d3538a623090aa989b19249c64c3b87324b9a61cd0b7110110de334928687bb1b3431d865d0dd610dc61c83db07ba4a2a61cc4370d9a18ec32e86eb0a064c5445383e724e510de31d86cd086e4e3261bc049276130d6a108558983f115c80f80350865302e1189096933f1bdc1de90ec933b267c4ce803889c341140de86c909c2136c954803897f7031c066865101492fb619681f497b301749ee4bd78caa1cea3f4c3c90fd12f3e439875728c12f0641b8542976f0f1c5d4c66b0d492dfe1ab8f5496fb0e7ca3e4b798caa0e8411f91cf0e752d7e1cc8a40848f037c8958246967f1f34a574b378dea40ca58cc6ab0e312c162ce94d895fb18fca414afb8b3a1904827910095ef16943014ae7a25a43648bb47e38daa517a352c7e30d4a1aac90746a5a0661a943f143c5878a424a4cbc63b0e3125ae0de923303f6087c18e48ff844e078a46bc2f1048a0e0a469c21f23e1226e747819b1c6121d6714819b1d0d215e05180388a770e7429d4831911a2a223e5c1bd0092011c1904753837a0204024804700fe521a29dc1bd05d6531c29d47259c3612bc77746658cca20c2386c23f073a3fa2382ce2f1d1a066c76b46ef80a63f3a372c5d710e918360ca83f08a771bbc79941bd837a1b921acc65f06b10c4633792bc852719448cb41bd862206f41498ac50c1a225226cc64f09920c66236855f09450c46372831909b214ec7d581bd05260c4429c8c0a8ddf1c1479646e58dca06f455c46e39e7216b478344d985263eac0de85d715aa06f41498fab0bca1ad42e984d90b9619bc56d44d985263eac2f281bd09b22b6a2e3c6ef226113662e9866f0d6a4384236864f0b8e423c3e94319837a1b8c57043118aae11a47d5840b08ea19040de82930dca45541b385391132225c86e8815104e3ecc8bb9115091a121c2e981cb01ea1c9418889b50e190c467d5917700820a4c7d985ed0bd606f4098840b05ea1b2c7b6831106323d7473292ab06a2136447f8b288e4b0e2c1cb8a3115122edc56d470d8d6a30ec9f78c368c1b22044158b8114ea054c50a453b837a2a6a1f0c40b0dd619742f292771ebe212c86e8faf111240cc1f087068a7314c4205912d11364582293c6410dd619742f2843722aa440459f83dd28d110de32e86eb1132225c448885d109e3ebc33d870707c2140a1acc5e50e490cd60018baa837b1834469829306b23eac37186cb0d6a0cd429c81bd0e1a229421b86730a4e30e4452884f28e62ed20dec3350c1a234c14983591f561b8c0de853997b251ec2988bd2837b0cd430682931f561b8c365870d114a10dc42781bd10ae51cc62641bd85021c34452884f114e217442c860d06b20a4c7d586e30d9629bc4b58967178218e432e85e528f643cc61190470ea6439433d853b037a0b1c29c4335866a1c3630682930dd61d0437183c3077a2bea19ac3350c1a0a4c1ac8fab0dc6)) (q (ReplayFast.packedGroup 6 0x9241608d4715fe366407a8c6f162a03bc6484b1581424b0a57fc5a52882367c2eb85e51b421a5c5de4af587d203ac0788d77192231bc576c0a1018927c611586930c0124de9978dfb19660bd40b581329207520c12480b69117100c6cb47e784160cb40f845b981d603dc64443d3a6d635cc6ac43b98bae175456b437b83363202158cc27055f06540cb8c7e83db0abc1bd81ed0cb62e0c60741ed87a60ebc314863107722bb415885b9055e29d40f686c507761f9c4818af507060cfc80f8cc9066634aa2dcc6290c62015c02d82b0877329d41dc83d2855f29d41e983b9055e2bb41e942af86f60f4c1d786290c6216941578fdf0556520c16687490b710abe53a83d3075e0abc79687e6855f07b436286b706420c741bd83d3075e18a4318888b00b62e0c1578b6b07060eaa445c1ed0d8a1adc190831d06f60f4c1d786290c620aac1588057126d1f9e1dd83b115fd0dee8568a7507a627c41bd87e7073e0eec57f47e7911629d21bdca7507a60ebc0f686310d8a16a41bd8bd5168e0ee45ba8b1503ce1f9c5c54b158c5218c436286b724f60c74a4182aa93e30f4c4b6c3b114e924de5b590e7075514663498b4087a729d41e989f11706146413381ed0d8a1adc6b68d3f16420cb419087d919b516e62d285fd189d0f4e4f8851905660f4c1c285b903da2d94524896d1ab60fbc1b987f319ca1d443a481ed04ce34540988693059a35a45b18937162a29847e28b6c962b099c0f686c50b4a1adc19081410fb23d846648cfd032a2b7c58d85d716292e0e2d285a9043a07fa591cb2319f92d962dc8b6516ea076c5c14b6587a61d2428c89f107a60b341d549f193e22f445b283d50a3227c45e88b6506e607b431786c3210a301c2ba895097a30f4c2e98bd10c52188c5ee8748988703fca054c27998606846414c0f97a207b4314862316421d246b48bdd8d3a49cc267913697a318a4311869b189d2dae02385a90b4e02a4090803896cb18a431882ab0cb6364a5adc6d90e3127c62dc8a4887a70f4c4b6c34715bd0f4e28c888b073e07b431486231ab62dac5ee896d07a635a434d869904ce2d947fd8bd503b631221e9cb6b12da0e7c32d83d303da18a431889f119160ab434a90131ac211646af84af17a2076c60749f1853e27c24b6c39f07a642b40f686290c6216a44b68d6911fe196c3498b5a97bb07b45b98c271ad12dce2d285fc96d70e7c8568b4703b62daa4f8c6290c461adc4a890d70d3d222e85681ed0b52079c4f88d15111629825add0f3255d222e856888a9683436479249f1867e298232dc5a50b5208840ff45198cb607b46ac8b210d8a35642d286b7063a0c7c7ef85188cb7196c4f890ad1da927c6a4d8ae08f9f331c66c85b719a1196e48086c513e216e4318865b07021f3c38a88308f9f1b1431885b913e2196c1c085a50d6e07b418e8fdf0c522d045ba8bdd215a520c1ea82aa8cb7196c3e78b41a86642b444647cf8d8a18c45a087cf16e92d060f686c50f961adc18f8121208a02a42d2831d1fbe18a431882ad290642b45704b23a5c633e232dc1ed0d8a1f2c35b831f0242411405489490b4a0c747ef81cb0c5218c41cb8a49159e28c4156864105260acc56d8c270cb62d04a3a45198fb214623f3c33f039e34522dcc5a50b520a0410185b907b234c22dcc5a50fcd1466666832d1a5d07b69a386290b4e07b428c8c4f0e5e16e43e9c08d083914660f6851923d6500228cc35716464d1c0f6804b0d86169c8f187490a321f4c1ae808d00ee10742b4894a96472dcc0f689bb268e18a431890ad06ae310c3a381310fea309c6928d4f16460ab49c88c7904a23eb45ad4c438c46169c35b902b209a1082616cadf185729d40ed8a8898432e546d14b7b96f6341a60ccc1908a2113c6d64c19a3e636da5d9c445088636da24ac5a709292e566d885b71a6d2dee67c85b71a1d2dce5b98225278d2dce112932f03da1b0c2d386b706ba02348e794009473346c9bf8d3293e3169456a49bb8b4a16a496341ed83da25b62d28eee926f16948c48c188b7318a431185b88a33062431486232656146434d45b9a6561a6a0f6ca39268e18a43118dc303da062499585198b221a720f6c51923c207b228cca39268e08a46a785191b0e0fac9548d0e8a334d1c10f8d3d0452353c1128d251b3e36dc6e186290c6216942dc8519294a32f427b8b5b16e6094488a8b7a8a331b0c35b85190a260c3c39583ac8b7318a43119347147208a434e82251b6e370c6cf86c30c621adc13c85b90a32144c9d1802d268916e61c293470b72529465e45b9a15a0cf427b8c2b185907b69a38d9f1b6e11240218a390cea16942d481ff1a7a014c4b689f104922e542dc8937070a07b41aa91fb05ea0c3465e8d2502de13dc7e789bb01ce02420f6c0530892010c9a3833d0b4a05840c2818102f6343c65e8cd909ee30646108bb3185a2dcc0f683331ea645b249bc5a50b5207fc9a38d3d0b7224dc0c08c43197924de7f483548b7318a431885a500ae16e449b4fe98c4618c49aa862901220b4ca17928d04ed2e564b693470d8618c436286230d6e14640c091fb06aa361c1898831120209f44a4838093e325b49a386290c5e18c4362862313e2011c0c091fb1b0e20c41bd8381120242324f8d3470b52078c4b68db71b86367c19e86c30d6e32f428c84f7172a) (ReplayFast.packedGroup 6 0x2dc04a8b29a86a324258ac29f2255259696493ec865f0344124832e9207061483f432f8452043c16e86971b410b9667582e501a200643bf85930b1a366c8f68d9c85cb33ac08b80190efe34140b593d90265034600c87a7007e26ec69980530a120cbc6a38209120634140b583e51b1e259414082871922513c58a8903137634cc1978d470412014c068803f18de14641724b15865e351c4dd8d33007e014c00c87a70a1208244818d0502d60f946c78965050e3244140911692cb36644b280d10eba1dd431786230f8a0fac12485191b4235dc63793911922507c675948506e6128c39583aa9473120405f49039ff20cbc6a389bb1a6600643d38509217a041407f87dd98de324428c8763812a02da28cc5a9049209449058d1a865f2db428c8c910ec631bc04a80190f4e26ec699850900a6034485e803f02d6240c68d82070eba1e7c0db819f1b1e0cbc0cb8ccf224e33aa3b1c519192208a400c87a7137634cc284805301a200fc2d491d9020e346c103876304da3d1416a8ceb050202747fc8d0502d6065c3ae877501b11d8e2d491d91a3608a44dd8d3300321e9c3bf812f0d8a1adc6bb832306024d6c12492c3014633ac08b813302c6219c667451980321e9c4dd8d330a121dfc02b87631a36202c682816b0a320114050904502262bb46bb878b860204ca28cc03f137634cc00c87a70a121d8c68d820701a2014c4058d0502d642f4637851904920b949b694770a9a367228ccd1b040e040411482d523aa0a046c7851906661f74667476380ae08a400c90bd0b5201246fd81e323b20bd41248c6f245a4d340b18ceb203e333a284cd990b5203ec07780f51a8e32446378aed23b22c546bb8d1b04924d6a068c43d147100664dd803f1a66014c5948ccf02c61d8c5a3875900322dd46cc4019803234cc5948ccf02c61d8c01f8053168e1d6407381150a120a04073878b08c211546cd8d97271203440718c90803334cc5948ccf02c61d8c01f8053168e1d640738b75003236625bac0fb01f2351c5b6cd05101708a48b5401996522d1c6678d330f62202c284846108aa118c6cd8d971b3e148c93085b7003210ba284cd331652333c0b18763007e014c3c58b470eb2045435e86c50b4a1adc2bc8d9b0806365c28493890666363c1978d4701ee166a5a3c5a5168d2d9621a8d96911710f435e86c50b4a1adc6cd8443111528e62d28a3886ab08a414f835523aa0f448958f3296532ca43ee8d46965305ec6998053007e18a431885a50b4e0acc1048b29055a056c0168b3d16ca022407f8103086a34146cc8d9702d64c625b2c17b0c6218a41598b29055a056c01680e0967b039c0704b299652039c07980ed18de4c9c6484b299a6608245948d3300a600fc2d28b3d0eb22d1e21e8b65274a367a59ec17b02d606e46824b2982f6021c1ae4a39a74a4cfa4b2c5a50cea19dc2fe8d9e8fbb05ec99547db81f206da3b1c209041a351c3f38d9e8b5715f42c08d9b1b321134a7f432f865e3244080829f225633ac0ca859b9ff23412197c19b1a0a160c6d0432980a608343ac41ef99662e0c69986c50b4a1adc19e81f1164207bc68d832105fe2962125c10b04960cb45a3424b86521f9c6cf8da10e06092a194cda106520cbc6cf81f10416014c2cd93411a360cf436285a50d6e2efc5dd85d9077216ac34b82d11b322cf40e78353170e1f7c18e9077070a03d43ed8747178d166e194832f0ec6367c68d81bb021607c4140820b05aa09243ee82f50b1e259436185a50d6e2efc4b185b70122365c22b859b0a26052a3eec353291e07422cdcd1b067a1b1435b859a8ec7346c19e86c50d6e05fc2cdccb306420bfc5c3432f821607c4140822b1b421a4c16d432983e20a0410580530b52088c8ec920d18de0bd41a987df1b4200f408582db0d261a5c6cc933f01ea41da0f8cda103e205c40ba8d05049716546cd41f18652092c197820b00a616a428c948323b20924637803d0eb21d3c85e87af03e2004405b451980a6346c9a081bb2241092e125832d0fb2333a197c5a5087a2db46d043278bae367a125cb291a0a0cf459087dd065e0c9c6598d1b05fe06ec0b69335041607ac0298c550b360ca41a38da116ea1d643ae874f00e63f3c3d3881f0f5e20f41248a3903e614643228d9f0b6e17542d58d9725d6115422b8d991b36150c86d93ed098a135c09884f504961d8a5bac5a5087a2db65b289f11b3d2d9621e844516c74bac6cb4b29867a2c843ee832d199e042c92a4b218d8a1adc133831f24191f76659816d266a082c0f580531a3606ec17f81f10f621ebc3d387dd14720d4c19487e70e9e17ac6cf4af5822a2ca23f3c5a526b23682194c0e71642346c0dd8b1b1a8e2bd41948d050f5e1f9c5a3d255199d2c6e07b80fb16352bfe2cb8da086531e9457f87dd1642346c033820b15ea34141948c9101d231bc5a392c3005a2d8c1a982f505fe4afc6594b63865a459c6674b47849209b48ed82fb1aed0ca657a8d050f4a2c8468d81bb01ce0ca41249269281632ca194c0570f4a2bfc3ee8b211a36019c10586310d8a2d046c7832907b60d4c6bb82f505fe32cc5b5838307492d0614f88a095ff2bfc590cb211a8e03b407983e7192231bc6bb827127212c862d4826723b235dc63783e901ea2c6e6828da10b2e366257fc1eb068e0d2c68d8a3923b6))) (q (q (ReplayFast.packedGroup 6 0xab23eec10528151d7e32086d520ad196e2d285c08bb3370c6a98db28b57012c36185a7011a022c03b8085030e500420e894b0d861adc20c851702fe4ea40a1459b8b0636fa2cbc5a708b64a2a1b7c6d50c820dba286c1791f7914262d380a3093e45c49e2449d80b2049428e432f8d861adc2c185770afa145ca00807b209e14740928cda85cb1b0c35b857d27990a0e36185a70d6e117ca10939c802b02240dc400b801632cc24e8ceb02420b946488283002a18bc311857d0af2491468284a3199e066c3af832e893b005423bc6c30c5e1432197cc6f05ca324414180151b3a15e49908d9928ee365c257921e85cb005402b800b19662dac8424283802a1b0c0058cb30c5e4b1400a86c30c5e154c6cd80150d6e1b0c289800b196605dc667832f028a00646cb85230302357417292651a0a0a0c445816900a203446488aad11aa03ac4b2432f9b36005435b86c30a26002c6598177199e05a46ce862f0c463664251832f1a0a0a0c07c8477024203443af8c91036e31bca3b94270f3911de00a9084865f0054317800b024632ca193c057230d0a2613c83ac8507002c6598195033633ac0688c908497169499c41ef96c23f820ebc2f500c9074634885fc81a3015c5b540198b4a169ca0640158aea3682005c00b0032357409782150422351c5908d1a8017002c6cc80191aba05b400a8ccf022a074463781d702661e0c06887ab0939075e00c8d5d0b520bd417f82fd1a3635dc13881e683a30054667811500a2002c6cc80191aba05b4097803f18aa18a431185a901ea034409982f505fe0bf468d8b21064a4bd40f38d471a66367c99f869d049242b41968677111e2ee43e28bc308ee0a241418afa81a301446cc80191aba05b401f85a50b4e1e0c83b843d08822d9200ac00b1b3200646ae816d025e00fc36285a50d6e016406881d70fbe1e0c125832f1922013c3ac87a70a12346c19082ff0c0a04cc6758113002a07440ea851d18de09446a38a5903de0d4c3f383268a3b16a42d3804510ad14260058d99049600fc06880191aba05b41978c91009e1d6485e81d70f06016409786290c62188c2d485a700922c846a3850905ea04cc089800f022e00e467580a318de02dc12488ff202a367c34e8d33055a19dc1438a428a1300640978b211a8e013c6ae816d007e16a419292f503ce34cc6cf824925d10cbe0058d990496075c3c180d100b200646ae816d007e16a42848d470a3a346c024901f19d6045c09982f505fa0c9497a81e71aee34cc6cf824904e20ca463790bd065d14760eb87830a12351c0058d990496034402c80191aba05b401f82ff0c0a04cc6758009002a407c3ac80450f4e31bc12881d08a13016400c8d5d02da04bc5908d1b05fe18140998ceb0226166c80f424b803235740b680e701f603bc07a80f91a8e32446378d0504960284699829b01bd075e0058d990f56075c24ec0fb01de14246a38c911a660f9610e81f18536414a0ebc03f0016366406880191aba05b483b80531a6600646ae81d7064a346c17f88b883af04bc36285a50d6e3f7c19040d1887a11045b1400b803204bc36286b700160c845908d471aba0fb457f8d04801700646ae800b1a0a4c0c0058d0501a233ac08b80191aba05b40f881330f061eac0978b211a360f940eb8c9087cb16942d483e31b42363c34b8869053e0b5c699824923b5075e0058d0501a233ac0f880eb032e2e82005c0191aba05b4005824b170634ca005c3e51a3603446758117003235740b681f102661e0c3b58d47001631bc128832e80170434314800b287a12747f0400b9a8e0f9468d80d119d6045c00c8d5d02da07c409987830f561dfc17285a50492075c8ed92691a66002c52c851d0cb6367a28ec0191aba05b401f85d916361d621f2c0d119d6045c00c8d5d02da07c409987830ed604bc2d48b2103ce351c124832f18de09c41f38d76865f025c07980b683e3034467580191aba0b940b6812f007e16942d485a705fe0bf468d8d771642079497a81e704e2351c0478d9f049231bc079934d0ed24eac5b240d18032357409781f11a0a0cbc17a82ff1a362c8497a859701a10cbe00c812f0d8a1adc1f28321065e357428e81ef1495147668d8c6f0c62188c6a3827904a228621f2d435192200640978b211a8e07c46828d5d05ca14641f28cce8a33043492a43e5809e00646ae816d007e0454099877f0b550cbe0f88d05021a006409786c50d6e0cbc1909111063d0cbe0f88d05025e1b0c35b94231b3a146c52984f50b26366a0f8c1f101d62ca20f8c0191aba05b401f85a50b520fa41f183ed1b4235dc6c78d470d2e099c7a288691a3631bc69982ff037607c414082d7049248bc37742e58b4a081410c82151b3e351c34a84630c01034631486231b3e1a6c9294019803242f4068832f1a8e240c68280f70fba05ac17287a70efe0f941f58d8f1aee0dcc28c93f5222209248568d1b07520bd428e801502651466172832f1a8e240c68283eb1aee0f946c7837301ee05ac00c877f217a18c43118c6f0a3202dc916800f05ea24dc13c83a48fbb042408187dc92072bfc068432f85ca00643bf812f0d8a16a435b832f18de011405191d91e8a346c6bb83230602240c682816b0266044c08a904500b2333a2cdc07f02b50cbe068810f065e03c42cd432f81a20b9400c90bd065e) (ReplayFast.packedGroup 6 0x113c65182e518be03d449b87af02da05bc67e8d6f1a151ebe0f88cf707ca33e40dd80531a1e084c020804b0b4e1d6485e877f13ca337486087af244d27961f28cf90202015c054901f198612b41998b151a0524de17281f10c5218c431190890d3a4f7413c8a2a8f5f13943b2c47508410b966518057009618a431185a90b4e03f4050803902260b940b6816f19fa342c22e90ab1ade10742728cfb21121a743b242e580ae169c2d4804b014200e40898ca31a12343c0f88cf7042624dc07d8cfb07ca33e40dd944f05020a7c3c589e502661df43d7926105c9279617a89bf0452219a3c5cd0319ee0f9467c81bb0226028407e8ca30d861b14661812d06663d1492d8d010efa1e2a49bd3b31a1e07c467b821300823424227893720ee20e43ae881f00ae169c2d4804b014200e40898ca308ea127c4f290ab09ca495a4f2cd0d1946113c36185a50d6e342c28b84f5098a304c2a1493780aa0b920f8cd0f00ae012c314862f0c4616942d485a7126e342422781f119fa08645218aa319462c8442b816d19f6422434e84a901f6028401c81131476342c85584e524ae27941dc89d2947733f4687870314752a8e5218d0d03e233f468789371a1218bc31185a9250e342c3818a3b23b2317c2548481152d290e68781f119fa086449b8d09089e16a42d385051a1605d43818a3b16424764a41850f18be092421089b501ea11d46838055111d28ee314862321121a7456b41f19a1e24dc68485a9044a37ec99781e305ea0c346518a3b1a1605bc52181f11517127c9d941f1807e092422786310c46317c13d80f5245a0ca40f88cf89487342c6518d0f0c5218bc36186230b521adc686851710ae13d425492cf23b250ba51dc057009618bc31185a708ba14140c4841d223e12a249bc05700961b0c2d3845b092a040ca00841d126e08946fd80910312252a49bc5a50b82341c222859718be00f422d940109ca16a467e89370492520c0f3901519f60bd467c80f304a6340418b8ca302da04e43bf8328926f33f410c85a50b82341c22280550b4e116c20e84750b2e317c49b928719462c840b68cfb12cb03cc44749378b4e116c20e9401092a1b0c35b851701a241e22d5c0150b56344205ed2871946169c20e84752802139462f804b126e1e0c3b587ab017e02f4079801119f649a46b78cfc926f328c02b86310c46169491a9429198633f4975817d1c7e40245bd8a28920708b480c48d58b2e116c28088c718be33ec07985a7083a11d4a0084e5250e3eac6518cfd02da02fc3b4878102720bd497a89be918f16a412488ff27b91d9623a8d091a1e113c2d280fb098a207c3c0813502c205b40488cfd25d6087c5bd8ad08b57002c2bb8c9d0b56423a2f1c453232e26d229fc6290c4616943b285fc81bb1a6498540158016005406e800b0b02178c2d285c10a7e160c445c6230c521a643b2d0130d3d178e2d285c10c52188c22f836f24a6160c34c453f8bfa494c1b7cdb1095e36a2197c8c711e2000c46140dd8b4a17042d38d07095e342422d84950b2e500420e8c5f09ca11d401e80e927ca1da43c0883701ba4a1c68584430fb2330c291943902d22af4102853f0bc62bdc68740dd89ca18bc36186b71946145c91a8cc3248a154a00ac00b002a0374172c65b1a0d037600585a50b4e037422d841d0cb613243b28aa315420ee46d440dd801616942e08aa10b4e002c06e845f083a4e74172832f0ac616aa197c00b08be169430088cb0b4e10742e9862f20f64e3c95c94690aaa0dba172c0cf0c5218c411582211a9234d415682871475037632d8da90b4a0cba00ac00b0b4a005417280dd0b0236c4197caa3065e2a823f3c163256d1de63db877881bb117c06e80e901da1f9c2cb850118c91f9e2d3845f083a033c639849f0b56232c9c7822b04421f9c6a582871a6d03762d3845f083a033c44588d501ba025448140dd819e235444585a708be107423a80dd0ee642f405c89038eca1f9e2d3845f083a18a43188c73093e232c2d58a3b0fce4e3a46ac45f2025222e22f828121ca222c69b82872026352a280c5a50a01222e2d3845f083a1d962648b728d2b110ca1842e58b4a169c684845b092a165ca00841d18be11d401e809501d202e43b487650ee2037414082e521ca33e41438cfb0a031a545b342e58f0213940278d0f088a0b946859287194648d466192b119fa05b410c875c85cb111402786c30d6e14b49e8851719fa4cbc67b821328721f646614015896e0b9400a800b1a1a10942d38aa10a02174c22f8feb06df0dbc55445018b4a2a8c55086290c46343c5bd85d5154a2e0c34e401585ca002c00a859b0c5e1b0c2848c06802b002c25b85770c5e188c2d384a90b56005420e44c19b6a148c66b447789ae1402172c441001611dc17284c090af1b0c2d386b70842107422e851685cb155431784b70016188c2d285a715422a8c17284a9083a2a2c22f848118f20cbe2eb8aa685cb155431786c30aa6041431488cb0016252491282e505062a7c19785830e5e148c99142e580160b9485544c181de013c2d285a719ba215c24e8cc315422a8c46589490a3a328c089816311161174855841d09ca11d491a92570f0608142ed880f1a1e130433a86009117328c2aa86c30d6e145c68584f51539215e0778c5f012a120471080b888ef155423b47e78442)) (q (ReplayFast.packedGroup 6 0x4b6c463830f265e09f46c08d2104aa28a2032c283027a31d42ea8a431b6e369402a801501e200f42d3800b08b6107423a86c30d6e500428b804b00b61ffc64b810301a20f946788d4d012e085c05c89f10ed201943d4894a8fff03c401e85a50b524f943b481ff0f53081410f88c72755175632d800a850704f4005862f0c46169c254841d08be0a0c2ea8db71b6a2d9463a45d5802a0a0c00585a70c4604f431784a9083a114c22f843d011e1084272885702e61ea429e8835107242f43ff880f11aa203c07c85d5152600f42408da700aa41dc10c82131ace4cbc6914a938b5231c402a8b63157917562d28a931522175426248d5802a03e400585a70c4618bc254841d08be10f421084e50b4a36f463c88d515262a4405f855b216e13123d4c0150506002c2d38623027a18bc254841d08a6117c21e808f011a215c3d487d903e11ea6311862f09521ea410c821310f62ac46b38b658902092c54b4ab18b4a16a499781ff21d121ee630932f18cd1ea655885a910f600f43d48b63a65e079418b8c6707d231aa558d2d3260921ee0b980f90c5e1b0c3ac90bd0aa6034443d8da718e24f9c649487b8a463ef462d8cd727ce31fa141c00b0b4e188c09e862f09521074229845f087a10842728857002a36b46398db11b4605cc01e80f100aa0a0c0eb8314850708641098d61265e347a0ebc5230fb2334a09ec01500161b0c36285a90d6e165c09e80f901ee18046d78dad1a9602848ec80c51a3e35f40eb8517196e0c8c27a830114a504f600a800b0b2e1b0c2d286b70506306409e88570a2e11d4a0089b500f621ec6db8dbd1b6236a465e84f515622d8c0f88429093a12fc679881f0f024e825b1c4f521a64e04089851d19e521ee00586c30d6e04f428b9401002a165c141862f10f6154a556caad156210a454e487b81124fd431486c50c4616a435b92530d3a47647a282cd06464b941ec83d285cb065c172413d827a0a0c0058597002a4214915849d12921394998847510f52d862d285e50bba273243dc05d00b6169447088df11b247bc61081f10bae175443d46918b4a33c466f8cc10082084c02883150a461704676413d8016165c1418c1900961b0c2d485a70d6e02340458077010a0584a00841d1296139428b813d08ea446c98d81e5007202845b08cf30d22326a5b0cc19002a494c33a8b610d22325464b8c8b0e0621ea5b0ccf119de047c43d4b47889a12fc857853c9653357c1f68d4896374bdc6b042838016117c141862f0d862bdc96f4aff832e4e6a57bc07915ed2af63d48c7918ea31840b98213062902ee0ca80ba954703dc0788c6493e328ec4f84a43976636942288da8947705cc0b28cd493e341dc3ac87a1217a06dc05c8c5b032a31724f2c7a9260a326c64b8c8518ae31fc649845102e6084c07889bf8a460c524b2c19b224e336249bc05500a634d246acdb1090231e2260c4c11b4d231e0b987af82e2358a3d4c041007a3182348c04f002a002c2d281970d2206dc140879b0f421dc42e087a920ee010468f939b1a391ea6102905321d11a460cb8d65283d180607c93668b5716942d4875921d20f4c4348d44895b31f465a8cb705cb12bc3d142d5807e010465241f19b6e4dc46d4416d8b4a2fdc5fc85e517e1047e6788cf30e06339205eca6b000629f200ac0150b0616aa05dc11921a900562d5801500161b0c2d386b7190602ec22f939d017a05b4a1d811f092a235428b416d8b4a27c208fc00b0b56005464180bd0176117c57b8cfd19f6085468480fb194605b401f85a7273a139422f841d00ae012c31786230b5208841138cf919ee26fc029811f1a16141425480a10072044c09b878320ee4bac807411f80a633ec07d8ca3007e14b42268283118e3f3a05ec5a70176117c20e939d00ae012c31786230b524a1c2878d0b017a3424254844d01fa028401c811f027a04fc661907b25ea05a4102822d044208ac67b8cfd19f233ec020832d037603ec25640bd8b4e02ec9438d0b08be107423a85a50b2e1a442e08fe30a02317c3008d0719fa33ec463820500aa110c0ba89648177015c05d845b020602f40f894ef250e342c2d285c1017a0f945bd8d0f19fa1c0c56941f183e202ec05e86971a1e116ca0084950d861b1435b85171ade26fc19092cc817b116ca0081030b2e12540f88cf70d861adc9ee82d5017a145a16ac49503af18bc36180d10aa502ee68781f119ee084c0208057009616942d48d09089e0b949438d0b05aa33ec8448a3b01f602ec3d494391986047c82280a127ba4b1c67c81d723b502ee07d80d119ba1da440f80bb0f5e343205dc5a70a1e4cdc2108c5f08ea025c05d47af898a11d424093b318bd0b5668482d501ea317c050908685ab07c467b83e519f206ec08082e5250e342c6878d09089e084c0208057009616a42d382d518be028401c811f198605a4256832d265a33f216accf900a64a1c6858d0f1a12113c67b82130082169c49b90770eb620e43db82d519fa1ebc21084e528591ebe05a8cf91a1e084c31786230952143c4da817716f6488466142d59a1e113c67b821319f2014c02089370eb61edc05a81bb0c6208a480c84531a0e2dec93087af050247f495d82d4926f4a1c685817502d233f466182292032114c5bd87af083205da3d7c5a50b4e10842878d0d09022a4a172cd0f1a12) (q (ReplayFast.packedGroup 6 0x4ecc063802d098600fc3d4831519da148c0ad8cc0898705cc65a8ca118fa12bc57f87750ef620dc3ae88230a7a150c0208999098614843808bfe82f7075c00a8173001612540bd8cb7007e0c520b6c00b092a005430093b3267900060058065092a00542f180650016125460c811f0506175400081d7002a05cc19e816d0eca10c4348875900e642f441190c10bbe32d4676850f1e6d177e24a87cf0a1e4cbc0c094010ebe48ac044808f098a12bc66f8c810cea19dc67182dd07ca0b6c1248ce10502177a3e7ccb719421314257867718fa42c46544765801612542d39337093e32dc65a84af276631f20b6c0650016125460c811f050617540eb801502e6169c01f875900e642f43bf8823000a1a4424f842109ca0c5485a817b098a19d42ee816c8d2315d463d4005823e005400580b9001e515c09984e505ea4b94a00400183ae00540b9833d0016125402585a7000a1394a00842100f6127c99e84310eb201cc85e8823097e368c63990c119de02e49f28001192a148c80f8cd2886300fc020803d10f631620ebc9bb126d001600a817300161254218869102f612fc40f88370a8600142ba8daa800b1fec9d58005085a175c4d38569130905ee00a8173001612546d180550a46334c0bd8fbd19de1ea40eb8cb68d23002c24a80150bc7039c300933d01424f12218c1730a7a20cc40485e301f203dc3008da31a9610c41f28b948bc714f441c8b4726fa368a141c00b0b4a170400a800b00ca12546d880f902e630642d38da900aa0a0c63c803d0eb242f42f194010842022423a80b927ca024c0708c9a8bc700540b9800b00ca12541418c791b6203e460c8da900aa00f43ac877f023e13942878315197a07c4a2b85db82f6044c0ad42839b52015400a800b00ca12546d880f902e630642d39337093e32f4210803f09ca178a08fc00b00ca125460c80150b4e231c2ed811f050636dc6d88c7901f24cdc24f8cbd0842107401f84e508a636a402a85e3862a1d640f8877f093a4e846794283801601942ed811f002a231c24a8c190b4e178c272850f0506358c6b08c67195603e424f803f083a114c6af8055062a1d64291877f19924e8424e8ce48507002c03284950bc6143c14185db023e00544638c190eca1a423d4c11724ad1a46032800b0a1e139424a80150d2203e43008569276631ca141c6290c46169401f82d519722c84381869d05051d962f1800b00ca176c08f8555002a169402787650e06276c4f685690ad626444fc86430daa07b41f190588ecb31d45458c968d23019400a800b0eb201cc3bf883d285a32e463a93a10a1233c22f1c00b0f9e01922edc6310c4616942d482050bb6085c10c8213041a350468a8d2b03c6099c99245db840a16942d48d69041607fc69e411f802a03c401e88c70016019424a8c190b4a16a408f8db71b6235a42ed84e50a1e1ea465e83e324ba0d2c6c9813910d21e0c72f8d3c8bb735a400a80f1007a002c2d39401084226d4044808f08ea36a402a8695111e207c92e8249098a19d416e411f8016019424a85e31ac2358c00a80f1007a231c60c87651abe01549d5881f0d22143c3d48cab0bb6153408f46918b4e50042108089011e11d444784c504920b0c33a82dd1a81178e00a80f1007a231c0058065092a30642d386910bc632e42878421136a11d46d293ab0ed21ffa2f1c01501e200f400585a70e06178c3e784e50a1e42d402a8cb48f9f169c2af84208ebf32dc9158cee8d230054078803d118e002c0328495183216942d387650d221c0c3d484210ada2b4c5658add03da0fa41f1875e8f53139447790b48d231a446d247658b4e178a348c219002a03c401e800b0b5201549d587590ed21dfc34884e528ae04e4a14800f05ea34849f480b68d2300f43ac877f0b52169ca008421011e11d405c888f001e092409981e32261176e08b8097007a169c02a93ab24ae1da4272876501710a0e4f483b913ad04f61f68c6680cb0a0c03285a50bfa002c22d85a709921072032c5a700160a0c22d841d0996005403281730b4e002c141845b083a11d436186b72802145c09e85a50b52176c551869103fe08144f888d50f9e17045219305152603443d447cf8506002c22d86b70d2216942d481ff01161b0ca0092d30a2d1a462ed800b0506116c2d3841d027a27c46948015027a2a8c03281730b4e002c141845b083a11d436186b72802145c272804b0b4a16a401e87d90b82290c49b8759111e42f412480b927ca024c04b8691208a04fc09081e726d11a462d4807900ae078c4f245db80ca04f42d28b831562016402e88e111be23643e781f10a46176c3488c7095632e0c005828308b650042d3841d027a012c55889f10d232e0c00a806502e6169c005828308b6107423a86c30d6e500428b84e5027a169401e80f10fb2170452189370eb2223c85e824901724f94a41809713ca03443488cf291ab23546a74ab18d8616a410290e912960792549c03d111e1d7412482510ed240548608cde93e331e446ac4c924a51ea601e875d111e1da4124825127ca405464240658506002c22d80650a02353400a800b07da50ec6b140658d861adc005828308b6500428b85a7083a11d409e8c75002a03c43ff90bd0baa00f46db8065148647bc69c87a906511ffe05c93e5012e325c0688cf08f5331d431886230b4a) (ReplayFast.packedGroup 6 0x50ec34e925319790a0e00a8005001600049438ca9050632f47d583ed19550a0e0058001250e141442b82d51956132c14142d5800a002c000928719520fb400a4283800a002c00092871952165c62c845d009618c431185a50312402465385b7050631f402b8e291c7e0894652825114510a0e0058001250e11740c4804b2012329c2db8c590a0a0014654885708ea18a431885a5019e4f9414382ad0ed224c43d9809124c208940dd8ca4800b002c0008505250e215c22e804b0c5e188c00284a9021e14041418cbd0baa32d416a8219041a32ac9dc8ca685ab0054141800b00024a1c16a8cab02e2001462c80f1007a1174311850510ae18bc2548501197a043c23a93ab0ed20f8c9f290c1196231f458a8ca085ab0054002800b00024a1c1418c5901e200f422e86230a0a215c31784a90a0232f40878475009635bc8538c7d00b2013402e93e5193e32d43b4816524850a0e005800108ba188c282928710ae18bc00284a90a02005436286b7050603c40758c7918ae35bc590832118ce318417f84c925990a0e00580012156139414187690f0200540b5813905ea4834311800b0002141494388570c5e001425490ab0b22151c83f90ec8507002c00285a505aa0a0c17285c118e10b9616a8283002a002c00086230a0a4a1c42b862f000a12a423a90ab09ca01bc9f280010016169417285c1286a33b2172d32119250b56005800108ba188c282928710ae18bc00284a90a0211d485584e5002a31e403793e519e60abea1a8c9a8507015400a816b007e188c00580010a0a4a1c42b862f000a12a408784752156139422e804b088a0a0c3f3875924ae1dfc007813901720bd462d920d00b23184853942918cd0a0e311800b0002141494388570c5e0014254810f08ba012c10c8213041a0a0c63393b918c50a0e005800108ba188c282928710ae18bc00284a90a0211d400a93e526da0924a4190e907ca3212037c0f1274201968dd90c0800b00147a2800b0b2e0004282928710ae11d485584e5002a019407c8daf196e33bc9d087870fde1562032c0051e8a002c2cb80010a0a4a1c42b8475002a019465b8ca1242e31f40cb82830ef61dc4411879b036e01bc25f865b095e32d2141c0150016000494385a515fe170465a4065800a3d140058001250e012c36186c500ca015c050904522ea04b2032c0051e8a041c2d491d90016165c00090ab09ca117400a804b00ca429c14182af05aa33042d491d90016000494381070096117485380051e8a4c3c2cb8cef0d8a1adc19085a502fa4bac048822b043a33846768cf3095e2e3a16ac117032e4082157c01502d6002c00090ab09ca11746458c81192a321410892eb1926015422087a88507002c00090ab09ca00540a682ae80cb00540b5800b000242ac272805900ba0a0c03282af822a4084157837a80cb002c0008505250e215c23a801519a231fc660844105c9001608385a923b2002c2cb800108ba4a1c00a804b0d8a1adc191800500ca35bc853860100b2016c02e828305aa334463f8cc5199a12bc180894085ab005400580010a0a4a1c42b84752156139408a923520421e0c3c3819b0f561fbc64c8c85190e323c9ad83970ab50a0e00a86010016000485584e5192a334c0bdc19b2769047e220907680cb002c00a859700ca03e408f40658016000485584e5000a00540b585a923b24a1c68c81390efe165c22e85a507a621a408f80650ba64c345b3411f9ac20fa46be4065802a01940058001250e0b5422783290b56485c9944065a6a235a2002c00b00024a1c083845d002a012c657800500b2429c9b74005802a002c0009287195e327c9b7801502ca002c00092870b2e32dc282810710ae11d422e804b1ade429c63e805d033632d422084ac8003002c03285a70002117c20e856327390006000811f05060012036c5a91a524764874400580020014106817b023e005403689bb023d01b6218806d00d208142d48ca71a52318c8748cc71bf6078c17a8249245a4c743ce8ce1036e066c0ce8c87092a34c2218c06d00d208142d489bb194e318c8748dfb03c60bd41248d29245a1e740db89bb21d2099c69783df1a62081431886c50b4a16a44348867224e43a4186838119c20f440cb829f190d00160bd800100da01a4102811f002a18c431185a9197a00146fd81e305ea0c341248d87086231e413d922d0f3a06dc1ef8d9323d233649f9819b193612560808b148863047c0008283800a16a48ec89bb1a5105ee000811f265e00164dd90e88003047c0058065092a306400a85a7000236b4002850f266e060463a922b19e206340bb8cd4800b00042ea8da5023e075c00a800b00ca12546d680f91b6e30642d39357197200fc9d587590ed21dfc0bd84e5084211d424f800518e905ee0008cb9002a4d5c08f85d503ae002c03284951b5a03e460c87a919e205ec2848c7482f7000400a800b00ca125460c9357197236b407c811f0baa075c01f87590efe4964a2b85db19a905b69f587588003047c0058065092a30642ea81d7050600540b9833d0b4e000423a842109ca143c0b6817b08620c5426192b12625130e0eb8173067a10c43ac877f02e61394314862324a604e434e82f5241d05ee032800b092a306408f85d50b4e000423a842109ca143c0b6817b083a023404481d7050600540b9833d0a12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22044488ae90e12263419e90ef280e24344ca86450e2e3f142aa83631279165e4c088fd1f5e410c4bd458f808e012c2ae85148b1701140258df91f2a11fc7d1452185d61d4a28ec003121114461de834707dd143e0238045009614262b485150af21282282c59d218d14061d5946e899743bc4e844c3808e012c37084db0aca146a256c6410c762742218cec706023b3a1efc37b129e0cfc4b1437b868e0d2c49c4363808e012c0de87cb0d8e146a1aac4db0a350c9e023804b0d6a1afc28d431987764902172cead1c2a39ea157c8c5047222fa141c429205904f61d0813c84c71904324891483eb167482887b92215075e2058fba827b08ec32a935482774f942578e2081bf114c979405f810e022c9808fe0803729f45428a89037a29343658a7f0b3a017c54386e1003629ea02fc05f1511035613191508143179432e86410dd641d445393af18464374519401b8e22135c00d405f80be2a0c033c5e507b9017e0de8a4d072a1bac1a586cb0d6a50448808a81112e1f5c42787070ba643840f5899f14c5006e298918b14c500560028015198604f400084090c5e188c2c08cd301de31fc9d984a30b1e336a00ac0150b02005409e80e70c5e1b0c00d9225180d006e00084090c460c6200ac13d000a039c00084090c5e1b0c31886c50c4616a40338cdd002a342407780fb190633ec02b80a107ca0a0c9d9939123b22bb467c812d0946092467b8d01070204ec2888d0b003608a496b901909ca498c68781f508b2340c68383630666148c5d3401ba6c22c8c5254015800a019c66e8119027a18bc36180df000a337409e85a90506320c076809d19f6476400a8cf71706006400080051a0e0fe4687805f00d2010c67c8b7b0376006c3a688110f624e5406a81f280cf04f40028001081216942d480671a12075c28e828300b6017464180ed19f6476400a8c4516f627320ebc00500ce342409e85a902420abc64180ed19f647640eb42af800a019ca1a8d0883af0004a118d0d194613e420486b70d86146c00a8c45155d019e09e800500ce01a407385a901de03ec6418cfb050603448ec8b150f15037e01680de8277001467b83e519f206ec07386c50d6e0bd418e813b23b61e940eb83551a050a0e02285a90b4e0c9a09ec13d050615e407a80051a1216546d94283827a00140ff828305ca0dec157858119850dee2c08d0a85cb0004204862f0c4612ac2c6858b1a210abe07980e9000a019c03580010b4a16046418cfb1a0e00541f283f90a462dec2178beb185e202420588330a790a0e0ff813d01ea001400084090c5e188c2538d0919a6368c6d685230aee36b400084090d861adc6d78513090613cc5f041ff8b4a169c21d413d98b604f4638800518be039c00084090c5e1b0c31186b7264215dc2c08c75095631dc2898c7308fa13cc0778c5721062c0462e80e7034606846368c57003231cc07180fb053e319209ecc5b000a317c09e852303fd04f600083f9027a31cc0028c5f00ce00042bb8c77282607fe2be8c74827b00142c08c5e800b01ac00080f101d6001409e933d18ae00541f28c7918c6006463883f90b6e07fc62d943518ba04640ca8283085e1e449844283803231c4291857918e907fe078813d000a4cf400a8c7901d6315c1f28c63003231c42db828300ae407c0ff42838002169402482af139507fe09e80f1000a03ac62b83e518c64cf400a8c79003231c42db86310d8a169462e828318d60e04540836303fd0abe2d68c60850704f4078800501d6315c1f28c63267a005463c801918e216dc00085a504ce31842d681b5161d07fe636829f1fe104f600280f901ce04f43008aed014235f403783df1b2107d6050806e83af01a4073833324b504f60028b8301d604f42bc8019192600040028015193616a48ec8c850b5a321c2db81d7045216a48ec86c50d6e327434b884d23e1075e64b8c9b0b4a322c3818c4083a306ec03580690f6e1eb441f81f526fe0d0c2fa413da86a028431786c301bf4d142a9406f853e037a00ac4630a01002e8388154800b16e490b8aa2800300540058001250e14140ff8597000a2a8c141816b10ae11d485584e500de1dfc16a8135246a04f4089912518b501be00a828302d6002c00081ff0b2e001455185d500de174c01f81d1137634a40eb8759088a16446d541d183fe000400a81b1000a16444a8413d800a005409e8c6480df00540ff80050362169403782af03a22542157c06f002a001492e406f802a002c00092870a0a07fc2cb800515460a0c0b5885708ea42ac2728fab18f201bc67982d50f3a06dc4b282ae85ab42f43bf9037017107fe31182e505aa002c0008505250e215c31784a906f607fc256843100aa110426141ff800a16942d4820503fe34a2261c015050605ac0058001215613943d487e719e6127466c44ad8c52188c00282e50d3a494a218c001264236a21bdc6290c460014172869d263d0b96005943b0b4a17f416a8015050605ac01f800b000242ac272845d0b4a19d4a2a8603040a08842e0893705ca1e043ae837b08823584a148d1e86f70a0c00580012156139468e94291abd0b9616a8015000a002c0008505250e215c23a881f05ca13142208b2885cb00540028b1a85ab001400a80f901ee352a141c0012642002c0009287002a32d414180051952188c31483ed1956) (ReplayFast.packedGroup 6 0x162e02584cc8a7326a436a801d12560e5c15a83c1113e45b44b8833d05d61f2a293c01d0a4e24844a3866b072e0f047b191008a4f007436c83990a4e24bc8a481cf112e1f3490489228a4f19ac7e288911f5e1d0a290c9b3131e14762b490fc8a1f1b3436c894e8a0b00748e28501a06613c6334892889d322fc472801d0dee1b5c02584e9126a0ef41a384d9124e155c8828b2b137a007429c892c89d313a482e44eb8c9e194448644e991461d44896804b09b22322269c2e10a09132e2de85f487c33ecc49e437b867a45b21b1c3bd058642a483042af877a43c484c88ab10c9098e32e867a827b11b42554067808a01240258f051bbe3cd412a872b1e5100ee32e9046803f01443f3401d91fa007400f813d0d9a098c01d806712b6000c4b8852112863f141cc81cf06860b843334067803e098c47e813d055e0d8c4aa94db11223ebc0334363855e00ec131801f027a090c29089391f8a073c44c8ae721ba255c8a290cb12be17942d286731ffa2582157c263003e01fc03e808101060abc61d8521027a23f400188c4855f04f41a3813d0076007c47e9101112e213c38886eb04c6167415786cd0e122cac1b1887905be0dec3e5894486f701fc040835c86c701fc023804b010213ac274835d1cb50abe7e2839906860b84900403b91fa007c09e82630d9a452444e8755112e213c3eb83970c921bac140803b055e25741a383bd28923a24288905707e211440b98217058217cc173884700a201ca157c08100fe0d7447e801f027a098c366914911223ebc124871500fa19d432e82c320c21d2416e938b1e4e2554290837a84c7098c48a801f0c82167413182af11fa04f436686eb0e22242411c834712161484483839505c2480438c4263855e007c09e871500fe012c04090ef0e920d8c1f08657131a098c205835d12c20d1c7ae43e1a1de0d8c47e801f047604f4022804904f24d54159838504c6440444e87550a2225821b1c23b11fa007c09e86cd0dd60114024865d0c760d8c13c935505660e144cb91411132217433d85e5077a25721b1c2af11fa007c09e86cd0cae149c15788fd003e261c89688911f5e41844ae42af827a007c00e88fd122243bc4d883dd0bca26a2131c4cb122904f647e801f003a26cc36b813d123a452444e8755112e1f341cb86490e2201fc040896306ba1bdca2f83bd12ee52ac2908613129e0f7c170830507de21e415984f104c504f600f801d13661b5c0228049047643bc56b863b027a44b438c898f070a4aea09ed0ef15ae23f44488faf20c2258a00fc01f07c20d8c00f82af07c2134c09e890d00460f82269c01d07c2007c157850109a6231447e80032426256a269c8fd008a01244a38907127a08ec877865704f204f44a682b309a624ea280c3e1055e23f4a37839f0746147448543e1855e007c47e8045009227dc4ca891f047643bc95d865704f227cc15983e112a60e744f0897909a70edc94043e191fa0abc48f90ef008a08ec00f89950cae012413c89f30cba0acc95d8385247a25a2157c8fd055e27dc00e89b904920f844bc92130a02254a1f0c2af07c214844a943e1855e27dc00e89b9049201fc04082f507260d7c1d6834b0da223f438880470096355c7a38e5912d213dc278918a855f007c46e8363010201fc15782f506be073c00e804907c20d2c1c98f0887c3011c024804b06963c3c7858e510e563c3427c88ce855f0abc1b1c98f0047194c022804b00450abe03f807d0102020c1578327a8de4b9a157c8fd055e24f41cf896f0006255a157c3850ca60abc19388fd0d9e1bac49c837b077a51944a68671127e19a481988a51156213c3aa84c924dd0c9e1cf88c4855f0e1412482332a0a23f43a9800305be0edc1b490991156019e21b8958804711b42b384aa8043000c49c401f91ea2374476801f0816020403f835d11fa01f401080670046092416e834704c70114024804b1e1637941288f2280cf1b6c1f08960804708e4a408975027a246a010c01f0816020403f835d009643bc01080231211008600f80210a420aba010c40b010201fc1ae804b004224e4011c3470e8e3d72010c0490096073c1bd8f0a803f007447e807f008a01240258081175e26cc4d4895b0d9e000c4b8852112860d6c1a183bd28ca26c487789110726073c6ed8f0b1e123c3c241872b1e19007600e84c311e9007600f88fd064e0d540de86cb06c6007432582490dd6011c02591d30e32225c448884f1f5e157428a852d1f6a2514821893e803f23f41938355037a1b2c35d801d09861bac1b1807d0c96092447e807f0102020c61d83ad0e32446444883af26c90076261832706c623f400f801d0042008c040808304c643bc3a4860709a6266c4ce80671345134e375847500fa020c269858b0b1e143c4de85e51389163e4f085e513e5143e82188a710ba0d5436586690c8e29041c2949d05661e5447242638dd6247c13186cd06aa243c0de8669120e0e54520450989b615742a943278aba276419384c313ed0c9e1b1864308ea23f436a832721de24744e486f5008e008c26d902f134206f43348b5f129d0c9e4e4832706c623f4011808101062b5c30389a1086611a425c861b227e27aa1b1c047008a012c1b18509131d0d8e1b1850f130d0d562ae804700960d521b1c047008a012c28486cf11fa1bac2c7852d0b2e)) (q (ReplayFast.packedGroup 6 0x163e37a913a848309042e6458b8d9e1efa1bfc6fb06fd14e607893ac8a4f04bc9af452185c6511228ec1bd24fd146e36986ae8a1f18fc95245058d9e2ffa280c6eb262913c6375946489d71b3ca3944e9877a51e2261cbfd0001019e08a8132800f11fc00687690172001c0098066828f156c2728146897706f419244ad84d250aa08fc0f9023d0e661cc8a6087c73b7c1f18f4e88f70074a25908488f33a9c722819b1df510ae944910324ed0f860cf81a71cf90f7e0b981710e11034e23484bb01a612ca1e5cdcb09023a6a1d1c01d048a5052190c1bd06410dee0b981b686e3007493a416d807a05b2193c395072e286215bc777101a036c009842a8557111c02180f902e21d62147c34b027109e6223844f1f0d0976086940a84b318fc11882b704b1096e1708343009107d60de839d063902860de82ef0645027e1cf8fcc8107090c155408184ea09ec0e181e480ff0cac60b407d8bf61a62033c04308fe111c899404b9e5e378c12a8f0680931b748c8401d803a23f2022cfaf289900861c494ea803b019c12e801d2342237200ec25d003a41744b1401d84f2276400e807d0102008416d825d0092229c3de804512ee412448e9461129e0e7ca37404580422b5c12e82bd04f2276400e807d01020b6c024804b0c72229c42e86610dc6228c7e087bd0b3a08d44398b91129e0284a37891d070a1ca4022825a80cf00844724047837a3f32011c2e324210086010825d008e0ad401188ed0dd65304455875500ce254ca3783850a2225a2033c8dd004601fc03e80810106019c1c2832680cf09741e0866b004223b437594c1114e1f04605859d0c8a218c04f864d04620ad414788ab0eaa1ef40118249003a4d2403f807d0102020c28883f304b6096407583270092012c0408083008a3ce437184791e8602e4903876c808b119c022804b0e5612ac464847b08f2019a011c021049200749a4825d056a0f04118866b008e1c44024839310fa008c37989f70c9a27644f58645179e073c2d2866f03ea25dc7808f0308ce0dc431a402384ba0084a6088a70f7a518446e402184ba011c011837b0c9a00841d19355047e23121d1c023008e09741bd946f0c9a007448a8907123a1b3c375934906965304452884f22461c1c48b85d30cde1d1c34d4021915e008ca4e946f074600844a743a385660974011946f07be437a1bdc91f13ee527432882b326aa51bc11f8953288e25e2011c02304f3011c47a402386f622bc3a383a1070a097401182b304f225dc49d86eb06960f0485491c484f3097433582350fd622dc17192110dd6258a011c64d04ba19ac022804904f2438c11785d307460f1c39f884b0796251c261802307c2250a1e5c25d05c613ac90843a384ba25dc4b9893b0dd61b3c1a58c390e0d0dee1c2825d0cd60e8c1cf890b046a1fac48440a1803a01f404083a305b65272023c01d116622fc05083cb008e0af41bd43cb8dae1b544d4437b86f6011c31d865d008a012c82e83cb114e539c42e8555292619f21bdc4ad07820dea256c047003a249c050892b225a22447d7906112450dee46480a1119e011c32e86d70aae455c45f4355878e13c2050c04700fe01f4040808306aa1b2c0de92e711ba0284476404791ca011c12ec01d1165011e25688af008e09744a38fc511223ebc82e895c84bb01fc03e8081010630ec118866b06f61c4403f807d0102020c8808afb1132437412e84791f764b9a12ed10111223ebc82e88990f7a0dec118864704ba073c49c4047895a007402384e90b1e2412274c4ad06f6011c323866b09d224544b982310722165a274c4ad06f6011c32386d509d2242c1c5910689d31b5444f88c4808f007445988dd078219ac17587cb067a06f402380491f9a0e141bd86470daa45b48a082b50dea244a256c047009212b40de84e9073a3f32274c4ad06f6191c00e84e90a0224944b9866b07821b548a086f712a914061bd8647003a43e4278892f0fc6248a274c38528dd12b61bd8647095a13a42878501071647d2280c6510a020e149aa823f072a24ea280c50f09d219ac256837b0c8e4504275c6eb0dee258a274c4ad003a24844978395220222447d78501003a1bac49a44ad803a40a21bdc4e9003a0dec256851b09d61414493893d121a0f044c38641003a249c3358045009246744b7823f04f20e54159923d12ad1416282851d003a0f0449545058a0a190446e45058a0a14744a145058db2148428288a30ea21c5c2aa90fc8a431bac290451b895a0dec4c6894d1236195c4e886410a4e146c3758ad68a4f007449983cb12c1146e36c801d126619ac8ce914112ea0e1411f9354895b0dec274801d095a146c4938987121a0f0436a864128de0e141ce91f512dd146e293946f037a0e141ce851b0c22182432089730fd6257228dc01d0a3624ac4d4910912e1146e025804709b6158c28d45278b162442278c235175112b61bd801d00fa02044c6891b05b601244e886d5095a0074499804504ea1c341c2910712e90dee274801d008e012429381bd09e224cc4e886d5113e25d47e682eb070a1f2c15a83c106f513c629c81bd04920074023804909e23f3417583850f960cf42c58927130e0ad41e0916c89e30924278858b12dd13c6324839104662edc2784597878e1a92278c01d21f213c4352458f925e249449186d52985) (ReplayFast.packedGroup 6 0xbf64a5830105fa3bfa005c32d0015257e0c1922a9217047c48593d492b7023c4ad495d811202142a4495b811615224acc22b1189255e8f1872a871f2b74542838f14b92556311863104f9254e9f880c692a318948bc494f8c42538a2eec5e50bba2fc24a6c67525f24b62072c657095102b605680e492973c0478f82ff1ca9251e1618b35068e2cb24a1c2c3057a2c92485c44b088a3e12218c4311c92392c17d8e4c8f5318ec31f92028b5b05ac3d441c583ca07142d647919f2e10fc7c54735833a066c71943d1853e0f421f0c48312850b9648582e4825b04b439a42799c0a0f84749411f81f206dc3cf87a10eba047c13c42e585ca1e4470581a71cdd250e0068943128b010c3ae876909064e9c009913292871da492f45ad8b521b22127c5ad049e289a020c0410b5a112c96a494180b60874048443188620bf417f8ec8927f389c75981a11d0924f67668e2703363a1249dcecd032a3a12333c6671c723ba40cd8e98800f11fc9de80070ed217a44008412927339d40ce8eb8901b111c4064935888e1042462c0571189242e3c8890b033e06746fe40e9926a24e407449319262386249cc0f501de3712074cdd501d2386249ac0f101f203ac6e349339d62387c0d08e8292630f84771492f9c82066c75147ff82ca1ffa07ec05701fa0242495c92b1e0d24b61118229064124ae9bf8f14924f0acc493881a92533afc77a81951d45249e1f583e71dad114e02e84530121056608a81588de7014437949259d52066c72349239dfa0fac7bb4921854e48ca3ffc19b0ffd0aae3bf82aa923f21c48e39234923b010c899491b888e0fe440644a78c4618bc25340c984d2032248bcf1704123c9a48ac1c12045244614d821d03f51e2e37a878a921739cc756819b1c1d1e463c881a50332068c6ff479185ca065c0ca8e0280170a1c00542a5854a02aa3abc7570f2237dc23e8dee8f2311fc2408f928eaf3e346f984831f411cc66fa847f1f211b9e71384af1e750f1622380068097012c6ee86e6861724341e2830b10750f1648686bb06160f143988a6e878b1aec486830b0e62243451590f1213222ac56d890b0dee52ec552430b8e8e29bc0ed8ad6855f2434488891506160f1453782af14550f161858915039624341e2890d122a000c18581cb0eae28b21e2c65d143608cc1c487908617245435d890b121a072c185891107fe245c0018ad715960f1445390dd1b8215ac54b91771569245e5378a6d14e2140c36785e50c7249c248aca75122a2b7a3abc233071243c43ab850e922b076c486491394ea076c56f491186161aec326934a921f0d1c1b1490d85d62a141758a6315121bdc48582df140229f43a08153114a1f5c164490b92160ed41d889fe92170bac7e98a0086130c248004369872208cc3248b1906d11abe35788a292130e848204907830a04341b849058ce645ca47ec1690a46150209bc167022a0bf409b48f5807e4cea476d4172531239607f948d086523760b990c2880b040c02b818906e10a760e0829d00b6117c80a826b080a4a1246ac1bd22c9233e85083f102ca05cc29446fd89ae1bf48be48c98c461cca43dc56510f640aa463c44d0a85231608080908443016c110809090a319743358b268e8b035c3a24049809221447dd48bf9d663afc33b8ec4916f0a9488786349167132488948af837a0bac1cf8fca913f11c4239803891331b8428942ed85da078a43dc6251f7d0c5610b831490ef1b242898409000121cea0183c48b631b3c422884f0b621c1c0e5833d0639219e32e823305860edc1c4938b0fde4854435933290cb089c116832090c742fc4f7436b876e40cc7e1836a90af02949f0484781ea430241cc3bd1f6241ba419d46b114d20369de847f249d09fe08c827e802304bc28b400b84123d943ba80d9001e004400547ff81d235942ef47fb84460c723f7c2330cba0b0ca6594888fcf072c28247e3825e0cf418f47cf8cde193431a47cb8b863f7a203c46b080d1efe01a8037080e0b640a247b98196033401691a689c30104021864109c11ece01e80410586095a3d5cdd11bea148c6f847a58146064a3c8d38b0f72143a3c5c15320b63f72270c6d50b6510d6090819284071e0c03342018402080c04780370869007600e84e08f0300745ec477b803a252a3bbc01d29f11db600e8b1e8ecb00744d7475f803a50623a9c01d214d1d3600e8fda8a9f00742a7454b803a152a059c01d016504ae00e812a89c70074271446f803a11ba3a1c01d2095101600e840485b3007416c4735803a4112395c01d20111c0600e900a8df700747fa4039803a00e2048c01d01211bce0b489be8ddf11fc6e746e79bd6094478846af8b3a1b7417088768d4b1b0c35f86b925951a5e7b189968d2b4ddc39a4691803a118484d46679fb2069c0cf8e8282ab059c0aa466182d2148c2578b46823f015408f42d581e20b5232dc0550d29192e02086ee890f190c24343598c720d6230ec6110c39149e36d8bb085931bc416443a38a4e0002057c0af0745180632087e28bf71b4471644f18d9e13c2033c16300cd07d617581f4813f06f404f45e3872e3132037c10100dd177e0748f508bb706f48b445d5837a456a18ec1bd06390c8e0de8322863f06f418f45cd837a1b9a2e0c64f142d16f60de90388b7306f476e45aba83640122cbc64f1b29))) (q (q (ReplayFast.packedGroup 6 0x348469c94371b6d260e0008983134a102c4e04b7196e20002577cd0119d233340ca8001081234048948c6b0ece33a2065cd27040e34fa052d32f030218a431886231336052c08380a50ad209dc0654aa39a4e192c69f43a39b02361c1d18cae947728ec55147af95de1ebc685404f80aa013c6494b758002111c2248dac96e713cc8674af7a6ae4d0a579c22706392bbe0ba817319f92a8e68581691985270e0298051198d23fe36285a911fe0a5a4aac95505f916de2db89c293d701ec57b468d878627aa342c6850d19245e551891686570cac0cf81991c21254ea2a8952815b02b431a4a8b95162bbc1a38af2936726cc5b98e13034239e25b9c197032a380243ac8751d9d1fe63fc873296e310fc2248da483c300bc0f04335866a300a5b6c69f16d71a845b3c66f0c052d968b7845f0a292d8e09087a4814b00b488d80a496bf1bac9538708851b0a347cf4b47842208647894b3586e60e92596cf671cda0bfc789428d8cee3e9a142c2851e623c541468e268c4f189c8754b29888611247c44857820e035474541fd8b8a07f2020c213008105260a58149010a4f2a139c10910ad029654980a484cb09941398634964b19543299484964719dc262425f84be171485d4b21897e1134223844f1f1d25461de86f72192417a28bd0ad0a2d150622685409287250c5b84517847e19544a789510c69124e26d851681ab041c06a84928103195c0404b1f8ce2465237cc6eb06960b8c1db927d21710a0e37c828296370d5c7874b198ad639aa58ac4c90c9e12a238ec71d237e46cc5a44b0fa3ba3ed2585c64d0e8e1cca358c6f5076e460435888a296034a5433e80b508ce30ca57fc437206246fa57dc6eb2389004626a801106091596370856522852be6075875c8d63135c35848778d7a21da576c66f0dfd2b9e12194fa8d631b7c35843e38ce20b34a3f42f187422f5a122c3e31ed5072612282f103912af6274833f2171002e076800a956318943158698924f249c7984aa38416085478a4a938d6e1b0c955800084bf116412f8220894f000420484a695170d2c19f8af89487153c2a944dd89ba137a43bc6b70d8a1b0c43b49398d8a520c19141a392723abc77281a31cfd070e0e19092947f443c3478687281d09a69e9803127b503260648269005e510a195ceb11c3e069477441558656055249cce95127128e6452884f114e43742f285b90d8e2d424d8c5e50b710e9e4d883a71dcd10862118421011e4e12519c4f91cd10bb613482ec942f3e9475385231f35283635f851287232a0c56c83911455227e09f889e93ef194c91b40bd817a2b024f9c6f513e31bdc53549ef821248924f6c0891da5026604d809910bd269e32489a6866b2f3419a8c0093932a1c4e48adc93d71b348d449e98c4e0ab24f2c6eb147e1c1a4f0ca2314d2294ca318ab293bf27eca3189fe93b70f041df8a1493b33a0477885231ded1ac617183870d610da67e0875106d1275e1cb8a1e93a31b5452049cd941628442eb8a0c937f26fc56f49cb8c4a18ac34f46198c322b5a41cc34710711866541861914dd27265858ae0937f26fc55c49c5935e525a4dfca89047229d24dec001090611f463949b98dd60edc17189df1f6926ce7388e0d03363aaa4d8c9b1033a066c71b49b19d2e067c70349af88ca118435049a98002112c21f8da885a30b441698090934f1904513418d8002102499f8d0f1b6231e4679818d19b10a5e19083ac8517443414b42859e360a141458e249347268c4d381a3034a38224d3ce11034e39da4d1ce391d32068475d49a195562a9c53c800314cd1e3e1fc843f085d0ade43882b70f1d26765088a151402000c4ff43c581ea0f1234bc65d0d2d04ee220813a93370604a51499981ea28e247ec44311f9219e31e8866886b02a421a4985840e4882252c163094923b6082898482b3058c0ac47cf844e23b2376c5a50f9d16f637685bc82db03c40b6413b81ea04ea3b6c1bd0ed926567228efb032e3b0a493c9271ef90ed61da8fd291931adc4644987945a28740018a1a84031714100427f813a09fa032c0f500c9107e22e841f21e9252e19789008bbb17744c34855a06a40ec131431b90aa12042418f56822304444a542af86360abc18f42ed84460bb244fc89f1f7d2646936867c931f18e431f8a2685db0bb40f4498d9df637642418eec930f4d745fa4985a622499245bc0ef01f6389a443c8b7110d260607980f51e79252e97880909137226c76f42fb85f6252a492c9251df924be742819d1e61242e15391168f2324bc77a411f823e4f54485879088d7142c61e441f8942194c254846b083d0bf68de8a1d072e2a1a17dc2fd1ca60bec72742b185624ec24bdc65704f524a67548e850cee3a8a493c6771f05206e493881b1d9a0fa479348bf92d222fc0ca8929127619dc754497992ee3ac474181a31dd125de4bb8ebb033a39da4bbc1992271210e4bb8e568ab703e49ef847d1086156a4bbce6d0cee399a4bac1971c7125ce7d08f410cee3ea24b8cf411cae13e479c496f84da2c32499c93312de38440cd8e768dc71b8c7a1496f832e0654704493b92763aca4b4cff31d990e9e74081a71c39059e17a83a68017059c00549658c4618bc25144ab8c4618bc25542ed85da0c7a4b1c327145e0e4c52f42ed85da0c6a4b0c373075504b636286c30259) (ReplayFast.packedGroup 6 0x169423e814317e62fdc40f83b9100249446d441ef803218a431185a5290e4f3c2fe41c58032032e027857b1b7d006600c857f03fe032a0bbc5a52371050e23e84c481a311f46d640cb809e000420489650196050c43b85a5031a42140bb89bd01a248ac046808b0c06092c0e240d1809e21dc4e080d082ef013c84280010812259431486c3014e489408381ee81a3013c000840912ca2dea065c0190afe07fc065804f1b4e36bc000840912ca21dc0bb84c1009e0004842847b01a22d8c64c8c77095e11fc5ef40cb809e369c0278db510ee032a0f7d2bd285d07160008409267e013c4b288770b4a343c6db8db11b520014279847d07f22f945f0840d08521f1c40e8b2082871d2400c40dd8b4a17f40278877000236d46de8cbb09ee4b3a065c04f000216940a14019809e166443b8019019603740bb84cf099218a436286230b4a16a4842847b01a23cdc91592dd01160c7430181e30d364bfc166818d05ba0f5c1d340cb809e21dc06581c5009e21dc0f78f372109050e65d84f715590066027859900322dc443b85a501ba52940bb9305038a07bc33a84cf210a48ac96e808b062e180c0a141ef809e21dc2d285fd1b7e4bfc0c641c5809e18bc31185a725c2131a0c6c89315b903760278599003203720a5c05900ba27ac4c181f102922d8426189dc809f013c4f5807b0aea15cc445930a829327ac02e80590b4a271c4ea89e7077207c20a1d2ff0f5e000402184091a2235b46e19161000a2d1c2fc40cb9526032a096c10f08c21d4a074c5d70b7103765498001081216949778aad1b55013e2b98571009d032e000840925de4b3ca72404f8ac215dc02740a59ff20c82027c575014a013c06587d9094e2a4c09680dd290624e45c583da81bb1b149b192b1063d02962ba854d014902ce995831c814b013c0658a3b014a037431886c507022bbc05980e907a20f4a074c2b10181037631886c507022bbc9978954816718a431886230b4a1a7c13d85fd0389029631880cb0d8a0e0402786bd0d861adc059812d168225e44ce404f8aea013c3ec80a48183284c1c58a00814b013c4a480cb16ea1af431486c50c4616942d486b7002a28ec06091d9020e029418e8b831386037434c92ff01d213940a58149011a09243ac840324a607c206ec5a50a7e17f4046818d0296050c2b4802d25250296314862301ba032c02789490182041c0c080a505ea16a48ec8a3b002a18c45ba85a50bfa06341248885154506363148623299e15a40f740c18c621b141c086290c46169434f85270bfa4cbc2ec827724a60e446c3404f819603042ba86c5093a16a409691d90646063429f8459009e4c5c155418d8c52188c06e412d9526000431486230b4a1a7c2fe92530bb236dc65e84f71565030657b80cb16ea155400080430c621b1431185a50b520054060812d031a0acc9ac91d915d650ac1918475049208ac68c932513862e440398823171e19d42628d370c96347a115c6c50b5247641918356831b032c84b818d018104b636285a9025a4764a158323045608e468c92ff14b908e611486c50b52476435b91f0845709243628323002a2bdc5ba86310b4a16a42fe822b110a3464551412d9526000420486290c46169434f85fd0bb204b497785a5182904b62d286290c461a7c2fe89231a9d030606586310d8a0e040968575152618a436286230b5203048ec832304720374115c53f011a08aa11cc6c5064634645268a53149608e452e422b84560d6a060ca930c52188c2d2869f04da17f41d180c1038b17641c840cb8aea032a0c6c55f23c64892065c54d019503a65ba8001008616942fe92ff21d242d46dd40cb838a03a414482970f5e099c5ba87d9170606344458089011a0c342728b8304ce1ebc0008db318f6032c1e2430d938600540a2802d01c20ac40008043170e344216ec00116062c242058b12831b03a40c68288852f08a48fe418d8b4a17f4133855d02ee2e0c874925303190a26293830f051103a625386290c4616942d38a930a9a10ec136804f01ba129c549826d04ce2dd400084090b4a14fc2fe808911fe0b3462580e301d24bbc065830c84db18a431185a50d3e17f449b41c5838a0a5c2b494a50a4e09b408381ef011a022c44582dc8a4f18a431185a50d3e17f42ec92ff15ad0a5e31486230b4a25bc34f85fd0bb22b5c97f830f25fa266a0e2c5270c521b140e2826704da23fc397884d052d23fe29f808d265623fa0e2c47515ee2dd400084090c52188c2d2869f0bfa176456b92ff038a26ec03689a500a6274c6898d3c934b169431486230d3e17f42ec89a50002010c0398823098a36ca293ca930c52188c2d2896f27661a7c2a685fd03da176456b92ff0a4e4ac4158452795ae169458b8b1d160e149c5884ba188fa36ca379c4f30de52e564de8a8d138327040004b91972208641068d2a972335a41058d3c971f169452b8a5914be4b3481f8a5a87b7000452b8a530816293a1e9c3d31a0633f41ed8d009717362c65f83011a4d24de2ec8936970f032c9ea4b7b937a2a3249bc00107cb2acc564840b15290aae0008d111b66349c65f8cf51ada08441558604861b344465f85ad19e9013e02783e5126d071635e86c30d6e089418681c4851318c43118dfb0511270627984f9197126960028d0901f633ea3acc001008643a43ac93ed0f4e)) (q (ReplayFast.packedGroup 6 0x5b632e863f071208cc03682c322c6143c1f7867d07e60844227817102d9165e8db94f311490046065852d05c60e1ca5787cd0da60d2c00886b289df1b3437594b483771bac4d8850282a30f3437b870f0db20b841ca833f0b2e51648a491010e321c6c304860b2066254445288ab02a21f343eb88790eaa4824182899f1fa2083c0dd81d309de488ca2b4597867e0e5436c923d07de182495187f2815702ac05643fda80e15b42648c530b2e0ff4350866f273a117c0188603010e3f822cdc59d0bca21822b9ca35146e29240018a448ad71de42ef44c38c921c62253c3bd15c510762b586e10af61ccc32a87371fda501c2dd841d152e2b5c5168867150a0e7c261441d8b76169c2b586e10af61ccc32a86250e6e0e147f694070a8a14b426d8509014e15e40bb818b094e1cf41cf88a5114607b49fc884f1f8210742cd875728f62a42253c5b7114a213c7da84a70b4a295c2b98a5a8b77169c2b586e10af61ccc32a8737070a3fb4a03852d15be2b6c5188a9b159e15ce2f282c315d215cc4448615256916de9449147141d129e4fd8a2d14322c3c25345ab8da616a61a58b5e8b4f27cc62845a5949e3ed454b459b95ae2a0c7da916314b60ffc515457395d219fc44444df89be26d22b4c96d1511156e2b8822a8a7f06f4a3643218ca20c82059cfd7212602ca293c6f1235d13ee0ed8a4a862b0c5453b44c395ae28b4260ca7128c6297211cc23915bd12ae0ed8b3a8457158411544a7a28e28b224eca61091f46d453a422b8ae608aa246c3cf0e890006000868484e7000413940ad800202b21bbc00106ed035600080d4890f000442b42658002099223dc001147d11de000920488c30004443443b8002400a14ec0010539100e00085ba84d7000413543db80022fea1e9c00120d90f4600094b0877300047fe43a7800251721d1c00128e10e4600085d486df0004933435b8002491a195c001091d0c86000900c862f000431a42dd80021b22154c63b24f108ae2af822a84c32ae41308ab484970f0c34b422b862e1574115824b15862b7455b8aa91426135c298866905b9092e4f984090aaa092c1548a8f152e280c2fd8825228d0c5e115855d08122ae454d8ac515be1b445708555299217ea18aca6500062a5a187c15f061b0574016808501c10be64968bca823b19c408e42b19c56388c1968e0285531b5c323912d212a0ac2125ca07151a092c55a422b85521c442ae85550aea15341158ab7153223dc5618a1315521bd433483c32066229c452881901a62b34413881521ba11a426b859d0c861b6c2058fb322ee121c42f887909f6123423b82f90426113430e853311e90b763c58a72845708ac37586cd05ba0c34896915515210c3644b8891105e3ebc21b8a9f140a135c2988ef90b1e3b0216eca8d153a537c818906484572a5c55a8a11218a08aa158ca9f140a1bd4a6642ab89ae1aba154cac51536157455c85750a9a285456f85311df23b047cf81970e624ecc72142978c92191c50f428fa37e466c8d98be885131944144428b8e0e0c5438442899e5a527c29d427b8002194479985ab1e5909be450800102020a2a136c3bb1f8d099e8af866684c329a40018a7a8497191c346423995721f4453a422b95822b748458ade83ff0edc53141f1a06a2cdc4f841ef93fa0e5450941ed876a07161db8a0083871b5ca5a418d85520f5a0bbc65d0cd22a920a5c26f161904c60988ab882930ebc19540dd889e2c8a068c3870df10066018801881970e1c4dc406d87121fba027c56713ed00ae13081c2800f111c003401d85d6007200cc02b0f7d00560b5828e800b03bc3304001802a001402780010812006200ac06d000a00043148623019616542c980150d322e840e240cb809e21dc03680050c5e421409193bf0b022e52036c005009e166a00cc58112c900562d285fd000a16542c984651115001600280cb0af227ac02e8059009e000435b887701a2005426480dd130607c400c855708162c2c4f14019804e00943b289b70bae26b200ac0d1009e21dc4f5805d00b6016400084090d7a18a400c8149095601b400a92cf16c213cc8f78862802b26a400a8001008636dc66c86f31b5103464f5805d00b6016402785a51b7a34ec6d384c10b6d032e002804f000210244b2814b019603440bb9331137905de2d289931316175c4c4414b809e0004204896513d601744d48059002a016c02188771306130406e89bd08fa01b46d68da30de6334a06ec05d00b227ac0278877130607c402d85a51326262c0bb853123dd034602b805d009e0004204896513d636c464d847d06de25f200cc04f10ee052a002c04f000a23242bf8005009e23242bd804f000210244b2800503da169435b8b0b0bfa42b438a8877003203446878db71b6213cc0b9847d17d225fc2ad8be717c61b3c1a78c2281a3013c43b800108122594967818d09e6034200cc04f10ee000420489650b4a17f46d78dbd01ba063423f87b918ed00160028579003107160c694e4800b07fc0f781c5009e00042048965003218a431180051a1e342423e818d0af61a620c6c5a50bba2fcc1dc8bf6800b00140f781c5000200642bd818d09ca2e8431486230d320004204933f009e25942d28dc31b661774115418d803215ec0f781c5009e00042048965210a25740c692251b8626f4125422b8002) (q (ReplayFast.packedGroup 6 0x260430a40078b0202647a0857d1e7e007c72b800700263ce479e844d02fe3acc0208f3b011a13940478a8f0136378c01e8097027602e471387690ede015c07f88372872208c47e8205098a17c483d8f42813713942488122811f11d424088ed1bc5023622681691d6604640a690d5127e02342408614811b113429e8835217a485ca6b8de3012602e2020c58101323d042be8f3f003e395c003860b00273cf422681691d6604640a684f32826435429e8013127e20d490b90bd1bc626049d340079e7a11340b48eb30a463cec0208de31302025c24080b90ede208c89e84c51e7213cc406800707ee516c7a140418a463cec0829217116e010423a847d01be3ce2020c5231e761494226816902fe014489e8f3909e6023437d8f4300823c1c0478219041a3c9c78a83130649023e02881690082010c226943900e642d440f88070e0613142828412811b023c102843307ee247200fcf41028e02647598f4102c604642c08f3d026a1e0c3b5857d1e7e113486985231e7644f479c847d108e378c0829217116e023400f40998b023cf40b393ff1c4e15dc7a080990176395a04cc5771e824ffc713816701323ce42c08f3d24623cfc3ee8de30902001404d40bb82c6045405d416789ca514472b85771e82051e27a81338afa3cfa04cc409013204cc6b5858912e104ce2c08f3d0132395c0b1811527fe389c2bb8f41017702a46f1808d1fc902a691493e681331024a288ba5037a15dc2be914280973b3404c857900963cfc0998f388133051c2cc404b80863b340b2808100a23d042bc8f3f09e611240548e2701d605ec0db88dd27aa395c3ce879f0a46081404c88371e76378c867805d08aa042402590191d663c9c1a49382815315e479f8ecd286a3acc05480bb1bc6148ca278f3b08721154339840127660d6c9c841479d9a02fc766808103163b340b28f410af23cf43ed879b0f263acc2438de304fe04da099c45b0266378c24c804b1d6644f479d84430a4602ec272914b2932154a099c0a9017f012c75940a99e8205cc04080f1036e1e7404c8f390efe1e6c3c491ed1cae1f6474281192712026e89e8f3a813311242799398809702640258189013602044fe81bd017e395c9cf885b061248c40548081013627f404c80bf1cae4e7c5c48a131e5e216c13887db036e3cf41cb80f1018227ec6f1870d13dd02fe04c809b0096449c742808104e2019c3bf879d0fb615e479e40a98f3a1e9c1ae88d3045a1b8c495404b81523a1479f81730136026404081b1115a1664a1a8e2701d606dc3ce87a1217a1dfc0338e5703024e7c42d8f0723823d0c1b881091bc6012c3b140a9a562026204dc2f506ae02660408f2713fe0d1c508408183620adc49d854d061a059c0d882b7127624f430e8e85286a3cf430680a9167a014449782711e8202fc72b808120ee1e0c033908305ea4bf2040c2b71d0a09c40d8893b125e24f402880a9167a059c1868f41017e395c08a8de3083e0cf4a1a8f3d0c1a06746aa8d5105aa3d0c22f8081070a0dcc1f791e50aa21fdc04c84e509ea106c79f92390951020615b892f036224f40b382d51d0a09c449d805101522cf418680bf1cae04546f194351e7a12043068d551aa23cbc040809b0f06515a05fcde3286a3cf4240861d0c1a04849cf885b1e5e3c1c05f820723ee3c5205fc75d111e21040258397028d020616a8f431e5e395c08a8de31aaa3544272808102661e0c180809b8ed6203c05f84bf098a02e4126865f01362bf2180c47508fe4a7c79c42d58426083416a8f0681033cbc1028e5706023c1c0408f43041a0b564908f1481033cbc72b83011e0e0bd427294531ad64a84040929e8133120416a9457103a1e0c25f84c50ed6197c4cc80b90c7e026220fc5551cae06c415b893d1d0a24eca1a8f3d0c1a09c479c89710b6e1e0c3b588030a710c3615b81b1242e24f20b3c1b1056e24f430a82b71d0a06c449e893b0c3a206c4978373086a395c08a854d1e8250d479e860d01522cf40288271016a1204311830d20ee36e44478f3f0f0613944b8824900ce107c0b346239216245a30ec03d0c2b485c6f1460d8882111c79d860ba27a3ce2252c0f101d604dc6f142b7856e057a24fc44908863ce479d83fb27b50c36793803f04e241dc3c1854d1e8213d400a90b4856f04947598197061a389a138c16502d63a140f0c7d91cad04de90b8e26811b02342c08f3c811b023404581791d0a061c79f817f1cae06140b081051c4e22dc22681371e761b9c29182b7127e15dc9df8f4108ea182a09bcf3f1cae04dc27284f51ad63d0424f921c826f113445b803f1e4e3a14030860d1e0e04dc3be87830f0e18543c49077107a11d44639225069224fc60b4137894a04dc17a8f2f1fde09c40f04615889a3c9c3c1880f20ee131448b82190cea097c7a1460d822a48ec17f8b56803f058c08a801f026a08143c187870df6114c401883d1e863ce420985ed219d182e27a80048c1319341e945578aae1c822fcc3d9293e0ab22eec32529f917661c9832714bd121e24087668297054c29340d5890e03540a545d780ae016443a45d587be0d441f845bb965647748a345b7822a13e409a436f86de057a259c4b3103241f20b6c86702d90cde1f683368b4b0b0c50f44e985c60e1c1db865d067e13a443989510fe21832287c34b128d) (ReplayFast.packedGroup 6 0xd6e2c6822a869b13245b58c52868b2b6c56f851b14610cbe1d8833f23090c961b791750fb2492a13fc27f14e209fc1a58a4a8623470c2ba88ae861b179416186390b16072c18e833d07de1fdc42e88490cfd0c2e1cf82eb0b610c2606f9387227d0ade5368a6f14e229941ac8a66852724cc008423d8fb245d40af815d0a2a00d43e941efa062451a05fc675058602fa0efc41d23a1013e2b386e11fda107424990790afe2d8c02741cf883a3d7a0e6c4f1155d032e081846080fb156c2cc40478cde133c03e40278cba009a011c6cf0dd60edc1c382e306960344065838d004649f402381730fe222040e683ef249a03dc2f587c4838b2ce40018b58827b0e548da90fb1f6d03067968b7e808f0b8c1db8387167e1482008c0111426285402388911f5e41bc4ff4021933a03044fd83a10042282c09e8a0f0ce2182416682930c66485c2ee413d818227ec1d08a151822195412191a51421030601089fd142a0e4c50586dd039e27fc90487c91f5e417c3348a048023158400880210182283c3a38b0b0d6a27ec4fe8a0b039e285450886eb151621b42e989cd21c2405458d40c1942a00844fe89df002300844fe8a150caa15840608a0f14220044735873b140e1aec50582f72426140c50083af2319004650a86eb004227f41d08a01038a484c0088a068183158432a802113fa2854a038747140e1ce450883a124262802010c0211cc227ea010c1bd2a0e04f45018021142a283c161886714020e7c5088a0f142a282c15b80c12501008650a830b121a197401089fe827b28f44ce40c1875e4462023c047018208f2023c0471406191c38a89fd03de2d6a060c04714061c5409e80c11f6e284209ec1bd142a011c501912d140e3cb41758a0b075e136c50282dd0cd21ba481988a5109e27fc1448a1109d6283a023c7150612282c36a910122920e140f780c113f628141758f331416190436a8555142a011c503851d03960774835818f1412007401c86f520861afc45388a521ba20bc2d9840909e6101c212902c808f06f450580470396077c5048657142a410c45390dd0b66102409e80c309b6144c2a2854700e9011e11f81bd0e1a07d402392bb020e08a403b8545225d08f64fd8397047a130a184d15514150c060de8a38847b1b345084025804a08f2144c025051104b6012812c85cb009448342db804a227a16cc02514850b4601282d08223009408840af804a02ba16ac0250d210ac60128902803b009400e42af804a14ea13ec0250ef509de0128776844f00943b641e3804a1d4a0dcc025271d064e012874c825700942a740d5804a04aa048c02509c50206012846e80f700943a14079804a0b6203bc025203100e6012803880eb0094048405d844e180a02dc0250a95016632e899080af194c03640118dc20042026cf19065a3d3a01dcf7d095e3dea014c4af03363a42013d38b10d600ea012c1b900b60ebc16a88f900ee01d402e802900f201ec01288c3004e19540408057235620ec34a87391036237c35a88f125ce09fc02682e10ae60b6c1bf831111c1015e16a88f90e8e0c02026c23b04ee09f415080d4804f22c4461802500ee01d403c807b11e20d741a3802725ce0e4c2eb88ac804f01e403b82d511f20094026835d1296193401388d526a60aba026c8c3120222c40128077009a01e4474906128c6229c45188ab11761ef442e8fc10eaa023c486835d005201e40f1831c804b016c01380251fce23c448082d511f222b402b839f065d015e03b807500ae016403c807b25ce0d7c1a589b280b7016c01380250372064c02b805905ca22b202dc8ad05aa23e403b807500b6015c02c807900f606e4172854d280a4b9c478835f0696230c1dd82b1169a3b4216ac2d5060323a448088ad07865134452884f1186237c27588f0837301dc03a81b885ab22b448088cb11b20b54470908b11e2229c42c86e511bd0b56480866900ba016ca5e85d311e21b34461834713c90ade2b98a0b141e4684508427f868e0cfc52e427987de419c7db4271856a28aa12dc2bd0ae509361c58a62847b06f43af82dc840f18f492692ad1bcd07863358b3682f72a1c0b6c395071629320b3c66901ae12ca0b0c23d052619c490b8651059a53f40e08276828f1a1c4a7413b8aee156a036c65d0c7e0b0c119938b071201b44358b00827324c439a8278826f085410c867a82673ba44ba8eba817f0b5c00340bb8dd6004204dc25b077a52e43e44099848611da047c65d076e05b4823408d8d6a2832040c07700f20d72029c1151b71012e029911c80830a9c0e0913480270cb40b291fe801305cc1a24007800e3a14004816100263cfc0b792d31cad004e004857d04e23b32004c01300823b3405f80091e7e15e400980411d9a02040048f3f1e82001c7428f3d090e378c025817d02b6485c01a93b70dcd012e00980411d9a02047a08f3d0fb61e6c3b884871bc603e48fc8136808304cc004c0071d0a00240f0401f88c60882004c0071d0a4ac40098f41008247b47598009000e1434742400980823c9c0098f4109ea00fc2968ecd0b320204a2b84a5093e04e4004801f27aa1e7c1a68bc080831dfc3ce80411d9a129400f4041800e472c742401f810206da009c01f0a5a15dc1154007800e012c009801f8ae23cfa009c007009614b411540078aee160479e8007116e))))) (q (q (q (ReplayFast.packedGroup 6 0x297436c855d0b4e2b0439e8059148222941c2838f0fae0204008818b14e20f343cc82e102a60cda0e1c2e3004e070c51684db04aa11a432f812f0c7a0bdc796839105d60ebc56586e9002241a436a805902ce229c45288a91482206442e87d70f2e12c41548445129a085c12c8ac085ef0b8c0138a8514e2180456541c3808a0b8a013c1c305c6095494488a710ba0d640138a2683870b8c12a812f05ee070c375863d00da410c02c88a710ba0d64536800314fe3ccc008818b07d64ff20e1c1c31f6d0bde1718255086e229c42e835903e2295a171cadf0d9a095431e82371bce21bc163c84f289229d211bc71f15bd08ce0e1912c817f0e441ea40b584660954097823715be02d455a8b19056d02d6565859d15be1c44234865f0c7a102c05f8489016a01140478a2d114e195442e885f0cfa08bca5042b7808a28b205fc0bf102508de1198255025e15841638237056e0cec234863d0036011404788a7102a217424583590f2a02d451382b30a2d0b1e11b865f0c7a155415b82c70d76006c022808f114e2174a358679269e289c4a685730caa45745bc867304ed0b1e2aa82b70cbe0114047883306210ade15b8bd7008a0edc9358a26856f06f437082b6846f027c9c982e2846708cc12a812f046e1b8416382e3959e0d9c55c42c78dc206f4022808f056e229c00d885d07420d6451342b7876e49ac557921314ad08de119872d0dc206f4365838504aa11a432f812f0c7a11d433a8a5d15962ad456f840b0e2201140478a2d114e229445583a1102a217458287cd0eaa006c24482b7045e02d419742338ac20342103c045144503461c28255025e034456f84690c7a01140478a2d114e3984178885d14ba2a149a78795252a0b141638237040e2b4c30d8ac0840f0edc04788a50fae16d44f98a71133e46c42748abd03e605943da81b681a30e1412a865f025e18f410383610466023c00188a7114a21743e687950cf20b1416385ef11820bdc7308a4b0dd61b4c1a582e301a2484c1b585ad06090bde0228986846711a432f863d013e1ccc32a8233144e0d64437884f09d6286a119c713252208cc17b420784aa0cec544809f073e081c866886f109e2b3c28d84eb1495081e3998655062228642f28a1b0de2081a19dc045011e229c42e8359062329fc1788a2685ef166c5364255954e2aac12a82f715522aac730831114a10bde5538aab05ee0f72097c4b9025e2aaa0f8c1c3247d04be25c812f03e22a7a097c4b9154e12e40978aa886231bac04788a5109e493417bc5e5154104be25c8aab025e0c44528412f897204bc54e8aab011e0bdc550412f9556158437084db039e04bc19d8a510da60114047834b144222941788bd70f9a29e41c290d086772aac188ce6104ab009c51041f18dea12e40e1912d153a023c45388a521ba213c91f8a5109b6157455381bd16a22a820e1c891017f3ebc047d0610cba00441e18b3714d50116008865d078601143f88faf03e101161e1808f008a2b0c1cb836e808b0f0c37a804528c609540e180be84ab023c0138adc808b023c022802714e60f0c32e8b3711461d4445388590f7a18fc16186f500b2113c1cb923f22020fcc1f787b3036606d410c83530fbe2084265907683870e5c0e141ff8432083419c40bf8786197459b88a70f7a011431f82c30dea01642278027072e52d41f983ef0f661aa435581b3036a086405f88c1204902fe59b88a50fae1bd43c5833b2169023e04781bd03fd023e01383c30cba27cc81988a710ba23bc3de88a31f82023c54280450c7e0b0c5608059089e22a43cb88a50fae09244a68acb0bd209541c98a5d05d6096414080bf0aea0c361ec940484b30e142da88eb0ae6090c1c08a71031609b40a983e90366095e0da82e684ab01140138acb0bd20f0c32e89f32066229c42e88ef0f7a228c7e0808f150a18fc1618ac100b2113c454879711d60fcc1f781b3036a0cf43a7875b0ee21f840ff82f505d60e7c18e831106a637040e5818b02a62a5c12c8257035e12e490d41ff804e130202bd14d204e46b2022c63f0586098c4358faf20c201141e189fe808b18fc1618263008a21aa013c63f05861bac02b802710aa0ef41e082550ae5015e0ff85e50ac2015a0ffc2c3049219d43a480bf000e17fc0ff830d077a0d1c1b187f51eaa0e142ec829f0bb600447b087d90e0907fe12482fd121e07fc2778a72861b0b0c33a8749000e09241a2830d0bb20eb4840827f1e9d0d161d78a73072e13ba186c2490cea1d2405f947d070a29cc60884ee84ab0f745398a630c7e0b0c3758855075e2df431f82c30dd6098c437884f249a292a02bc25514fe219c02b8a9084ab0b0c12a8a5728c629b212ac6eb0cba2354a028653075e2a4481988a710ba1e54550409f8aea1d1c0988adb04aa28c41618c51013e529c56f425595be2c641d08c2a813f2b7c56d8c2d06c22f6c1a2890d14622354188839f280a194c59283af159e2a6c2f28505061a072c12a809f063a14fc0a0932b045a37821a2ca6117b60d1456743899ba237240cd8dd8870f440456740bd817a2b121bfc6d3076e0d2c2804371876e08cc1c494c4855f0e8c157401da0d60072036c06d157618e479683af073a0bac0dd8ac080db01b45618a7d076e0e2c1b7c4ef158101b653e8e61144a219c54786530ada01b21afc5e31461) (ReplayFast.packedGroup 6 0x3dd200acedf007e3d3c1f68f2f02e601bc83b90b50f060052037cf4f0416084478c8f110382408c122401f803e3c42035c0f101d637ac90b8e3080d31f647314065889a004c9ed8f70803f3d3c105821504323c647978f77053a00d400f405f80aa44f47b7404180ca017c02040658af23dc422793c31eed01060208e8e80bf11740be85488083117402081830a91010622e857d1dbe010402f81890a91017e73181cb1e9e43fc91d8202808303e4016c5791ee1007e602939d053a0bbc09f831e8027110c2248f6f07f63db2007c065244d002e092800b1afe15ec6c4400b8016096467f400b9af601bc665801f032a066c6738c8d0a9a360c90b8c69001e002c6ba806f0026332a007c06f199606746b8819519ce066c64684951a8603e4226816b0d5a184c30b86a7007a120402083ed1046204441e84bf01ba003c2a084b50e0e213c40b401f803e35ea009c5230025007e07c844d001635d40378ccb02d606dc3cd8809001e004e89e8d78801f16842cf8523085d002e2d0859d001e002c6bf8449043a103c2088cad08ea13942798d83002635ec23f8c6911da08aa009c00b1afe16742d0800f08921044279835b1b05002e00f8d7b038e007c6bd806f1996002c6568115001e16842ce80130b0a360c27c942500d61042009c06f0026332a00fc5a10b3a003c0058cad126a13e46c185871b11002e00785a10b3a060c0058d850896103c208847509ca007c6bd847f18d20514016895d018d007e2c88d88801716742d0800f0016104427281832781002e23281830b4616740388447087e35ec6bc81931a86002c67f801f021a1ec403a8c370f4e345c0ea81d305ea0924128805f18d1002e0378ccb0016004e0ca819b19ce50d4646400b8306064c6a1800b191a10140af400b8306064c6a1846500de332c00982b10442355c0058d2c8027168c2cf810918d2405c69682870ad607ca007c04300de332c40287fd100e1edc3b8878704b233fc007843d00e21124223844b087e35fc6bd8d851af2004c6a18069195a01cc0818109191a31a40cd85df05020a1c1008d2c80d31e240378ccb00a2168c2d0811500d21d2c0cd809327a63232039c06f1996168c2cf8183056208846ab8bed1a5901a60378ccb182e019c17a833f28a6355a009c00f089636142238d7b089235fc403878700de332c0b58193030632b42db85851b05003e12c8cff0ffa1e2440287ad100e010c0378ccb001e35fc0208069195a060c03980e701ee03e40b782231a8635ec6968ce7025a004c6ab407380d232b40218807001e35fc0378ccb00a205ac03980791a8608541048217041e355c6968d851a2e1c0418992fc80f301bc665805102d6201c0218073040a003c6bf8069195a060c3e382d51af601e464688c508ca361419482131a5a345c14d923280f3003c6bf8069195a060c40087690ffa202402180791af2061c0838c69012a4ef203cc5a10b3e0322034c043100e096467f8041001e35fc3e3879d0ffa1e24404806f199601440b585a30b42167c08a874b012601a4039809d00f232346a1809518d2041c03f8d57025a078c6bd84571af20326257842c80ff01bc6658211041601fc68b8d2d122a35c2034c25919fe201c3c388050f5a01bc665816b00d203dc07880f91a8631a46bd812d00ce16dc6ab82f51b06095424d80c91a2d02760378ccb008201440b5807300f2350c04e8d71092a4a6c673409d820201bc6658c17022a05541998d571a5a0a6c38092331b0a084c68b4079842a082410b820f1aae34b46c28d1728a6070425d93c30f960c1c03c82dc808301bc665805102d606540cd819d19ce32346b884951a8603dc0398209042e083c6968d850082345a007c25919fe201c3c3806f1996003c656811509ee515a007c59f00de332c3fe8809055235e4021880704b233fc04e8ce70f121dc4402883f0f5a01440b581d1010a06046ab82331b0a088c03982110416085468b8d2d1a8607042e281fd10d20a0414d8d71191a06740aa800f01b10aa6291878e8447168c2ce806901ee03c46a18c6927ea12b412481d31a2d074602187fd013a074467382231b06010c3fe809d0a9a339a111c52d0812155426d940883a348ac6734187900e20140378ccb00a205ac2cf859d08ae1e04102807301de03ec6468d4312b225040f182231b0a34b46ab81d11a2d007e0378ccb0b3e1124223844b087e35fc6bd8d851af2061c086801f05ca30dc6968d57130a345a04ec06f199601442d185a102321d2c04e8097191a485c63442598b063622037d1cb19fe01bc6a183ed2562355a0e3c59319fd06661fd85bf092e4f242e281c71faa0c5a0afc3ed1aad04962bf8d8880df472c67f8125191a057c831802d19ce01bc0cc412582be33fc0928ce7032e00420cccd710332004210ec449043909562d1859d05fe0752119c59f0b3a1c0c10c84510be908762d0859d09ee10420b7c0f901ee35ec6a1821d05a905ae0b78cff02ca332c0b587d9195905be1198cad02c6332c0b791751afd08ce11987d9199508ce0b48d7f0b2a36220f7c08527e9070e0f785e2825f213c42281bd16a21b1c2d84027816a09540138ae115ba023c453885d06b22b32013c25505c6009c097808f114e228c42e875106b244b4557412f804e0b8c1198ab4804f0b8c05a82550cbe04bc31e80270386)) (q (ReplayFast.packedGroup 6 0x479423684c6805b19340164041803e077c2cc403d9746107426e40358112021c086810b16d900b6a1e8b0d019a533c3508089010e2d9a00fcb5507fe007c0168033943e011454d402d971206f4068801f97120e7c0de87330c9a2a0c1ff8a2b16aa2a5456d83711549005e16b80070ae6096c138401596523e4421f8f98802709242ec400f879a292a002c18308d50006000800500d63b7a002c001003e485c0008deb01ea00ca000c0171ee600147318001001e13d47ba8577000a005c0078f7300de398a007c0171ee6003c74780051cc604540b190d3026a247c226844908a2110c009877d1ee23db47bb8f6f092e1e242df815903323c64199832d1ed63d3c06582e51135000600b8f73001e3a3c0028e63022a058c02885231ede00b409a878300024dec0214001801e3a3c0028e63022a058c01681350f0e20f43c1880f002e3dcc2918f6f00e2150c00a8edf006a3d3ca688215041611647978f190802080412f8295000100d60388205030a00d47bb82170be23cbc08584530b0215dc7b68f7102863dd201ac185001e3a3c0028e63022a058c17284591ee223940dc8e311bd602a42bb8f74802b00b40078e8f000a398c08a90210362003c747889b032a067475b8f6b002a445a016c0171ee6001473184f502763dd200bc00f1d1e0014731811502c63634005857d1dbe01ac00b802d204206dc272879b0f3a1e243bf8871182e019c26b86df05c20d049598f4f0f924f0c18182131eed00b600b857d1dbe01ac0078e8f000a398c0b1803f00a24f5401680170afa3b7c035800f1d1e0014731811502c611042278f6f1eee40840db84e50f361e240268c16802f15f476f806b001e3a3c0028e6302c600fc028889b032a067475b8f6b002e12542b88f71000e3dd401a803d07da1d7483b80531e9e207c3c184e509f206240338f6d05ea117402094531e223ddc11280dd01fa12046f5403d8afa3b7c0078e8f032a3adc00b8f710882111c03040358412083c78c89211e21005e00794351135001600b8005006716047b84005800a3adc01a80e7002e042c00380ff1c6204146f5803d00be3dcc2268063011212bc7b78433006e003c74781a1010e00cc9bc9183050207ec78c4033802e00d40828deb000a3adc3b990bd0065018e0078e8f034204649cb87750f1a50e49c4821704123dbc7bb90171e31017e2be8016802b2d041538015000d00160028035a816005a002c0170a9a3dd4a288ba5037a022407f81051c6237ac240857d09ca003c7478f73000a3dbc84f84328067025c2c085771ee23dd424080f50171005e01984e5001e3a3c76f816500a201ac2ad8f75002e37ac01a850b0af23db43ab8f71088e25149cc879d103a06dc262819511360b1402f8eb6806b3dd476f806b001e3a3c0b28f730b3212dc01a94351d6e06540ab87670a46120c030cf6f008744f47b64035801e3a3c76f81651b1a002c718889b0ffe02540db879b0f3a1dc485e80db27ca02dc234866d090a08c430f909d0962110c29188dc802f005c7b88f75006616642858f6d08fa15140c18edf00d613940078e8f02ca014401a83f707f210cc7b74035888e103448e87c7040a207403a84c5020e0b1400340179dbe01ac01984e5001e3a3c0b285791ee600d40ab8eb7242e028c4f7889b27ae11d47b689ab0892005c86a40358af23dcc0848edf00d600cc272800f1d1e059402885231ede44f422a8f6d0866010c224803707ee427c0de80351d6e27bc800900708ea13247a7808b123a181c0f28b46806b3b7c035803309ca003c747816500a206541bd93d527061e7c102883700ee150c1a48f4e8067003c7478edf02ca01440198f73006a3adc0ca806b02ae4e0c0db85230f3a1e7c3d08f6f027642f43e388371eea166489e84551eda11242798b730a724dec1a48deb040a3d3c0848076806b00cc115800f00661664a1a889b002100ce0c18033187a3db2019c5791ee215c47ba847d088e010c2048edf00d6060c0078e8f02ca01440a2895f00663adc9e092d1032a3ddc08f8f6f0f46085c10684af0069017e8588f2e809b003c74793c3202e013201ace311e5e244478c401584123c62007d175002a003c01a8deb01ea14647b84035801e005490b801f8b0238c40778f70801f3dcc0078deb0fb200542bb8f751cc613d403c8eb71cc6045c0398f4f02ea007c7b780550886495c10a82111e5e0bb4788401f80f23adc08b8015020a01cc7a7817502f2485c032806124ae081410c86fb1eed003e0398f4f1ee605d403c8eb7002a05e40318f6f00ca056c3ec80350226398c9ed8f7100d2003c23f8f6d00be007c92b4069a27a52b2031c0791d6e025c01e80731e9e3dcc0ba80550886018c32d90770ed21e0c05c847500d213943ec8e63295a18145e28f1105ea1082034c0731e9e3dcc0ba8443007a015403190770f0601e475b922700d1018e03c8eb7012e01cc7a7801502f2085410c87d9003e3cbc7bb806303263dc203cc50d002901ce00a91e9010e3fe2031cf6d295a246a00ad2b100e63dbc76f806b1e9e05c403c8f7300ca01fc89e8269242e1f647b694ad1ee237ac00a8063078901fe0398f6f00f23dcc0328edf00d601843ec801480f301cc60f8f6e80e745d43ec8f7308863b7c02a806b2562005200fcf4f0422007a00acf731cc60054037c4f50456) (ReplayFast.packedGroup 6 0x11442f68021280a0ebc8db88a50fae0a0453783470b6a22bc0c586eb157e238c0a993fd0a6e095a024c0490e8e15d4066800b280a0ebc46a863705d60114375807b068e2ef4074905480f715d4066800b280a0ebc02291df0e8e2b42024c7470aea03340059405075e235431b80450dd630fc82a80cb1149002e3a38575008a1bac3888357001601fc06c807b0bfa036c1a583931e963d3453782e10092274c4e78b11187e198c82a85e1247a03144a888a5058205a40a9884f0f760a2a024c2e107260d2c02286eb0e221d1c2ba91df0d46012426a840909da306c20e889881b72e145cd8b9f068e477a06cc6cf0da62e6a03dc747008a0d5c03d80d910fa15ca06cc24905ae2e144a1834707b23c8203dc747008a002c0668249048619cc06c86b50d761c8c120838100f60c5a005c59d00160e4c5cd40d98e8e01145378dc106ae09242ba80d913c2036c296917a81b70d1c375871101ba2e345f9839301b61a8a06ed1b722f6229c29890dd1732075c61840db9e96139c7a440d98e8e01145378dc10aea107439d862101b2159406f830903ee174206cc3470dd6023406f91b7114a1f5c42794490ba6173c0f5899f06722e640a98af081a3229483740cd8e8e011430c40cb9592019c18540c9a1521d0203cc2fd00f103161de834716bd02e6730800c816f502c18f40b3865627ba057c3d5163d01a6338869d285e4054034403f801e288a017c6810d120c5a00cc31d045a14fa002c0af05d601cc00286a1135e00640c1802f010e4f1c002881a805f01d41588af28057058c01f401985d601cc00286a110ca4f1c18f4005816e0bac04e80af000a4864283838112ba2b9a002c02b016e02bc0c182eb013a0014017895f0a8a02cc03a4005816e02bc17580730056006404e8a47278e0c740ee800525861284000875713ae2a6200cc121007211c4175809d000a060c0598781003102ce16782d3016500ae05782eb013a0e049e3802b063902de175831f013a4f1c057c07d00e70bac03986870d1e02bc21d838080e702dc2bf82eb103601cc732901d070202e41899467018a000400383eb12463b2c1278eec818b060422d84d1286a1cac2fc40b986463994a1a949f07b253dc80a82ac80e715fc175868b0d0613448ac827700e502de0868ff904ba176a058d10f02060f4c07140a182420284112831e815f0bac087809d15cd02a610f821b0639027611487fa812f07345594095a7c645aa049ca7f09e22a0a03fc3bd14dd01e61d5800080ef07b42b44073a58251f41758573048e25ac142403f80a200fc57a4071829204ca037c21704123c72035c2d128fd01a631089e8809b0e540264067929a4bec56b40659c6a3b6a031c3151535011e02394be80c31d5c546405386e624ca027c3e90001011e27a8b30804b52a4570401382560e42007c56308da41e40078a27146228845128013145613248bf9407145a50ac51786cf086e269c45390dd10b21704372866f1451004e0078a31144219a42b18a2720f211b426d8013143a06445168639251210ac2f2947b114e1024296885d281219e404284b727e1004e0078a310022289c1b083c9009e28bc36a82fd0d2d003e00784cd0832105c327856320f211b426d84c922fe501ca7480b1002250ac9fa93f7010e02141a68fbd0af6004c0de8025251e2d8c0578aed0771004e0428087001a0eb400992fd03d2401c43a843107da0bea007d07908da136c2b1800f0ca63fb42b7804f11aa073c1bb857f200e07bc924400f801e0e5c570804515b1003e023800f008a2b8411b8aab0daa197c81e400f808e2afc56d8ad90dea05dc007404d8e920002023cacf008a2b22007c64513a1003652e800f149e003452f802714b619343a3856116161ad4365940714a6295c02684710816190c2ce8a610dd6009c52d8a5108d219a43888a5509ae14c43328a59008e10cc9f785d31f66212c4298faf105641443b0882923022e041b28331023606fc17484ff0f0a019a026c00f149e003452f8561004e296c52b86430b3a501c5298b97070a1d1c3268a5114c21fe452a84d70a6200443328a590cde1bb41bb822f0fd22932007c00d14be2944530846d0ace295452e804d14b64a2400788a7149a21643858a59008a2864178823f074224145e4404d801a297c52e856708da194c5288b0b0e8e501c02987f8801f13ec52e400d94aa294453086f5001a22d445c800f14a6018423a84d920f2013452e84090316004452b84370c82229c45288a31152437442787510f2e16bc38b8a4b0bda17ac2ac83cd02a64a0c42081af07be2be2030ca6114a219a45278647001a003c529846914ba4ebc1c2904311461d443669065114e206486e855d02da0c9c04081910ca208fc00893750396018403d843b074e19bc2b9918f14b101860088a51149e11a453081610ae6295c0b3847d0b65003e5308a5d086e2294427827f165500365308a5114b6009c52a904311461d4452e86cd29e200345298b5314ad00365308a552086228c3a886cd29e2229c42e863b0cd213942ac801114ae2104007947b085649ac27885370a6a12f409b800c80a7014c2e6405fa8560ff2029c46d14c2153421b88a710b2014c0188b970e8e2c549fc83a1018a0ff2029c6e114ae153435a84c90c9e11b425189b5273a4fbc52c86e514a901363668a5c8087))) (q (q (ReplayFast.packedGroup 6 0xe5c4e586a10c4e28c419083810ca25374a33866f006a04ec0518952813b046c0628395001a24341cb8a31023e0e14011809d000a0b4c40580b6813b03141ca800d070a046c486809d159e2b7c56d8a750a7e1bc41a387e68263031456f86cd026228c401182b3057a2b6c0aa8897109e169c38385d31dde19bca7b4131a2920e5c15a90f6804704c42ba810f15be0314555813d20f2003c32784d908da2b3c0c594e907a244f40088641028a15cc06b836d15120e8c33780231dde38f209ec13109b6043c0628adf0d9a23ec54d8a750de2076c1a38ac5151200441dd813d02a600341c882890dfe28c42da9149072e424444b889d04f21f5c427875505820afc38485d50a6a0b9a0aac387018905262728adf018a29d44df8f590fa2220c1ce875106bd026653a80990ce219440a48651018a2a6c32382cd0ce208fc36c83950e32225c44e87cd109e1d5490481cb29c24ecc13990a5075e49bc56f4145821e03143448681028a047c1ca8149855e00320a2cadf0ba6031436a9101058e225a046c66f21c2173c89e808c82873a843778e9c827f44348418508803b0bac00e413787aa100c1ec4135808a039a099c3d5017e0e7402d400b8016258a026c00b009900960058024825f002c0bd412d80162722095c00b0669049600587a88243002c4b0411f801620c208dc00b111904660058bee822f002c4fa4115801627e2089c00b11e5043e0058748821b002c4b3410980160eaa082c00b1769040e0058c0881fb002c56e40f58016311a078c00b180103ae0058c0c81d3002c5e940e7801628ba06fc00b14e503760058ac281b7002c54340d980162ada068c00b155103360058a988197002c56c40c580162b8205dc00b175902e60058bc6816b002c601409f80162dda04dc00b1755025e0058b4a8123002c566408b801630a203fc00b075101ee04888d705b20e0c238847305e600e203cc00b05f9018600f806080cf0214045855f09b6151c13e405f80160eb202acff123921662028d43527fe1662023c00b00f1010e70d85231c2d00f601f8a1e806f0154028852a805b012456b402395562b542148ac48043009c546401f808e52fc5198f9080170084a03805f007a008c01b806700f6002c2b0802d280e007c03f85991746454c211804280ff00b400f90f512b64c1c021c27f0085019e0058561172e501c01e8023006e464c2c0806700f72a345478011152e0d2c2dd4067805a193400f898d00220e94058806700f6120c7228995033e2cd47c0407b9b92067c0cb8ded06e6374a033ce3b033e065c7bc83731d790086010805e80870c6c6f48f5a804300dc011803d004200440198ac914560f9455f8aa51f760f0c9764033804e00ca020c207156500f60058561003e0032011c00b0ac2007c006800b0ac200dc32a902b0046158400586550e661ce41d0803d00362a9c35880bc807b484c00d40238caa1ce41d08733003e2a345298aaf119a234455a801b016a008a01bc00b20823fb42b0801f0ca611b43fc92dd29d2010401e807b008648dc2638373031e0ddc2c0803703ce00340088667002e056c89386730b92019c596404380821584329800b08da1fe47f6804300f752549fa93f712ba01f2020c6530ac2002c23687f9031641047f6904d003e242402182650cb2003400d85a706d500860058561003e1074a0386e11fda21ec2498021200e20b4020405f8016158400f805f15363fb411c405f80be009c56d405f8016158400f9407047100f62b08b0b0d72002c8bf805f287d00865d2803c8017027c005874715ae008415b4049804e2a5a010c00b0e8e15d41ff8ad700420e8452e8a71150a13a4008402193e6002c3a3857507fe297456b87111cd629c4560808f15960aac55a400b8e8e15d403f802100160ffc73580d9156629bc55f81770a620312005c0210e8e15d403f800b00922d1403d8097061a2cca04bc6eb001600843a3857500fe012403d8b27298222941e08851144e1b3c2d487d707821bac3888b3b09a6025c293407b944e2cec03d8b3301a20b841de86cf0dd61c443eb884f09a60b2474480978a3e2d7203dcb4516760ef4513834723be0a0436789190dd6235445782eb0c6e062c5728b5d20de054c9fe917b114a16e40b981b50a6a1f5c2f682e680931d1c00584ab004315d403f800b0042025c1db8503144e17944c788a50dd601ec097804880f70edc2818a27131e1bac03d89b105be53b40e240978042076c2ba807f07fe19541db8a6d234217948d2837f04762dba010c7470aea01fc0108bd700360ffc1ab8bd70d961aec35c86b51cd6195432e8b79047e463496e83af234a29b41a380c50a0214b41ec85d3129a025c33985cb09be3972010c00b144e026c0108048813715d403f800b144e17944c786eb037a370401085032502229c45283010b4a43741858b9d168501fe03f85750e522354730800b130d01fe393857500fe076c1db809b0172484c05d8a688137541403fc72700161d1c2ba807f15060bc4515407f8e4e002c2ba807f05e2286c13f83bd09e2289a03fc00b14c601fc05c8b2e80ff0ef41a584f114fd01ee5138049a502143c27840218786129a005c747008a03340058385073e29bc006809b1591002e06680450e8e15d40058049280a2b2436783af11aa18dc17586eb14de0f648db917b0b72) (ReplayFast.packedGroup 6 0xb20b4d4970059059e313802c82cb53740164163956200b20b0c47b0059057e4e5802c82bb19d44f6415b85a200b20acc9c50059055e33a91a282ab22cc016414fa93e00b20a4c403005905161ed802c82875074016413d874e00b209bd467005904c6a17802c825f406c016410f8cea043a096c6930059047e345802c823719c401641098cde00b207dc651005903be33a85fe81db0b3401640db8cea181a065c4d1005902f6267802c816b1a8401640af8d9a1b6452e40ab8bc604c200ec3270039028600c938c805b2b5c537802d0196004455288e311ce2b6c8cf88ab0eaa228c3a888a5109e0f343788019068e20e42888009836a0022016cabf005a004456d80cb0dae422c45288a3105e1d448a4912d01422a547ff8aa515a21bf4537402d8ae62afc0088aa501ae2b6c00883cf03c2228c3a880cb225a135c36b8aa50dea0f3c0f088a5105e00dc4558755114e20643e0866b0196238c00c88cf148218443078291005a1232050c03d0195027606e815301bd026e04d80b50f162a3a04ac13b0101024e7bf8f7a80e3199c922807080f3050c1e5848308fa373203bc5e3007901b600c800080b700644cb404182ba0a4a01fcab902922b12004c6690d9a2d7c3838aff1f6e085c00488410ab100f601e8a23001e28c400c8297145a4ebc3348a20807b28c400c8011007a155c01f8a8f16924fec50d403f80220f0c00c803d0dae1c643078611132e11b47dc88a7114a1f04413882f109e28ac51280631442136426b8403145a10242b985bb0a6222545c08f2b02ce0ae41a584ff089e03ec015403d946222447d78011078641a48458b4e805b0ae415d84b5088242ca00ec05f000100660318395001a00f4799818b071624341c2915d075e004400c8041211622a43cb8059114e437402d88a5109e1f5c0c7801d0dd200b456586cd0dfe0f6453685b505024ff40a9944922f60d1c19c81b50a6a0834173402d80c60e54006803d1e66062c1c5890d070a45741d780110032010484588a90f2e01640c7801d0dd2190436a803f005a054c53885eb0b7100b600883851e66063c00e83af031606a41f486ff07b252447ff827b005a05dc29a8b5e80b306cc0a781a8807f0e140318395001a00f41c5890d22ba00fc1c28063072a003401e838b121a457400c80410022422c454879711561d5432080591e66063c00e806d114e437402d88a50fae1ba40c5807713621ba400883af0dfe0f6453885b505024ff40a983e905cd01de1c28063072a003401e838b121a457400c80410022422c454879711561d5432080591e66063c00e806d114e437402d88a50fae1ba41d78ad70b7a0f64537828102a60d1c173405980223ccc0c7801d0dd20ebc0c581b527fa06ac07780ed07ea016419e8a6f0512089c09b406d8c82229c86e8f33031e0074374915d075e00fc03685b928ea2b5c107885480db17b42f48ad680b7138446d4019870a3ccc0c7801d0dd22b3c56f8023013a001c1f583e700322b6c01a80048033179428281cb03ea006404a8efc8083018c01e8395001a0e141c5890d22ba01b455f803f8ca2527c157403d82760e5c5128a310022422c452884f007e00f40208a2d1eb2286a01fc385072e018c1ca800d071624345188011144a422c452884f11461d44413805b007e1b5c8968a1f09b228b4204809280b715ec2be8004807f0e14031805b072a018c00681bd072e288c8a1913d0812124c0a0803f052e28841c5890d146228941c280112116229c42c90dd0102063c8358a2d0d9a01dc01c8415144e16cc37285af039628a42e9831d12ae023203bc397145a1b341ca8063001a0e445188a250022422c452884f070a4b0450d83d90dfe51240fc929680cf18ec31c8090807b139451580270079018e096801b803601e405086eb076e0e2c27786cd00ee019c30c89a10cd2450432383d100c50286615807980362b7c55380bd076e0e2c8c088a30ea2440456540778036244c00d857307660e2c1aa811b00ee22448df855515f6229441786eb2776062c05e80790c8e0c5483c826080f3190431d8531159246645508fc905061afc2cb8ac680ef006c1c58573003608d433587eb14e1019e008806714620ed400d838b017a422c4518751008e04241ea8a2d0af63edc7b485310079019e008804700360ed41b488a30046422c05e401b94f2036c00d8a83150a1b3403b899711223ebc05e90431511006e0088a8515121bac53c94df11461d4445388190cd2036c366801b00ce29dc234912d1f6e419453d83850aaa02f40f680790ca202bc2b983d701ae12d42148a810cde02ac53183251725019e5448a79017a036c82188a30ea2019c8808a7e80cf29e405e8a85208622944278827070a04bc48680db0d9a45fc26c8409012629ec033907908321e9400780a1018601d2049c5311656135c3f184fe80ef0e2c1268675068e01dc049811e804b009455c41319f8a297208dc235078e19ac39f40ff9df64dcc7c040b782a60d0c74640a59eaa38bc0d38e8c80ff017c0058000806b008c0038adf018a00d400683950696000402f807f013215cc00883bf026100d656f8c2b0362008c00380c515be1b341758035070a0e745189149056a22742b98755048602dc09090a320e6405407f940b014902de1218383075e2da453a403585d6008c062800100e6)) (q (ReplayFast.packedGroup 6 0xde1ec83d5048605dc096808c8057010c07e804300560362019cef3090211f46eb8eeb242e44f4392402b8066046401389f30022010c1e18741114a213c41788a71032135c29885bb006e3ed41a7835101a2213c44a882f0b8e11145c0853109ae4fec36888270cd20a0c04d810d01a600ac3ad84ff107e102c2f94043804e27cc2bd85830afe00441e180190e822294451882f109e1d4403580a100ee3edc31b8009151a2a3c53b84d70a622e042e388950fca053421285d30316163c0d08043023a068c152818d015901ae4498033804e27cc00883c30e82228c3a8803300320a3a019c02713e600441e18741114a20bc3eb88a7103243742bd85750b0615fc03580d900220f0c3a088a5109e20bc41380dd27f600cc33480ba80d70f0c4f980f11582022c07581150172045c26b866902a61e2c37e80d30a6614bc03581ff0bed01ae04580f11f6603d2019c3c30a6217ec27e8b81112a2cac77b8f9d0b56112c1a780f90055009e0118012804b018c803800900be0202009c0130276004401380330b32018406590830cce03fc3ec80250926018c0048035837a01fa019c013014604ec02681bd092605fc7b08034804f009c05184db0b02004c09d8063018a2b1454d80091462029c3ab913d00d61424019810b02bd01ae28683730f5600041cc825300d6001a019c0a30b021424238816328162d92013c0130276166406580630012009c0408033027e00fa019c011132a24cc11e8024804f060c1b98ed50001004e2bc857d0af604ec008803302d6009c0388061210642c4044808702ce02d40b781690b86018c06280130039018603d8062804f15ec2bc803302d615f409d8027242e00b40238509014a1d5c54d4047809a011c0908004804f15ec2bc803302d615f4008804d004e011a019c5790afa15ec008806102be02540198070812b445c071850912b900ce2bd85790afa0044019804c80c30044450804d00e200ce1eb8027a2ea001404a89328043160c2c0857d0aee028c01994510a1a4efc0548061227a00240ba8125000e02bc2e98021142e009c5474021804a008432e81190f561bd439e88a7114a21744279279112a120444980f0815f25cc0c0828d09ea0082054cba30b0616042be857700664efca28806127f2106a019cba3015e028c2bb857d0b0600448e580a9183a310c4d183d51e6600ca054c01f0041028e051857700c615f42c080090b0602a45d191cd00c202be8a59499180d02a60bf81231ec2057a052c37d0546154a051c5830b0215f42bb8ba3277e51442118060812b04841b9816b07ad01f60088a75211629aa03ac0df00da29d4039c063008a07c4006839d007901760bd803c809b0134031402d8c4a09bc0164051807a039a026c00900fd00b6887815e805312dc0148ee0801300b40068011009a008c02e8c1113e61d044518751114a213c3eb827f00a2052c06f8a67118222f400c929d01922cac004405d81fa0544538405194d6054406e404d80ba15cc016827f06ae04ec008800d00ea06442a89063027a3a3404e805100e6457c0264051a7a6420c028803912b901d6016827f06ae01742b98011012a3ad41c280751dae065c0ca8e2f061e3a3203ac27f06ae00440068581239605ac746809d015e092c56f8a75016e2b12039ce2f1eaa02940d2819f1d6a143476b405d805a09fc14089db07b20302024c0fb047e0dcc21d89ef028d00b611f8f33073a4074024810f01f601cc03a8165026e453c90b807d02e204c406a805d017e1f2c016407d847e0e740a7901c80eb012408780ed00bb08fc1ce87d480930e74024805d00d7202c7b0817f0bb501761ce800100924f8c02e8ba30022160403580db1252006404e406b81f605e202ed1e90fb2176a024c39d047e40741758f3307b2012416582a10a7e15441354049847e0e7480e8005075e0bac02e9217009101761ce823f203a017437f813280bb3ccc831839d000a001c11f901d07b2004417586731fee02a402e8157124a19dc2bc879080bb0e74002823f203a0ebc1758f3300fa02cc024c97b004e019c0248a9103762a6a01cc57b0a8a151c0728187007201ac0ad80b50286042402e403981ca06140518551030e485c2be85470a8a15ec008855d018e01c4061887f0cae105c03a8063031e0de401c901103b20722072c57d0a8e15142bd80110aba139412480f70aa2491408380e50222062409f90b102ba001c13a89690396169c024802707da141454841898f220e2423c8481186a266207bc57d0af6004407b857b0a8a151c284862b00d611cc09f908702ba15f42bd801122ea22fa083c1870afa151c2a2857b002215449228111020e04fc858815d125225a40ce915f124d041e0838010822301ac07d813d02b602d431691170221061e2be857b0022485c0c28107a48a099a063d2170af600442be8185248a1e4405180c7020e001c33b815d1249061690b857d0af6004407bd175126503ce07980f71bb1060e1b980728303210c05a417b858605d4003402d8f8600b2046c08d005900d601a802c81330264016411d823a00b2034c069005905e65b6802c80e701cc016402f805e00b20bbc5f900590016002802c816302c4016404d8cea0132035c06b0059005e33a801682eb19d4a454171864200b20a3c147005905be839802c82db19d417c416b87c6) (q (ReplayFast.packedGroup 5 0x2c2bc895b12ba002400a80710036011c499401b82fa1524094846502c500562bc802d012a420c0708553023601ec01886bf16820a9c9db85d102b1002e0028021004a04ec00180110b3202f40059217286a00b402a80b102c209a403d8553054e047c003914b061e01bc07980151d4a02747418ea71d3e37440b984f307c1002e0018005027600842cc802f0fb2000c0128005027600842cc80bd20c61a942a99499003e0362002c003004e004400283c3005100162be85790072006c00080050015006e2be801100360dcc8ba8509005a00aa00dc5790afa04ec008806100e242c400d80b48053136c012813b0006009c0088033036216044f980090e8222a43cb80352816021c085804d02be02d40de8c072286062c89e87cf035600dc1b980290076040a01bc2eb0a7d00d6004813b000600d424940338276000c2cc80cb027e08f4017c003002224cc3338049008d00960018027004a00640008011078604ec4f980090e8200f445288a303861924417875115821c6405586cb0d5200a4296857d0af214a40a6802b027e006c08080b48057014c03840298022124c8a187d9028244f404983730a121894315802d12663d8409740258032004401383c313e600243a0803d1146070c3a888930e39006e2a285790072151c2be84db005a04fc4ac80950a12021c08d8169009a011c1c885c30105000e001802713e600441e180190e82228c3a891010036002403b8aca8007034401380110006015c031800901cd000e014802701fa009407480030209009601480270cd200444f994df114e2064012802b11463f041e18033096a04ac21280fd11521e5c452884f0fae15ec2ba85830afe08f4017403388ce11a4284809f14ee062c09e9163012d00a6013802501fa27cca6f88a7103219a4015857b0aea160c2bf8029037a124c8a187d9227a00cc25a8469019900ce06e80110786537c4548797114a213c3eb88a7103219a4066802f8852109c00880d3005e06cc089809d01be0d1c16482e706721aac1069448805f00440d689d90a4600ca014c009002200ac2ba823d04fe0d5c02f800b013a3a1a012c011004e27cca6f88a50fae00ac2bd85750afe035c017819b004a08f4008819f019e15ec2ba85830afe00a400880dd006e010a014c0cf005204e2021c00d236a037a012c4db227a144c28a81bd0fb215cc08d80cd004a01e40428144805f03f4013802b00220f0c2bd85750b06010c031800900be002c0408ed9253a01942a88379005d010e067857b0aea160c2bf81bd228644f4770803789b602fc0de849302820f6437f80370b860a640fc81f700d20b6c1ae915f0d81) (ReplayFast.packedGroup 4 0x1100020314031800901ce001400a800308da05242b940018032001c124801100c6000400289f300063094007846d114605243a8857323ce002a003c00900a10006002800700c60004796809907b10006008800514ea0eec0288023003200040068897113a213c3aa8adf007e1b3474483470a5a0fc40d881550025003632480a115bd001e00480230039001600280c5011e22943eb801101ba010c0318361000a031402282f5021e04d41ce800107361fb400880dd011e22a43cb83c31e66062c02c809100ce22943eb88a710ba1bd40898075013a09b40da83eb009e098c19c85e700950016031810f00da007c1b98005073a005c028805d0586001c077829f00810016002801b0022003491f88970fae123a00fc10f00c600140368011003e0bac0938375001a29d44bb8318803f018c008810f003e0084796801700a2017412182c30706001c077922b1f7a05b43334021800a006c00f8ab90dae016c44b87d7093a004200fc01b0022007c006923f112e22443eb8faf236a01f200fc0630022043c796801700a2017412182c30706001c0778fbd0cce040409f401b958a0016087800480130024031401580ae03440e18aa68017288c02b8a9c800b01cc03640038006004409d80050042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32710 : (runProg 6 (evenMask 217) (s32710,get4 s32710 0) p32710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 63] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h64 h78 h91 h96 h109 h111 h112 h114 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u107 := (R u112 (R u111 (R u109 Z2428 109) 111) 112)
  have u103 := (R u112 (R u111 (R u109 Z2429 109) 111) 112)
  have u127 := (R u112 (R u111 (R u109 Z2430 109) 111) 112)
  have u79 := (R u112 (R u111 (R u109 Z2431 109) 111) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s32710 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z968 u91 91),(R (R (R Z4737 u14 14) u78 78) u79 79),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u65 Z1698 65),(R Z5705 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2715 u114 114),Z6906,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u68 Z166 68),Z3858,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1129,(R (R Z4821 u14 14) u78 78),Z1129,Z1129⟩,⟨Z1939,Z6038,Z1939,Z1939⟩,⟨Z2890,Z7198,Z2890,Z2890⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4048 u14 14) u78 78) u127 127),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1305,(R Z4992 u79 79),Z1305,Z1305⟩,⟨Z2161,Z6310,Z2161,Z2161⟩,⟨Z3066,Z7502,Z3066,Z3066⟩⟩,⟨⟨(R u68 Z586 68),(R Z4478 u107 107),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1498 u125 125),(R Z5309 u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u112 (R u111 Z2489 111) 112),Z6550,(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,⟨Z3415,(R Z7793 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3692,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z4757 u14 14) u78 78) u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1763 u114 114),(R Z5782 u127 127),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u117 Z2737 117),(R Z6958 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3881,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1164,(R (R (R (R Z4853 u14 14) u78 78) u103 103) u114 114),Z1164,Z1164⟩,⟨Z1970,Z6106,Z1970,Z1970⟩,⟨Z2910,Z7279,Z2910,Z2910⟩⟩,⟨⟨(R u65 Z418 65),Z4190,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1338,(R (R (R Z5055 u79 79) u124 124) u127 127),Z1338,Z1338⟩,⟨Z2197,Z6382,Z2197,Z2197⟩,⟨(R Z3184 u64 64),Z7634,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z716,(R (R Z4542 u103 103) u124 124),Z716,Z716⟩,⟨Z1535,(R Z5414 u127 127),Z1535,Z1535⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6626 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3472,(R Z7839 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3745,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z4778 u14 14) u78 78) u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1825 4),(R (R Z5854 u114 114) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2758 53),(R Z7026 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z264,(R (R (R Z3991 u14 14) u78 78) u91 91),Z264,Z264⟩,⟨(R u32 Z1196 32),(R (R (R (R Z4873 u14 14) u78 78) u107 107) u124 124),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2053,Z6170,Z2053,Z2053⟩,⟨(R u121 Z2938 121),(R Z7391 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z482,(R Z4272 u103 103),Z482,Z482⟩,⟨Z1396,(R (R Z5101 u91 91) u127 127),Z1396,Z1396⟩,⟨(R Z2267 u48 48),Z6450,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7684 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4600 u107 107) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1562 32),(R Z5501 u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2646,(R Z6699 u64 64),Z2646,Z2646⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3801,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1103,(R (R (R Z4798 u14 14) u78 78) u127 127),Z1103,Z1103⟩,⟨(R u68 Z1862 68),Z5974,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2810 53),Z7126,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4032 u14 14) u78 78),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u57 Z1239 57),(R (R (R Z4903 u14 14) u78 78) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6242,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2978 121),Z7454,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z546,(R Z4354 u91 91),Z546,Z546⟩,⟨Z1447,(R (R Z5164 u107 107) u127 127),Z1447,Z1447⟩,⟨(R u112 (R u109 Z2377 109) 112),Z6510,(R u112 (R u109 Z2377 109) 112),(R u112 (R u109 Z2377 109) 112)⟩,⟨Z3357,Z7723,Z3357,Z3357⟩⟩,⟨⟨Z911,(R Z4686 u114 114),Z911,Z911⟩,⟨(R u32 Z1611 32),(R Z5663 u107 107),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2674,Z6827,Z2674,Z2674⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3642,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z976 4),(R (R (R (R Z4742 u14 14) u78 78) u79 79) u107 107),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1712,(R (R Z5723 u103 103) u107 107),Z1712,Z1712⟩,⟨(R u53 Z2721 53),(R Z6916 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3862,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1136,(R (R (R Z4825 u14 14) u78 78) u127 127),Z1136,Z1136⟩,⟨Z1947,Z6054,Z1947,Z1947⟩,⟨Z2896,Z7239,Z2896,Z2896⟩⟩,⟨⟨(R u68 Z373 68),(R Z4130 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1317,(R (R Z5018 u79 79) u124 124),Z1317,Z1317⟩,⟨Z2176,Z6326,Z2176,Z2176⟩,⟨(R Z3075 u64 64),Z7512,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4492 u114 114),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1502 32),(R (R Z5326 u91 91) u127 127),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u112 Z2493 112),(R Z6565 u64 64),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3422,(R Z7802 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3713,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),(R (R Z4763 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1782,(R Z5786 u124 124),Z1782,Z1782⟩,⟨(R u117 Z2742 117),Z6982,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3885,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1175,(R (R (R Z4857 u14 14) u78 78) u103 103),Z1175,Z1175⟩,⟨Z1974,Z6122,Z1974,Z1974⟩,⟨(R u57 Z2917 57),(R Z7292 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4210 u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1346,Z5071,Z1346,Z1346⟩,⟨(R Z2212 u47 47),Z6402,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3199,Z7644,Z3199,Z3199⟩⟩,⟨⟨(R Z728 u47 47),(R Z4566 u114 114),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5429 u91 91),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6646,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3491,(R Z7851 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3763,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1076,(R (R (R Z4783 u14 14) u78 78) u127 127),Z1076,Z1076⟩,⟨(R u4 Z1833 4),(R (R (R Z5861 u114 114) u124 124) u127 127),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2762 53),Z7068,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z277,(R (R Z4002 u14 14) u78 78),Z277,Z277⟩,⟨Z1205,(R (R (R Z4890 u14 14) u78 78) u114 114),Z1205,Z1205⟩,⟨(R u112 Z2070 112),Z6190,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R u121 Z2945 121) u125 125),Z7401,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4291 u114 114),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1403,(R Z5135 u124 124),Z1403,Z1403⟩,⟨(R (R Z2292 u107 107) u124 124),Z6466,(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨(R (R (R Z3312 u96 96) u124 124) u127 127),Z7692,(R (R (R Z3312 u96 96) u124 124) u127 127),(R (R (R Z3312 u96 96) u124 124) u127 127)⟩⟩,⟨⟨Z859,(R (R Z4610 u107 107) u124 124),Z859,Z859⟩,⟨Z1569,(R (R (R Z5507 u91 91) u124 124) u127 127),Z1569,Z1569⟩,⟨Z2659,(R Z6730 u64 64),Z2659,Z2659⟩,Z3563⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3823,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1114,(R (R (R Z4803 u14 14) u78 78) u91 91),Z1114,Z1114⟩,⟨(R u53 Z1874 53),Z5989,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2820 53),(R Z7166 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4036 u14 14) u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1256,(R Z4921 u79 79),Z1256,Z1256⟩,⟨Z2138,Z6254,Z2138,Z2138⟩,⟨Z2999,(R Z7460 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z555 4),(R Z4362 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1469,(R Z5189 u127 127),Z1469,Z1469⟩,⟨(R u112 Z2385 112),Z6526,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3375,Z7736,Z3375,Z3375⟩⟩,⟨⟨(R Z916 u114 114),(R Z4697 u124 124),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u32 Z1618 32),(R Z5669 u124 124),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2679,Z6835,Z2679,Z2679⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3651,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z984 4),(R (R (R (R Z4748 u14 14) u78 78) u79 79) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1736,(R Z5759 u107 107),Z1736,Z1736⟩,⟨(R u53 Z2725 53),(R Z6931 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3873,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1153,(R (R (R Z4843 u14 14) u78 78) u114 114),Z1153,Z1153⟩,⟨Z1957,Z6070,Z1957,Z1957⟩,⟨Z2902,Z7258,Z2902,Z2902⟩⟩,⟨⟨Z384,Z4150,Z384,Z384⟩,⟨Z1327,(R (R Z5043 u79 79) u114 114),Z1327,Z1327⟩,⟨Z2182,(R Z6346 u64 64),Z2182,Z2182⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7530 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u109 Z645 109),(R Z4503 u124 124),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1509,(R Z5369 u103 103),Z1509,Z1509⟩,⟨(R u112 Z2497 112),Z6578,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3430,(R Z7811 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3721,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),(R (R (R Z4767 u14 14) u78 78) u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1790,(R (R Z5803 u107 107) u114 114),Z1790,Z1790⟩,⟨(R u117 Z2748 117),(R Z7000 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z3980 u14 14) u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1181,(R (R Z4863 u14 14) u78 78),Z1181,Z1181⟩,⟨(R Z1998 u47 47),Z6134,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2927 57),(R Z7306 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z456,Z4236,Z456,Z456⟩,⟨Z1353,Z5078,Z1353,Z1353⟩,⟨Z2245,Z6414,Z2245,Z2245⟩,⟨Z3204,(R Z7659 u64 64),Z3204,Z3204⟩⟩,⟨⟨Z758,Z4574,Z758,Z758⟩,⟨(R u32 Z1554 32),(R Z5471 u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2582,Z6666,Z2582,Z2582⟩,Z3500⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3780,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,(R (R (R Z4788 u14 14) u78 78) u103 103),Z1088,Z1088⟩,⟨(R u4 Z1838 4),(R (R Z5870 u124 124) u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2783 117),Z7084,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z289,(R (R Z4011 u14 14) u78 78),Z289,Z289⟩,⟨Z1221,(R (R Z4894 u14 14) u78 78),Z1221,Z1221⟩,⟨(R u112 Z2076 112),Z6206,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2949 57),Z7435,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z505,(R Z4303 u124 124),Z505,Z505⟩,⟨(R u32 Z1413 32),(R Z5144 u103 103),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u111 (R u109 Z2336 109) 111),(R Z6489 u64 64),(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨Z3331,Z7699,Z3331,Z3331⟩⟩,⟨⟨Z885,(R Z4678 u114 114),Z885,Z885⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R Z5541 u103 103) u127 127),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2665,(R Z6763 u64 64),Z2665,Z2665⟩,Z3570⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3829,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1119,(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124),Z1119,Z1119⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6002,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2836 117),Z7177,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4040 u14 14) u78 78) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1279 121),(R Z4948 u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2145,Z6274,Z2145,Z2145⟩,⟨(R u57 Z3003 57),Z7470,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4382,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1475,Z5204,Z1475,Z1475⟩,⟨(R u112 (R u111 Z2481 111) 112),Z6533,(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,⟨Z3382,(R Z7758 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z938,(R Z4708 u127 127),Z938,Z938⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5693 u114 114),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2684,(R Z6868 u64 64),Z2684,Z2684⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3684,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z990 4),(R (R Z4752 u14 14) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1749,(R (R Z5778 u114 114) u127 127),Z1749,Z1749⟩,⟨(R u53 Z2732 53),Z6940,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3877,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1160,(R (R Z4847 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1963,Z6086,Z1963,Z1963⟩,⟨Z2906,(R Z7264 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u1 Z398 1),Z4173,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1333,(R Z5049 u79 79),Z1333,Z1333⟩,⟨Z2186,Z6362,Z2186,Z2186⟩,⟨(R Z3180 u64 64),(R Z7596 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z708,(R (R Z4529 u103 103) u114 114),Z708,Z708⟩,⟨Z1518,(R Z5386 u107 107),Z1518,Z1518⟩,⟨(R u112 Z2506 112),Z6606,(R u112 Z2506 112),(R u112 Z2506 112)⟩,⟨Z3467,(R Z7826 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3729,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1043 53),(R (R Z4772 u14 14) u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R (R Z1816 u103 103) u107 107),(R Z5812 u107 107),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R u53 Z2754 53),(R Z7008 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z3987 u14 14) u78 78),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u32 Z1187 32),(R (R (R Z4867 u14 14) u78 78) u127 127),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2033,Z6150,Z2033,Z2033⟩,⟨(R u121 Z2933 121),Z7365,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4254 u91 91),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1366,(R Z5092 u91 91),Z1366,Z1366⟩,⟨Z2256,Z6430,Z2256,Z2256⟩,⟨(R Z3208 u125 125),(R Z7666 u64 64),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4582,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1558 32),(R (R Z5495 u91 91) u114 114),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2634,(R Z6685 u64 64),Z2634,Z2634⟩,Z3527⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3789,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1098,(R (R Z4794 u14 14) u78 78),Z1098,Z1098⟩,⟨(R u68 Z1854 68),Z5958,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2806,Z7118,Z2806,Z2806⟩⟩,⟨⟨Z302,(R (R (R Z4016 u14 14) u78 78) u107 107),Z302,Z302⟩,⟨(R Z1232 u96 96),(R (R Z4899 u14 14) u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u57 Z2093 57),Z6226,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2953 57),Z7444,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z517,(R (R Z4326 u91 91) u103 103),Z517,Z517⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5154 u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R (R (R Z2370 u14 14) u45 45) u48 48),Z6494,(R (R (R Z2370 u14 14) u45 45) u48 48),(R (R (R Z2370 u14 14) u45 45) u48 48)⟩,⟨Z3351,Z7707,Z3351,Z3351⟩⟩,⟨⟨Z891,(R (R Z4682 u114 114) u124 124),Z891,Z891⟩,⟨(R (R (R (R Z1604 u79 79) u91 91) u96 96) u127 127),Z5582,(R (R (R (R Z1604 u79 79) u91 91) u96 96) u127 127),(R (R (R (R Z1604 u79 79) u91 91) u96 96) u127 127)⟩,⟨Z2669,(R Z6792 u64 64),Z2669,Z2669⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3837,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1125,(R (R (R Z4815 u14 14) u78 78) u103 103),Z1125,Z1125⟩,⟨Z1931,Z6022,Z1931,Z1931⟩,⟨(R Z2880 u64 64),Z7191,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4044 u14 14) u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1296,(R (R (R Z4963 u79 79) u91 91) u124 124),Z1296,Z1296⟩,⟨Z2154,Z6298,Z2154,Z2154⟩,⟨(R u57 Z3013 57),(R Z7482 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4414,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1487,(R Z5266 u103 103),Z1487,Z1487⟩,⟨(R u112 (R u111 Z2485 111) 112),Z6541,(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,⟨Z3388,(R Z7775 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z956,(R Z4723 u124 124),Z956,Z956⟩,⟨(R u1 Z1663 1),(R Z5699 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2692,(R Z6883 u64 64),Z2692,Z2692⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3637,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z969 u91 91),(R (R (R Z4739 u14 14) u78 78) u79 79),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u65 Z1700 65),(R Z5707 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2716 u114 114) u124 124),Z6908,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨(R u68 Z167 68),Z3859,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1130,(R (R Z4822 u14 14) u78 78),Z1130,Z1130⟩,⟨Z1942,Z6042,Z1942,Z1942⟩,⟨Z2891,(R Z7201 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4118 u79 79) u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1310,(R (R Z4999 u79 79) u124 124),Z1310,Z1310⟩,⟨Z2164,Z6314,Z2164,Z2164⟩,⟨Z3072,Z7503,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z587 68),(R Z4480 u107 107),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1499 u125 125),(R (R Z5311 u124 124) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u112 (R u111 Z2490 111) 112),Z6553,(R u112 (R u111 Z2490 111) 112),(R u112 (R u111 Z2490 111) 112)⟩,⟨Z3417,(R Z7796 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3696,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),(R (R Z4758 u14 14) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1764 u114 114),(R Z5783 u124 124),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u117 Z2738 117),Z6962,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3882,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1165,(R (R (R Z4854 u14 14) u78 78) u103 103),Z1165,Z1165⟩,⟨Z1971,Z6110,Z1971,Z1971⟩,⟨Z2911,(R Z7282 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u65 Z422 65),(R Z4194 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1339,(R (R Z5056 u79 79) u127 127),Z1339,Z1339⟩,⟨Z2198,Z6386,Z2198,Z2198⟩,⟨Z3195,Z7635,Z3195,Z3195⟩⟩,⟨⟨Z717,(R Z4546 u103 103),Z717,Z717⟩,⟨Z1544,(R (R Z5416 u124 124) u127 127),Z1544,Z1544⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6630,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3475,(R Z7842 u64 64),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3746,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z4780 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1827 4),(R (R Z5856 u114 114) u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2759 53),(R Z7030 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z270,(R (R (R Z3992 u14 14) u78 78) u91 91),Z270,Z270⟩,⟨(R u32 Z1197 32),(R (R (R Z4874 u14 14) u78 78) u107 107),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2055 u48 48),Z6174,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2942 121),(R Z7394 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4274,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1398,Z5105,Z1398,Z1398⟩,⟨(R Z2268 u48 48),Z6453,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7687 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4604 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1563 32),(R Z5504 u91 91),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2648,(R Z6710 u64 64),Z2648,Z2648⟩,Z3548⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3803,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1105,(R (R (R Z4799 u14 14) u78 78) u91 91),Z1105,Z1105⟩,⟨(R u68 Z1863 68),Z5978,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2817 53),(R Z7136 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R Z4033 u14 14) u78 78),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u57 Z1242 57),(R (R Z4906 u79 79) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6246,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2979 121),Z7455,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4358 u91 91) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1450,(R (R Z5182 u114 114) u127 127),Z1450,Z1450⟩,⟨(R u109 Z2379 109),Z6514,(R u109 Z2379 109),(R u109 Z2379 109)⟩,⟨Z3359,Z7728,Z3359,Z3359⟩⟩,⟨⟨(R Z913 u114 114),(R Z4688 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u32 Z1612 32),(R Z5666 u114 114),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2675,(R Z6828 u64 64),Z2675,Z2675⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3644,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z978 4),(R (R (R (R Z4745 u14 14) u78 78) u79 79) u114 114),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1729,(R (R (R Z5724 u103 103) u107 107) u127 127),Z1729,Z1729⟩,⟨(R u53 Z2722 53),Z6917,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3864,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1137,(R (R (R Z4838 u14 14) u78 78) u103 103),Z1137,Z1137⟩,⟨Z1948,Z6058,Z1948,Z1948⟩,⟨Z2897,Z7240,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z377 68),Z4134,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1319,(R Z5019 u79 79),Z1319,Z1319⟩,⟨Z2177,Z6330,Z2177,Z2177⟩,⟨(R Z3077 u64 64),Z7514,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z599,Z4496,Z599,Z599⟩,⟨(R u32 Z1504 32),(R Z5339 u127 127),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u112 Z2494 112),(R Z6566 u64 64),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3424,Z7806,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3716,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1015 68),(R (R Z4764 u14 14) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1787,(R (R Z5787 u124 124) u127 127),Z1787,Z1787⟩,⟨(R u117 Z2744 117),Z6983,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3886,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1177,(R (R (R (R Z4858 u14 14) u78 78) u103 103) u127 127),Z1177,Z1177⟩,⟨Z1975,Z6126,Z1975,Z1975⟩,⟨(R u57 Z2918 57),Z7296,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4214,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1347,(R Z5072 u127 127),Z1347,Z1347⟩,⟨(R Z2215 u47 47),Z6406,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3200,Z7647,Z3200,Z3200⟩⟩,⟨⟨(R Z729 u47 47),(R Z4567 u114 114),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5452 u91 91),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2575,(R Z6650 u64 64),Z2575,Z2575⟩,Z3493⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3775,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1082,(R (R (R Z4784 u14 14) u78 78) u91 91),Z1082,Z1082⟩,⟨(R u4 Z1834 4),(R (R Z5862 u114 114) u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2763 53),Z7071,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z279 u78 78),(R (R (R Z4008 u14 14) u78 78) u103 103),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1209,(R (R (R (R Z4891 u14 14) u78 78) u114 114) u124 124),Z1209,Z1209⟩,⟨(R u112 Z2071 112),Z6193,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2946,(R Z7410 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z492 u78 78),Z4297,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u32 Z1407 32),Z5136,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u111 (R u109 Z2322 109) 111),Z6470,(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨Z3317,Z7693,Z3317,Z3317⟩⟩,⟨⟨Z864,(R Z4674 u114 114),Z864,Z864⟩,⟨Z1571,(R (R Z5508 u91 91) u127 127),Z1571,Z1571⟩,⟨Z2660,Z6756,Z2660,Z2660⟩,Z3564⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3826,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1115,(R (R (R (R Z4804 u14 14) u78 78) u91 91) u107 107),Z1115,Z1115⟩,⟨(R u117 Z1903 117),Z5990,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2821 53),(R Z7169 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4037 u14 14) u78 78) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1268 121),(R (R Z4934 u79 79) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2140,Z6262,Z2140,Z2140⟩,⟨(R u57 Z3000 57),Z7463,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4363 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1470,(R (R Z5191 u124 124) u127 127),Z1470,Z1470⟩,⟨(R u112 Z2386 112),(R Z6529 u64 64),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3376,(R Z7740 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z917,(R Z4698 u124 124),Z917,Z917⟩,⟨(R u32 Z1620 32),(R Z5675 u107 107),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2680,(R Z6847 u64 64),Z2680,Z2680⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3671,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z986 4),(R (R (R Z4749 u14 14) u78 78) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1738,(R Z5774 u114 114),Z1738,Z1738⟩,⟨(R u53 Z2726 53),Z6935,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z175,Z3874,Z175,Z175⟩,⟨Z1154,(R (R Z4844 u14 14) u78 78),Z1154,Z1154⟩,⟨Z1959,Z6074,Z1959,Z1959⟩,⟨Z2903,Z7259,Z2903,Z2903⟩⟩,⟨⟨Z387,(R Z4154 u107 107),Z387,Z387⟩,⟨Z1328,(R (R (R Z5044 u79 79) u114 114) u124 124),Z1328,Z1328⟩,⟨Z2183,Z6350,Z2183,Z2183⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7566 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4504 u124 124),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u32 Z1511 32),(R Z5376 u114 114),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u112 Z2498 112),Z6594,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3441,(R Z7814 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3725,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),(R (R Z4768 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z1813 u103 103) u107 107),(R (R (R Z5806 u107 107) u114 114) u127 127),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u117 Z2751 117),Z7003,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z225,(R (R Z3982 u14 14) u78 78),Z225,Z225⟩,⟨Z1182,(R (R Z4864 u14 14) u78 78),Z1182,Z1182⟩,⟨(R Z2001 u47 47),Z6138,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2929 57),(R Z7342 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4238,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1358,Z5084,Z1358,Z1358⟩,⟨Z2246,Z6418,Z2246,Z2246⟩,⟨(R Z3205 u125 125),Z7661,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R u32 Z764 32),(R Z4578 u124 124),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u32 Z1555 32),(R (R Z5472 u91 91) u127 127),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2585,(R Z6670 u64 64),Z2585,Z2585⟩,Z3501⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3782,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1090,(R (R Z4789 u14 14) u78 78),Z1090,Z1090⟩,⟨(R u68 Z1848 68),(R Z5871 u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2787 117),Z7107,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z290,(R (R Z4012 u14 14) u78 78),Z290,Z290⟩,⟨Z1224,(R (R (R Z4895 u14 14) u78 78) u124 124),Z1224,Z1224⟩,⟨(R Z2079 u103 103),Z6210,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2950 57),Z7436,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z512,Z4306,Z512,Z512⟩,⟨Z1418,(R (R Z5147 u103 103) u127 127),Z1418,Z1418⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6490 u64 64),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3337,Z7701,Z3337,Z3337⟩⟩,⟨⟨Z887,(R Z4679 u114 114),Z887,Z887⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z5557 u107 107),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨Z2666,(R Z6778 u64 64),Z2666,Z2666⟩,Z3572⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3830,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1122,(R (R (R Z4811 u14 14) u78 78) u91 91),Z1122,Z1122⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6006,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2845 117),Z7179,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4041 u14 14) u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1280 121),(R (R Z4949 u79 79) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2147,Z6286,Z2147,Z2147⟩,⟨(R u57 Z3010 57),Z7474,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4398 u114 114),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1476,(R (R Z5221 u91 91) u127 127),Z1476,Z1476⟩,⟨(R u112 (R u111 Z2482 111) 112),Z6534,(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,⟨Z3384,(R Z7762 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z940,Z4714,Z940,Z940⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5694 u114 114),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2689,(R Z6873 u64 64),Z2689,Z2689⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3686,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),(R (R (R Z4753 u14 14) u78 78) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1760,Z5779,Z1760,Z1760⟩,⟨(R u53 Z2734 53),Z6941,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3878,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1161,(R (R (R Z4848 u14 14) u78 78) u127 127),Z1161,Z1161⟩,⟨Z1965,Z6094,Z1965,Z1965⟩,⟨Z2907,Z7266,Z2907,Z2907⟩⟩,⟨⟨(R u1 Z401 1),Z4174,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1335,(R (R Z5050 u79 79) u127 127),Z1335,Z1335⟩,⟨Z2187,Z6370,Z2187,Z2187⟩,⟨(R Z3181 u64 64),(R Z7604 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z710,(R (R Z4530 u103 103) u114 114),Z710,Z710⟩,⟨(R Z1525 u14 14),(R Z5404 u114 114),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2507,Z6610,Z2507,Z2507⟩,⟨Z3469,(R Z7829 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z35,Z3730,Z35,Z35⟩,⟨(R u117 Z1053 117),(R (R (R Z4773 u14 14) u78 78) u103 103),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z5813 u107 107) u127 127),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u53 Z2755 53),(R Z7015 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z251,(R (R Z3988 u14 14) u78 78),Z251,Z251⟩,⟨(R u32 Z1190 32),(R (R (R (R Z4870 u14 14) u78 78) u107 107) u114 114),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2034,Z6154,Z2034,Z2034⟩,⟨(R u121 Z2934 121),(R Z7369 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z469,Z4258,Z469,Z469⟩,⟨Z1367,(R Z5098 u91 91),Z1367,Z1367⟩,⟨Z2258,Z6434,Z2258,Z2258⟩,⟨(R Z3209 u125 125),(R Z7672 u64 64),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4586 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1559 32),(R (R (R Z5496 u91 91) u114 114) u124 124),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2635,(R Z6686 u64 64),Z2635,Z2635⟩,Z3528⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3797,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1100,(R (R Z4795 u14 14) u78 78),Z1100,Z1100⟩,⟨(R u68 Z1857 68),Z5962,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2807 53),Z7120,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z303,(R (R (R Z4025 u14 14) u78 78) u114 114),Z303,Z303⟩,⟨(R Z1233 u96 96),(R (R (R Z4900 u14 14) u78 78) u127 127),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6230 u64 64),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u57 Z2954 57),Z7448,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4330 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5156 u127 127),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R Z2374 u14 14) u48 48),Z6498,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,⟨Z3352,Z7708,Z3352,Z3352⟩⟩,⟨⟨Z892,(R (R Z4683 u114 114) u124 124),Z892,Z892⟩,⟨(R u32 Z1607 32),(R Z5583 u127 127),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2670,Z6795,Z2670,Z2670⟩,Z3579⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3839,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1126,(R (R Z4816 u14 14) u78 78),Z1126,Z1126⟩,⟨Z1933,(R Z6026 u64 64),Z1933,Z1933⟩,⟨(R Z2881 u64 64),Z7193,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4045 u14 14) u78 78) u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1299,(R (R Z4964 u79 79) u91 91),Z1299,Z1299⟩,⟨Z2157,Z6302,Z2157,Z2157⟩,⟨(R u57 Z3014 57),(R Z7485 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4470 u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1495 u125 125),(R Z5276 u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u112 (R u111 Z2486 111) 112),Z6545,(R u112 (R u111 Z2486 111) 112),(R u112 (R u111 Z2486 111) 112)⟩,⟨Z3390,(R Z7781 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R Z964 u91 91),(R (R (R Z4733 u14 14) u78 78) u79 79),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u65 Z1689 65),Z5700,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2698,(R Z6900 u64 64),Z2698,Z2698⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3639,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z970,(R (R (R (R Z4740 u14 14) u78 78) u79 79) u103 103),Z970,Z970⟩,⟨(R u65 Z1703 65),(R (R Z5721 u103 103) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2717 u124 124),Z6911,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z168 68),Z3860,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1134,(R (R (R Z4823 u14 14) u78 78) u124 124),Z1134,Z1134⟩,⟨Z1944,Z6046,Z1944,Z1944⟩,⟨Z2892,(R Z7237 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z371 68),Z4122,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1311,(R Z5000 u79 79),Z1311,Z1311⟩,⟨Z2173,Z6318,Z2173,Z2173⟩,⟨(R Z3073 u64 64),Z7504,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4489 u114 114),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1500,(R Z5323 u91 91),Z1500,Z1500⟩,⟨(R u112 Z2491 112),Z6561,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3418,Z7797,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3708,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z4759 u14 14) u78 78) u107 107),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1765,Z5784,Z1765,Z1765⟩,⟨(R u117 Z2740 117),(R Z6970 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3883,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1169,(R (R (R Z4855 u14 14) u78 78) u103 103),Z1169,Z1169⟩,⟨Z1972,Z6114,Z1972,Z1972⟩,⟨(R u57 Z2914 57),(R Z7286 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4198,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1340,Z5057,Z1340,Z1340⟩,⟨Z2199,Z6394,Z2199,Z2199⟩,⟨Z3196,Z7638,Z3196,Z3196⟩⟩,⟨⟨Z719,(R Z4556 u107 107),Z719,Z719⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5417 u127 127),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6634,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3488,(R Z7845 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3749,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z4781 u14 14) u78 78) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1828 4),(R (R Z5859 u114 114) u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2760 53),(R Z7033 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z3994 u14 14) u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u32 Z1200 32),(R (R (R (R Z4875 u14 14) u78 78) u107 107) u127 127),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2056 u48 48),Z6178,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2943 121),(R Z7397 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4278 u107 107),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u32 Z1400 32),Z5111,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u112 Z2279 112),Z6454,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3237 u47 47),Z7688,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4606 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1566,(R (R Z5505 u91 91) u127 127),Z1566,Z1566⟩,⟨Z2649,Z6716,Z2649,Z2649⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3806,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1110,(R (R (R Z4801 u14 14) u78 78) u91 91),Z1110,Z1110⟩,⟨(R u68 Z1864 68),Z5982,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2818 53),(R Z7151 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R (R Z4034 u14 14) u78 78),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u57 Z1248 57),(R Z4917 u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,Z6250,Z2136,Z2136⟩,⟨(R u121 Z2982 121),Z7456,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4360 u91 91) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1458,(R Z5186 u127 127),Z1458,Z1458⟩,⟨(R u109 Z2380 109),Z6517,(R u109 Z2380 109),(R u109 Z2380 109)⟩,⟨Z3372,(R Z7729 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R Z914 u114 114),Z4695,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u32 Z1614 32),Z5667,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2677,Z6831,Z2677,Z2677⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3645,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z980 4),(R (R (R Z4746 u14 14) u78 78) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1734,(R (R Z5750 u103 103) u124 124),Z1734,Z1734⟩,⟨(R u53 Z2723 53),Z6921,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3866,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1146,(R (R Z4839 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1949,Z6061,Z1949,Z1949⟩,⟨Z2898,(R Z7247 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z378 68),Z4142,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1325,(R (R (R Z5028 u79 79) u107 107) u127 127),Z1325,Z1325⟩,⟨Z2178,Z6334,Z2178,Z2178⟩,⟨(R Z3078 u64 64),Z7518,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),Z4498,(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1505,Z5359,Z1505,Z1505⟩,⟨(R u112 Z2495 112),(R Z6567 u64 64),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3425,(R Z7807 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3718,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z4765 u14 14) u78 78) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1788,(R Z5788 u127 127),Z1788,Z1788⟩,⟨(R u117 Z2745 117),Z6984,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z3976 u14 14) u78 78) u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1178,(R (R (R Z4859 u14 14) u78 78) u107 107),Z1178,Z1178⟩,⟨Z1976,Z6129,Z1976,Z1976⟩,⟨(R u57 Z2920 57),Z7298,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z436,(R Z4218 u107 107),Z436,Z436⟩,⟨Z1349,(R Z5073 u91 91),Z1349,Z1349⟩,⟨Z2242,Z6409,Z2242,Z2242⟩,⟨Z3202,Z7648,Z3202,Z3202⟩⟩,⟨⟨(R Z730 u47 47),(R Z4568 u114 114),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5462 u91 91) u103 103),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2576,Z6654,Z2576,Z2576⟩,Z3495⟩⟩,⟨⟨⟨Z88,Z3776,Z88,Z88⟩,⟨Z1084,(R (R Z4785 u14 14) u78 78),Z1084,Z1084⟩,⟨(R u4 Z1836 4),Z5864,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2781 117),Z7072,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4009 u14 14) u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1212,(R (R (R Z4892 u14 14) u78 78) u114 114),Z1212,Z1212⟩,⟨Z2072,Z6194,Z2072,Z2072⟩,⟨(R u57 Z2947 57),(R Z7433 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z493,Z4298,Z493,Z493⟩,⟨Z1409,(R Z5137 u127 127),Z1409,Z1409⟩,⟨(R u111 (R u109 Z2325 109) 111),Z6474,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨Z3319,Z7695,Z3319,Z3319⟩⟩,⟨⟨Z879,(R Z4676 u114 114),Z879,Z879⟩,⟨Z1572,Z5530,Z1572,Z1572⟩,⟨Z2661,Z6758,Z2661,Z2661⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3827,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1116,(R (R (R (R Z4807 u14 14) u78 78) u91 91) u114 114),Z1116,Z1116⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5994,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2822 53),(R Z7172 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4038 u14 14) u78 78) u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1270 121),(R (R Z4936 u79 79) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2141,Z6266,Z2141,Z2141⟩,⟨(R u57 Z3001 57),(R Z7467 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4368 u91 91) u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1471,(R Z5192 u127 127),Z1471,Z1471⟩,⟨(R u112 Z2388 112),(R Z6530 u64 64),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3378,(R Z7747 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z926,(R Z4699 u124 124),Z926,Z926⟩,⟨(R u32 Z1623 32),(R Z5678 u107 107),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2681,(R Z6855 u64 64),Z2681,Z2681⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z987 4),(R (R (R (R Z4750 u14 14) u78 78) u79 79) u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1740,(R Z5775 u114 114),Z1740,Z1740⟩,⟨(R u53 Z2729 53),Z6937,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3875,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1156,(R (R Z4845 u14 14) u78 78),Z1156,Z1156⟩,⟨Z1961,Z6078,Z1961,Z1961⟩,⟨Z2904,Z7260,Z2904,Z2904⟩⟩,⟨⟨(R u1 Z389 1),(R Z4166 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1329,(R (R (R Z5046 u79 79) u114 114) u127 127),Z1329,Z1329⟩,⟨Z2184,Z6358,Z2184,Z2184⟩,⟨Z3158,(R Z7577 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z706,Z4506,Z706,Z706⟩,⟨(R u32 Z1513 32),(R Z5381 u127 127),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u112 Z2499 112),(R Z6597 u64 64),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3445,(R Z7817 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3726,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z4769 u14 14) u78 78) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1814 u103 103),(R Z5809 u107 107),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R u117 Z2752 117) u125 125),Z7004,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z228,(R (R Z3985 u14 14) u78 78),Z228,Z228⟩,⟨(R u32 Z1184 32),(R (R (R Z4865 u14 14) u78 78) u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2003 u47 47),Z6142,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2930 121),(R Z7352 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4242 u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1363,(R Z5085 u124 124),Z1363,Z1363⟩,⟨Z2250,Z6422,Z2250,Z2250⟩,⟨(R Z3206 u125 125),Z7663,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R u32 Z766 32),(R Z4579 u124 124),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u32 Z1556 32),(R (R Z5479 u91 91) u107 107),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2613,Z6674,Z2613,Z2613⟩,Z3503⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3783,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1093,(R (R (R Z4790 u14 14) u78 78) u107 107),Z1093,Z1093⟩,⟨(R u68 Z1851 68),Z5923,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2788 117),Z7108,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z291,(R (R (R Z4013 u14 14) u78 78) u107 107),Z291,Z291⟩,⟨(R Z1229 u96 96),(R (R (R Z4897 u14 14) u78 78) u127 127),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2083,Z6214,Z2083,Z2083⟩,⟨(R u57 Z2951 57),Z7439,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z514,(R Z4314 u91 91),Z514,Z514⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5151 u114 114),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2348,(R Z6491 u64 64),Z2348,Z2348⟩,⟨Z3339,(R Z7704 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z888,(R Z4680 u114 114),Z888,Z888⟩,⟨(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127),(R (R Z5576 u114 114) u127 127),(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127),(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127)⟩,⟨Z2667,Z6787,Z2667,Z2667⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3833,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1123,(R (R (R (R Z4812 u14 14) u78 78) u91 91) u127 127),Z1123,Z1123⟩,⟨Z1924,Z6010,Z1924,Z1924⟩,⟨Z2859,Z7183,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4042 u14 14) u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1288,(R (R Z4951 u79 79) u127 127),Z1288,Z1288⟩,⟨Z2149,(R Z6290 u64 64),Z2149,Z2149⟩,⟨(R u57 Z3011 57),(R Z7478 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4406,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1479,(R Z5234 u127 127),Z1479,Z1479⟩,⟨(R u112 (R u111 Z2483 111) 112),Z6537,(R u112 (R u111 Z2483 111) 112),(R u112 (R u111 Z2483 111) 112)⟩,⟨Z3385,(R Z7765 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z941,(R Z4721 u124 124),Z941,Z941⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z5695 u114 114) u124 124),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2690,(R Z6877 u64 64),Z2690,Z2690⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),(R (R Z4754 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1761 u114 114),(R Z5780 u124 124),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2735 53),Z6942,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3879,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1162,(R (R (R Z4849 u14 14) u78 78) u103 103),Z1162,Z1162⟩,⟨Z1966,(R Z6098 u64 64),Z1966,Z1966⟩,⟨Z2908,Z7268,Z2908,Z2908⟩⟩,⟨⟨(R u1 Z405 1),(R Z4178 u124 124),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1336,(R Z5052 u79 79),Z1336,Z1336⟩,⟨Z2188,Z6374,Z2188,Z2188⟩,⟨(R Z3182 u64 64),(R Z7632 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z711,(R Z4538 u103 103),Z711,Z711⟩,⟨Z1531,(R (R Z5407 u114 114) u127 127),Z1531,Z1531⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6614,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3470,Z7833,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3732,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z4774 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1818,(R (R Z5816 u107 107) u127 127),Z1818,Z1818⟩,⟨(R u53 Z2756 53),Z7020,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z253 u14 14),(R (R (R Z3989 u14 14) u78 78) u91 91),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u32 Z1191 32),(R (R (R Z4871 u14 14) u78 78) u107 107),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2040,Z6162,Z2040,Z2040⟩,⟨(R u121 Z2936 121),(R Z7376 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z470,Z4266,Z470,Z470⟩,⟨Z1394,(R (R Z5099 u91 91) u124 124),Z1394,Z1394⟩,⟨(R Z2264 u48 48),Z6442,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7677 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4598 u107 107) u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u32 Z1560 32),(R Z5499 u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2639,Z6694,Z2639,Z2639⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3799,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1101,(R (R (R Z4796 u14 14) u78 78) u124 124),Z1101,Z1101⟩,⟨(R u68 Z1859 68),Z5966,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2808 53),Z7123,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z304,(R (R (R Z4026 u14 14) u78 78) u114 114),Z304,Z304⟩,⟨(R Z1234 u96 96),(R (R (R Z4901 u14 14) u78 78) u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2117 121),Z6234,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2955 57),Z7451,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R (R Z544 u79 79) u91 91) u107 107),(R (R Z4346 u91 91) u114 114),(R (R (R Z544 u79 79) u91 91) u107 107),(R (R (R Z544 u79 79) u91 91) u107 107)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5161 u107 107),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u112 (R u109 Z2375 109) 112),Z6502,(R u112 (R u109 Z2375 109) 112),(R u112 (R u109 Z2375 109) 112)⟩,⟨Z3353,(R Z7711 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z895,(R (R Z4684 u114 114) u124 124),Z895,Z895⟩,⟨(R u32 Z1608 32),(R Z5586 u127 127),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2671,(R Z6805 u64 64),Z2671,Z2671⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3841,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1127,(R (R (R Z4817 u14 14) u78 78) u107 107),Z1127,Z1127⟩,⟨Z1935,Z6030,Z1935,Z1935⟩,⟨(R Z2883 u64 64),Z7196,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4046 u14 14) u78 78) u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1300,(R Z4977 u79 79),Z1300,Z1300⟩,⟨Z2159,Z6306,Z2159,Z2159⟩,⟨(R u57 Z3015 57),(R Z7488 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4472 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1496 u125 125),(R Z5283 u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u112 (R u111 Z2487 111) 112),Z6546,(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,⟨Z3412,(R Z7786 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z966,(R (R (R Z4735 u14 14) u78 78) u79 79),Z966,Z966⟩,⟨(R u65 Z1692 65),(R Z5702 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2713 u114 114) u124 124),Z6901,(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3641,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z973 4),(R (R (R Z4741 u14 14) u78 78) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1706,(R (R (R Z5722 u103 103) u107 107) u124 124),Z1706,Z1706⟩,⟨(R (R Z2718 u114 114) u124 124),Z6913,(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩⟩,⟨⟨(R u68 Z169 68),Z3861,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1135,(R (R Z4824 u14 14) u78 78),Z1135,Z1135⟩,⟨Z1945,Z6050,Z1945,Z1945⟩,⟨Z2895,Z7238,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z372 68),Z4126,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1316,(R Z5017 u79 79),Z1316,Z1316⟩,⟨Z2175,Z6322,Z2175,Z2175⟩,⟨(R Z3074 u64 64),(R Z7511 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4490 u114 114),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1501 32),(R (R Z5324 u91 91) u124 124),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u112 Z2492 112),Z6562,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3420,Z7801,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3710,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z4762 u14 14) u78 78) u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1770,(R Z5785 u127 127),Z1770,Z1770⟩,⟨(R u117 Z2741 117),(R Z6981 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3884,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1172,(R (R (R (R Z4856 u14 14) u78 78) u103 103) u124 124),Z1172,Z1172⟩,⟨Z1973,Z6118,Z1973,Z1973⟩,⟨(R u57 Z2916 57),(R Z7289 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4206,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1343,Z5069,Z1343,Z1343⟩,⟨(R Z2210 u47 47),(R Z6398 u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3197,(R Z7642 u64 64),Z3197,Z3197⟩⟩,⟨⟨Z722,(R Z4565 u114 114),Z722,Z722⟩,⟨(R Z1548 u96 96),(R (R Z5422 u91 91) u107 107),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6638,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3489,(R Z7848 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3756,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z4782 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1831 4),(R (R Z5860 u114 114) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2761 53),(R Z7036 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z3996 u14 14) u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u32 Z1202 32),(R (R (R Z4889 u14 14) u78 78) u114 114),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u112 Z2067 112),Z6182,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2944 121),Z7400,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z490,(R Z4290 u114 114),Z490,Z490⟩,⟨(R u32 Z1401 32),(R Z5114 u127 127),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u112 Z2281 112),Z6462,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u112 Z3304 112),Z7689,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4608 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1568,(R (R Z5506 u91 91) u124 124),Z1568,Z1568⟩,⟨Z2658,Z6725,Z2658,Z2658⟩,Z3560⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3808,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1113,(R (R (R (R Z4802 u14 14) u78 78) u91 91) u103 103),Z1113,Z1113⟩,⟨Z1871,Z5986,Z1871,Z1871⟩,⟨(R u53 Z2819 53),(R Z7162 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z334,(R (R Z4035 u14 14) u78 78),Z334,Z334⟩,⟨(R u57 Z1250 57),(R Z4919 u79 79),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2137,Z6253,Z2137,Z2137⟩,⟨(R (R Z2998 u114 114) u124 124),Z7457,(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4361 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1464,Z5188,Z1464,Z1464⟩,⟨(R u109 Z2382 109),Z6518,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3373,(R Z7732 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R Z915 u114 114),Z4696,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u32 Z1617 32),Z5668,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2678,Z6833,Z2678,Z2678⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z982 4),(R (R (R Z4747 u14 14) u78 78) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1735,(R (R (R Z5751 u103 103) u124 124) u127 127),Z1735,Z1735⟩,⟨(R u53 Z2724 53),Z6923,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3868,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1151,(R (R (R Z4840 u14 14) u78 78) u107 107),Z1151,Z1151⟩,⟨Z1954,Z6062,Z1954,Z1954⟩,⟨Z2901,(R Z7256 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z379 68),(R Z4146 u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1326,(R (R Z5042 u79 79) u114 114),Z1326,Z1326⟩,⟨Z2180,Z6342,Z2180,Z2180⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7521 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4502 u124 124),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1507,(R Z5368 u103 103),Z1507,Z1507⟩,⟨(R u112 Z2496 112),Z6570,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3427,Z7810,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R (R Z4766 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1789,(R (R Z5802 u107 107) u114 114),Z1789,Z1789⟩,⟨(R u117 Z2747 117),(R Z6991 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z3978 u14 14) u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1179,(R (R (R Z4862 u14 14) u78 78) u114 114),Z1179,Z1179⟩,⟨Z1984,Z6130,Z1984,Z1984⟩,⟨(R u57 Z2922 57),Z7302,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z440,(R Z4230 u114 114),Z440,Z440⟩,⟨Z1350,Z5074,Z1350,Z1350⟩,⟨Z2244,Z6410,Z2244,Z2244⟩,⟨Z3203,(R Z7651 u64 64),Z3203,Z3203⟩⟩,⟨⟨(R Z731 u47 47),Z4572,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1553,(R (R Z5470 u91 91) u124 124),Z1553,Z1553⟩,⟨Z2581,Z6658,Z2581,Z2581⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3778,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1087,(R (R Z4787 u14 14) u78 78),Z1087,Z1087⟩,⟨(R u4 Z1837 4),(R (R Z5867 u124 124) u127 127),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2782 117),Z7083,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z281,(R (R Z4010 u14 14) u78 78),Z281,Z281⟩,⟨Z1218,(R (R (R (R Z4893 u14 14) u78 78) u114 114) u127 127),Z1218,Z1218⟩,⟨(R u112 Z2073 112),Z6202,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2948 57),Z7434,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z500,(R Z4302 u124 124),Z500,Z500⟩,⟨(R u32 Z1412 32),(R (R Z5139 u103 103) u107 107),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u111 (R u109 Z2334 109) 111),Z6486,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨Z3327,(R Z7696 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z882,(R Z4677 u114 114),Z882,Z882⟩,⟨Z1573,(R Z5540 u103 103),Z1573,Z1573⟩,⟨Z2662,Z6760,Z2662,Z2662⟩,Z3568⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3828,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1118,(R (R (R Z4809 u14 14) u78 78) u91 91),Z1118,Z1118⟩,⟨(R u117 Z1907 117),Z5998,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2833 117),Z7173,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4039 u14 14) u78 78) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1271 121),(R (R Z4937 u79 79) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2143,Z6270,Z2143,Z2143⟩,⟨(R u57 Z3002 57),Z7469,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4374,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1473,(R Z5193 u91 91),Z1473,Z1473⟩,⟨Z2391,(R Z6531 u64 64),Z2391,Z2391⟩,⟨Z3380,(R Z7753 u64 64),Z3380,Z3380⟩⟩,⟨⟨Z935,(R Z4700 u124 124),Z935,Z935⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5679 u107 107) u127 127),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2683,(R Z6862 u64 64),Z2683,Z2683⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3683,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z989 4),(R (R Z4751 u14 14) u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1743,(R (R Z5776 u114 114) u124 124),Z1743,Z1743⟩,⟨(R u53 Z2731 53),Z6939,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3876,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1158,(R (R (R Z4846 u14 14) u78 78) u124 124),Z1158,Z1158⟩,⟨Z1962,Z6082,Z1962,Z1962⟩,⟨Z2905,Z7261,Z2905,Z2905⟩⟩,⟨⟨(R u1 Z392 1),Z4170,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1331,(R Z5047 u79 79),Z1331,Z1331⟩,⟨Z2185,Z6361,Z2185,Z2185⟩,⟨(R Z3179 u64 64),(R Z7587 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z707,Z4508,Z707,Z707⟩,⟨(R u32 Z1515 32),(R (R Z5384 u107 107) u114 114),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u112 Z2500 112),Z6602,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3465,Z7821,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3727,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1041 53),(R (R Z4770 u14 14) u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1815 u107 107),(R (R Z5810 u107 107) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2753,Z7005,Z2753,Z2753⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z3986 u14 14) u78 78),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1186,(R (R Z4866 u14 14) u78 78),Z1186,Z1186⟩,⟨Z2030,Z6146,Z2030,Z2030⟩,⟨(R u121 Z2932 121),(R Z7361 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z464,(R Z4252 u127 127),Z464,Z464⟩,⟨Z1364,(R Z5087 u127 127),Z1364,Z1364⟩,⟨Z2252,Z6426,Z2252,Z2252⟩,⟨(R Z3207 u125 125),Z7665,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z4580 u124 124),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u32 Z1557 32),(R (R (R Z5480 u91 91) u107 107) u127 127),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2623,Z6682,Z2623,Z2623⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3787,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1097,(R (R (R Z4793 u14 14) u78 78) u114 114),Z1097,Z1097⟩,⟨(R u68 Z1853 68),Z5954,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2789 117),(R Z7117 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z301,(R (R (R Z4014 u14 14) u78 78) u107 107),Z301,Z301⟩,⟨(R Z1230 u96 96),(R (R (R Z4898 u14 14) u78 78) u124 124),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u57 Z2086 57),Z6218,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2952 57),(R Z7443 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z515,(R Z4322 u91 91),Z515,Z515⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5153,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2365,Z6493,Z2365,Z2365⟩,⟨Z3341,Z7706,Z3341,Z3341⟩⟩,⟨⟨Z890,(R (R Z4681 u114 114) u124 124),Z890,Z890⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z5579,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨Z2668,Z6788,Z2668,Z2668⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3835,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1124,(R (R Z4814 u14 14) u78 78),Z1124,Z1124⟩,⟨Z1928,Z6014,Z1928,Z1928⟩,⟨Z2878,(R Z7187 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4043 u14 14) u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1290,(R (R Z4956 u79 79) u91 91),Z1290,Z1290⟩,⟨Z2151,Z6294,Z2151,Z2151⟩,⟨(R u57 Z3012 57),Z7479,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4410 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1481,Z5256,Z1481,Z1481⟩,⟨(R u112 (R u111 Z2484 111) 112),Z6538,(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,⟨Z3386,(R Z7768 u64 64),Z3386,Z3386⟩⟩,⟨⟨Z950,(R Z4722 u124 124),Z950,Z950⟩,⟨Z1659,Z5698,Z1659,Z1659⟩,⟨Z2691,(R Z6880 u64 64),Z2691,Z2691⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),(R (R Z4756 u14 14) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1762 u114 114),Z5781,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u53 Z2736 53),(R Z6945 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z188 1),Z3880,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1163,(R (R (R (R Z4850 u14 14) u78 78) u103 103) u107 107),Z1163,Z1163⟩,⟨Z1968,Z6102,Z1968,Z1968⟩,⟨Z2909,(R Z7271 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u65 Z415 65),Z4182,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1337,(R (R Z5053 u79 79) u127 127),Z1337,Z1337⟩,⟨Z2193,Z6378,Z2193,Z2193⟩,⟨Z3183,Z7633,Z3183,Z3183⟩⟩,⟨⟨Z713,(R Z4540 u103 103),Z713,Z713⟩,⟨Z1533,Z5408,Z1533,Z1533⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6622,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3471,(R Z7836 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3743,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z4775 u14 14) u78 78) u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1822 4),(R Z5853 u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2757 53),(R Z7021 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z254 u14 14),(R (R (R Z3990 u14 14) u78 78) u91 91),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u32 Z1193 32),(R (R (R Z4872 u14 14) u78 78) u107 107),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2052 u48 48),(R Z6166 u64 64),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2937 121),(R Z7387 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z476,(R Z4270 u103 103),Z476,Z476⟩,⟨(R u32 Z1395 32),(R Z5100 u91 91),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2266,(R Z6446 u64 64),Z2266,Z2266⟩,⟨(R Z3233 u64 64),(R Z7681 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4599 u107 107) u114 114),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u32 Z1561 32),(R (R Z5500 u91 91) u124 124),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2645,(R Z6698 u64 64),Z2645,Z2645⟩,Z3534⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3800,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1102,(R (R Z4797 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u68 Z1860 68),Z5970,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2809 53),Z7124,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z328 u79 79),(R (R (R Z4028 u14 14) u78 78) u114 114),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1235,(R (R (R (R Z4902 u14 14) u78 78) u124 124) u127 127),Z1235,Z1235⟩,⟨(R u121 Z2119 121),Z6238,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2956 57),(R Z7452 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R (R Z545 u79 79) u91 91) u107 107),(R Z4350 u91 91),(R (R (R Z545 u79 79) u91 91) u107 107),(R (R (R Z545 u79 79) u91 91) u107 107)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5163 u107 107),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u112 (R u109 Z2376 109) 112),Z6506,(R u112 (R u109 Z2376 109) 112),(R u112 (R u109 Z2376 109) 112)⟩,⟨Z3355,Z7719,Z3355,Z3355⟩⟩,⟨⟨Z901,(R Z4685 u114 114),Z901,Z901⟩,⟨(R u32 Z1609 32),(R (R Z5654 u103 103) u107 107),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2672,Z6821,Z2672,Z2672⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3854,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1128,(R (R (R Z4820 u14 14) u78 78) u114 114),Z1128,Z1128⟩,⟨Z1937,Z6034,Z1937,Z1937⟩,⟨(R Z2885 u64 64),Z7197,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4047 u14 14) u78 78) u127 127),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1302,(R (R Z4978 u79 79) u127 127),Z1302,Z1302⟩,⟨Z2160,Z6309,Z2160,Z2160⟩,⟨(R (R (R (R Z3050 u91 91) u107 107) u124 124) u127 127),Z7501,(R (R (R (R Z3050 u91 91) u107 107) u124 124) u127 127),(R (R (R (R Z3050 u91 91) u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u68 Z583 68),Z4475,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1497 u125 125),Z5308,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u112 (R u111 Z2488 111) 112),Z6549,(R u112 (R u111 Z2488 111) 112),(R u112 (R u111 Z2488 111) 112)⟩,⟨Z3413,(R Z7790 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R Z967 u91 91),(R (R (R (R Z4736 u14 14) u78 78) u79 79) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u65 Z1694 65),(R Z5704 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2714 u114 114) u124 124),Z6902,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32710 ok32710)
