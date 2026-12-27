import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s30333 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244369) (lf 90117) (lf 90117)) (node (lf 122606352326799) (lf 112157702848540) (lf 122606352326799) (lf 122606352326799)) (node (lf 34638307647519) (lf 113258154393678) (lf 34638307647519) (lf 34638307647519)) (node (lf 14967054545) (lf 846773497035620374) (lf 14967054545) (lf 14967054545))) (node (node (lf 1006739467) (lf 94560953008133) (lf 1006739467) (lf 1006739467)) (node (lf 2751782949) (lf 954849988461625374) (lf 2751782949) (lf 2751782949)) (node (lf 5973286983) (lf 5460875833932270125068) (lf 5973286983) (lf 5973286983)) (node (lf 1958091) (lf 936852087324147744) (lf 1958091) (lf 1958091))) (node (node (lf 11879587985) (lf 98964368424967) (lf 11879587985) (lf 11879587985)) (node (lf 26941189316623) (lf 7822257252446690033710) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405666967695) (lf 999902480765272076) (lf 131405666967695) (lf 131405666967695)) (node (lf 7986667575) (lf 999903583498125374) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805780629) (lf 918821190502694940) (lf 10805780629) (lf 10805780629)) (node (lf 101716973625493) (lf 116556688949302) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 5903633724897170210836) (lf 119311441649815) (lf 119311441649815)) (lf 3490079))) (node (node (node (lf 1204359) (lf 3277151) (lf 1204359) (lf 1204359)) (node (lf 18144022470673) (lf 117655261069340) (lf 18144022470673) (lf 18144022470673)) (node (lf 175926021586976) (lf 117656066588758) (lf 175926021586976) (lf 175926021586976)) (node (lf 15637979301) (lf 8191237156723686408214) (lf 15637979301) (lf 15637979301))) (node (node (lf 80999653353768227677749252) (lf 117653515763719) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15637749925) (lf 783720899202629676) (lf 15637749925) (lf 15637749925)) (node (lf 15638077641) (lf 7231790286609372577804) (lf 15638077641) (lf 15638077641)) (node (lf 1957999) (lf 8191291205416773091360) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 102263507877946) (lf 14161240211) (lf 14161240211)) (node (lf 105015105872015) (lf 1035923578652672046) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843418129) (lf 6789077437138304417806) (lf 62127843418129) (lf 62127843418129)) (node (lf 1040507) (lf 8191291225207982391364) (lf 1040507) (lf 1040507))) (node (node (lf 102815008776331) (lf 94564040146972) (lf 102815008776331) (lf 102815008776331)) (node (lf 3825655861) (lf 7822347331036307374138) (lf 3825655861) (lf 3825655861)) (node (lf 1549287205854937160) (lf 846764700808249364) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3309863))) (node (node (node (lf 1105927) (lf 3375473) (lf 1105927) (lf 1105927)) (node (lf 801734203301724323) (lf 774706003366477854) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 117111747289283) (lf 1130485979371716622) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805189808295) (lf 8191102050933888303130) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81605370723237347941498886) (lf 86869740339205) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11745452195) (lf 7896125292435443646508) (lf 11745452195) (lf 11745452195)) (node (lf 5436448781) (lf 6789095450437302304780) (lf 5436448781) (lf 5436448781)) (node (lf 62129454063665) (lf 999902482510102566) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1237015) (lf 116554273030149) (lf 1237015) (lf 1237015)) (node (lf 7583703081) (lf 918833286070501428) (lf 7583703081) (lf 7583703081)) (node (lf 14295916691) (lf 8191048001141289992206) (lf 14295916691) (lf 14295916691)) (lf 3514795)) (node (node (lf 1946329101) (lf 918833285130780700) (lf 1946329101) (lf 1946329101)) (node (lf 105016045559963) (lf 102262903799866) (lf 105016045559963) (lf 105016045559963)) (node (lf 1777865) (lf 855787293226024980) (lf 1777865) (lf 1777865)) (lf 3178809))) (node (node (node (lf 335897) (lf 3391869) (lf 335897) (lf 335897)) (node (lf 1368103) (lf 86867458834462) (lf 1368103) (lf 1368103)) (node (lf 118210990497987) (lf 138001327063072) (lf 118210990497987) (lf 118210990497987)) (node (lf 909421) (lf 846766900636844064) (lf 909421) (lf 909421))) (node (node (lf 2214731791) (lf 810743593928343559) (lf 2214731791) (lf 2214731791)) (node (lf 97318390243469) (lf 94566322225196) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523139599) (lf 8191075021639542636556) (lf 44535523139599) (lf 44535523139599)) (node (lf 2056439) (lf 8191210149419573297200) (lf 2056439) (lf 2056439))) (node (node (lf 963857191810515078) (lf 9060712538) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12550824099) (lf 1035926877858742324) (lf 12550824099) (lf 12550824099)) (node (lf 118761551708356) (lf 7010591488410552565774) (lf 118761551708356) (lf 118761551708356)) (lf 3260687)) (node (node (lf 34636696870927) (lf 8321941532) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564735) (lf 112158508449868) (lf 1564735) (lf 1564735)) (node (lf 52232909938767) (lf 7010456384819777716246) (lf 52232909938767) (lf 52232909938767)) (lf 3195205)))) (node (node (node (node (lf 155655) (lf 3490135) (lf 155655) (lf 155655)) (node (lf 105014032031887) (lf 963883575726948380) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015911243935) (lf 116555749474388) (lf 105015911243935) (lf 105015911243935)) (node (lf 14966988961) (lf 7010591492808599076886) (lf 14966988961) (lf 14966988961))) (node (node (lf 10403029131) (lf 95666571690012) (lf 10403029131) (lf 10403029131)) (node (lf 3288670245) (lf 963857189192777758) (lf 3288670245) (lf 3288670245)) (node (lf 7047028805) (lf 6493893502061884063756) (lf 7047028805) (lf 7047028805)) (node (lf 1663147) (lf 7231979448788838760480) (lf 1663147) (lf 1663147))) (node (node (lf 1204243) (lf 112155286749189) (lf 1204243) (lf 1204243)) (node (lf 91277957943850287122169870) (lf 918829987535618094) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405532684431) (lf 8191237151226128269324) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023657) (lf 999906882033008708) (lf 2023657) (lf 2023657))) (node (node (lf 14563942553) (lf 86867458637852) (lf 14563942553) (lf 14563942553)) (node (lf 828761849185206420) (lf 117656066375734) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 118211661586583) (lf 7969669061156398088212) (lf 118211661586583) (lf 118211661586583)) (lf 3244321))) (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (node (lf 2214830105) (lf 7516930076) (lf 2214830105) (lf 2214830105)) (node (lf 13356277955) (lf 126452159529050) (lf 13356277955) (lf 13356277955)) (node (lf 15570862244) (lf 8560289131788860375062) (lf 15570862244) (lf 15570862244))) (node (node (lf 112711552835723) (lf 126450682527749) (lf 112711552835723) (lf 112711552835723)) (node (lf 8560118009301034123428) (lf 810742498443296812) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107537483) (lf 8191020978444014092300) (lf 6107537483) (lf 6107537483)) (node (lf 7584210991) (lf 855787294299766820) (lf 7584210991) (lf 7584210991))) (node (node (lf 83417800140907063963435012) (lf 112159246467148) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8781505959783715651750) (lf 1035923579323858990) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858316945) (lf 7674521152677973508110) (lf 114912858316945) (lf 114912858316945)) (node (lf 1711436586065756268) (lf 8560262136579375169606) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 102265185853578) (lf 94566456066076) (lf 102265185853578) (lf 102265185853578)) (node (lf 11511025036863824265240) (lf 7896161328929044070458) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1549287205854838808) (lf 7674566191972782178324) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3457325))) (node (node (node (lf 581639) (lf 3482023) (lf 581639) (lf 581639)) (node (lf 10773096719422698307588) (lf 783713204902936606) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13758963909) (lf 1130525561790906382) (lf 13758963909) (lf 13758963909)) (node (lf 1108016365720617126) (lf 846777895350632474) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 113811198713999) (lf 94566925910060) (lf 113811198713999) (lf 113811198713999)) (node (lf 12550758539) (lf 918828890439909420) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082829) (lf 7969687071156861091852) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312605488242360368) (lf 7010591507102250238000) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 84022336846697872777953286) (lf 116557159055444) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 797232803100295312) (lf 927840486801653812) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1744981) (lf 846764700405596174) (lf 1744981) (lf 1744981)) (lf 3211529)) (node (node (lf 18144022454287) (lf 98962086723612) (lf 18144022454287) (lf 18144022454287)) (node (lf 105015911276699) (lf 954875277229064268) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825607806998102042) (lf 999902481302142996) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3359035))) (node (node (node (lf 1187975) (lf 3539325) (lf 1187975) (lf 1187975)) (node (lf 88859811084653856798556166) (lf 7822257243650597011486) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211393151171) (lf 1130525562998865952) (lf 118211393151171) (lf 118211393151171)) (node (lf 909411) (lf 7010510433512864399392) (lf 909411) (lf 909411))) (node (node (lf 3288473613) (lf 95666572050478) (lf 3288473613) (lf 3288473613)) (node (lf 130304007577741) (lf 94566322405420) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232104534031) (lf 8191102043237306908684) (lf 52232104534031) (lf 52232104534031)) (node (lf 2056371) (lf 855787295641944120) (lf 2056371) (lf 2056371))) (node (node (lf 3825410071) (lf 126451354222599) (lf 3825410071) (lf 3825410071)) (node (lf 31339638464533) (lf 954865381221548086) (lf 31339638464533) (lf 31339638464533)) (node (lf 118761551593620) (lf 855787292823371790) (lf 118761551593620) (lf 118761551593620)) (lf 3277077)) (node (node (lf 52228882882575) (lf 954865381221548060) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341883) (lf 954876379156611150) (lf 8523341883) (lf 8523341883)) (node (lf 52232909873183) (lf 8559982887014198624278) (lf 52232909873183) (lf 52232909873183)) (lf 3162439)))) (node (node (node (node (lf 286731) (lf 3277145) (lf 286731) (lf 286731)) (node (lf 122606218043535) (lf 113258154016796) (lf 122606218043535) (lf 122606218043535)) (node (lf 105015844126878) (lf 116556554960980) (lf 105015844126878) (lf 105015844126878)) (node (lf 1777825) (lf 891816090379272214) (lf 1777825) (lf 1777825))) (node (node (lf 11476787339) (lf 9060139036) (lf 11476787339) (lf 11476787339)) (node (lf 7046832169) (lf 86868935524382) (lf 7046832169) (lf 7046832169)) (node (lf 13490512069) (lf 8190993956846249820172) (lf 13490512069) (lf 13490512069)) (node (lf 7584194637) (lf 8191210140623480274976) (lf 7584194637) (lf 7584194637))) (node (node (lf 10134659219) (lf 8321941509) (lf 10134659219) (lf 10134659219)) (node (lf 97318524510351) (lf 927837189072076846) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781587041621250719886) (lf 5682263785514463297550) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16577798329) (lf 999917877149286488) (lf 16577798329) (lf 16577798329))) (node (node (lf 32437673631771) (lf 86869874556956) (lf 32437673631771) (lf 32437673631771)) (node (lf 31339772698647) (lf 8322236470) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 6789095454835348815892) (lf 135804116066455) (lf 135804116066455)) (lf 3195173))) (node (node (node (lf 106501) (lf 3211625) (lf 106501) (lf 106501)) (node (lf 10805829777) (lf 126452159528988) (lf 10805829777) (lf 10805829777)) (node (lf 14161633475) (lf 8456732762) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 6789122479731647971354) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7527046280383705464964) (lf 8321728517) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959791659) (lf 94566321930284) (lf 3959791659) (lf 3959791659)) (node (lf 13758980235) (lf 846759202713157644) (lf 13758980235) (lf 13758980235)) (node (lf 8523735119) (lf 6789194543922755797030) (lf 8523735119) (lf 8523735119))) (node (node (lf 117108257235091) (lf 112158642372613) (lf 117108257235091) (lf 117108257235091)) (node (lf 8781505959233624260750) (lf 963869282075590708) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027432081) (lf 5903651735997144842254) (lf 14027432081) (lf 14027432081)) (lf 14093884496544365527102)) (node (node (lf 18143888236557) (lf 954858784151683100) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 963872580879171642) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 6789194534027151147028) (lf 14564384969) (lf 14564384969)) (lf 3440943))) (node (node (node (lf 1630343) (lf 3424627) (lf 1630343) (lf 1630343)) (node (lf 99517413499043) (lf 7822230222052832739358) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630279) (lf 138001326981142) (lf 1630279) (lf 1630279)) (node (lf 1621353597059530792) (lf 999902481704796186) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 113811198828687) (lf 954857687928700972) (lf 113811198828687) (lf 113811198828687)) (node (lf 11068532859376786292772) (lf 954857685043019820) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130306155323533) (lf 6493974566855176880140) (lf 130306155323533) (lf 130306155323533)) (node (lf 958547) (lf 882808892869345328) (lf 958547) (lf 958547))) (node (node (lf 87421443301523) (lf 117656066375685) (lf 87421443301523) (lf 87421443301523)) (node (lf 97318323159184) (lf 963869282344288308) (lf 97318323159184) (lf 97318323159184)) (node (lf 5973385237) (lf 7969714093854136991758) (lf 5973385237) (lf 5973385237)) (lf 3326217)) (node (node (lf 34636831121431) (lf 102258474139676) (lf 34636831121431) (lf 34636831121431)) (node (lf 9224227824150619963546) (lf 963882477960216652) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389353549) (lf 7969849205141493235732) (lf 8389353549) (lf 8389353549)) (lf 3522875))) (node (node (node (lf 1253521) (lf 3441023) (lf 1253521) (lf 1253521)) (node (lf 127005338443943) (lf 918821191442595870) (lf 127005338443943) (lf 127005338443943)) (node (lf 7896134315035445444742) (lf 103365905178672) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1007659) (lf 7010555469509138186272) (lf 1007659) (lf 1007659))) (node (node (lf 5436219409) (lf 95665967710215) (lf 5436219409) (lf 5436219409)) (node (lf 6936768500368374268044) (lf 837765192095285294) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644900102929432590) (lf 7305703363693911605260) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389566517) (lf 7674737348549831868472) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972893717) (lf 9060712560) (lf 5972893717) (lf 5972893717)) (node (lf 11363716796102272647188) (lf 963882476215304246) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 48934106488855) (lf 7674701296663068655630) (lf 48934106488855) (lf 48934106488855)) (lf 3211543)) (node (node (lf 88521357615255) (lf 102262098051100) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228243487) (lf 963883578411368526) (lf 4228243487) (lf 4228243487)) (node (lf 69825364418591) (lf 7010483406417541988374) (lf 69825364418591) (lf 69825364418591)) (lf 3293511)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8191210140627843104910) (lf 116555749425180) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228259873) (lf 117656066408534) (lf 4228259873) (lf 4228259873)) (node (lf 811075) (lf 7674701301061115166742) (lf 811075) (lf 811075))) (node (node (lf 7453250302387237781643) (lf 113258757996572) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416524455) (lf 86869741010974) (lf 12416524455) (lf 12416524455)) (node (lf 14027399365) (lf 6493920523659648335884) (lf 14027399365) (lf 14027399365)) (node (lf 7315497005) (lf 7674737335355692335136) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403111059) (lf 8456159239) (lf 10403111059) (lf 10403111059)) (node (lf 131404458762415) (lf 963865983809404974) (lf 131404458762415) (lf 131404458762415)) (node (lf 1712209) (lf 5682272792713718054926) (lf 1712209) (lf 1712209)) (node (lf 1777849) (lf 8191246185913173721150) (lf 1777849) (lf 1777849))) (node (node (lf 50031738707987) (lf 918828887084204060) (lf 50031738707987) (lf 50031738707987)) (node (lf 93696104730989123407855638) (lf 8456732726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 8191048004439824875540) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162407))) (node (node (node (lf 1155205) (lf 3359083) (lf 1155205) (lf 1155205)) (node (lf 12013838499) (lf 8456732700) (lf 12013838499) (lf 12013838499)) (node (lf 97926090784102505085681668) (lf 8456732784) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805324288199) (lf 7674566195271317061658) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 43432789811215) (lf 837756396002066439) (lf 43432789811215) (lf 43432789811215)) (node (lf 11745468587) (lf 837764096207568940) (lf 11745468587) (lf 11745468587)) (node (lf 5436448843) (lf 8191029985643268849676) (lf 5436448843) (lf 5436448843)) (node (lf 16040911023) (lf 7010591501604692099110) (lf 16040911023) (lf 16040911023))) (node (node (lf 954846693886673028) (lf 113258758275150) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3288719401) (lf 837768492777685044) (lf 3288719401) (lf 3288719401)) (node (lf 6107603027) (lf 7010456380421731205134) (lf 6107603027) (lf 6107603027)) (lf 3293443)) (node (node (lf 1946378253) (lf 95665833492508) (lf 1946378253) (lf 1946378253)) (node (lf 11585104751532957843482) (lf 102262098313274) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14564384921) (lf 846777894947979284) (lf 14564384921) (lf 14564384921)) (lf 3522869))) (node (node (node (lf 335877) (lf 3449251) (lf 335877) (lf 335877)) (node (lf 11611218085) (lf 810734802801426462) (lf 11611218085) (lf 11611218085)) (node (lf 98530627489893313900199942) (lf 138001327013914) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257865) (lf 8191327230915257237530) (lf 15638257865) (lf 15638257865))) (node (node (lf 7600842271574581174406) (lf 94565516541959) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 103915728511147) (lf 963864886579478572) (lf 103915728511147) (lf 103915728511147)) (node (lf 1062963875027697804) (lf 7231844329804901122060) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 974899) (lf 999902483181191216) (lf 974899) (lf 974899))) (node (node (lf 711652314142883974) (lf 7516930053) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3959873587) (lf 1035926877187555380) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530437) (lf 7010555459613533536270) (lf 119311307530437) (lf 119311307530437)) (lf 3326221)) (node (node (lf 52231030448159) (lf 117653515976732) (lf 52231030448159) (lf 52231030448159)) (node (lf 12685099188) (lf 112157702963276) (lf 12685099188) (lf 12685099188)) (node (lf 5704884253) (lf 5903651740395191353366) (lf 5704884253) (lf 5704884253)) (lf 3473729))) (node (node (node (lf 1646745) (lf 8926396423) (lf 1646745) (lf 1646745)) (node (lf 1035920284480454790) (lf 927828390697353246) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486466157489704943750) (lf 999895880944042032) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056429) (lf 7010591498306157215776) (lf 2056429) (lf 2056429))) (node (node (lf 14026940559) (lf 98965106933812) (lf 14026940559) (lf 14026940559)) (node (lf 8707709974640019669132) (lf 1035923578652377134) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609573945543) (lf 8191183108030599725068) (lf 122609573945543) (lf 122609573945543)) (node (lf 8523800663) (lf 882809993186279486) (lf 8523800663) (lf 8523800663))) (node (node (lf 10268893333) (lf 9060728956) (lf 10268893333) (lf 10268893333)) (node (lf 101716973740181) (lf 113255738097718) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038389123694614) (lf 8191246159524894654478) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3326231)) (node (node (lf 88521357582479) (lf 954875276826345500) (lf 88521357582479) (lf 88521357582479)) (node (lf 34638576148511) (lf 1035941171509903438) (lf 34638576148511) (lf 34638576148511)) (node (lf 14967038111) (lf 8191075027137100775446) (lf 14967038111) (lf 14967038111)) (lf 3440975))))) (node (node (node (node (node (lf 286725) (lf 3342673) (lf 286725) (lf 286725)) (node (lf 87421577519247) (lf 112158508154908) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823216672815) (lf 963886874530332756) (lf 69823216672815) (lf 69823216672815)) (node (lf 1827033) (lf 7010555464011580047382) (lf 1827033) (lf 1827033))) (node (node (lf 1812045835) (lf 94560953008135) (lf 1812045835) (lf 1812045835)) (node (lf 3288670247) (lf 954849990743326750) (lf 3288670247) (lf 3288670247)) (node (lf 7047028807) (lf 5682236762817187397644) (lf 7047028807) (lf 7047028807)) (node (lf 1958059) (lf 972880884343177248) (lf 1958059) (lf 1958059))) (node (node (lf 14027071633) (lf 98965107212340) (lf 14027071633) (lf 14027071633)) (node (lf 34637904994319) (lf 837765195719196718) (lf 34637904994319) (lf 34637904994319)) (node (lf 113813078204559) (lf 1044938477039058956) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023655) (lf 1044939579771912254) (lf 2023655) (lf 2023655))) (node (node (lf 12416393365) (lf 927828389891653660) (lf 12416393365) (lf 12416393365)) (node (lf 103915996881045) (lf 117653784674358) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415255) (lf 6789077440436839301140) (lf 135804250415255) (lf 135804250415255)) (lf 3522847))) (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 2214846493) (lf 117656066375708) (lf 2214846493) (lf 2214846493)) (node (lf 1441185969377509408) (lf 117656200806486) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 15906414757) (lf 8191246163922941165590) (lf 15906414757) (lf 15906414757))) (node (node (lf 81000833945388945089052676) (lf 117656804573212) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416589993) (lf 783720901484331052) (lf 12416589993) (lf 12416589993)) (node (lf 15638143177) (lf 7305577262904345001996) (lf 15638143177) (lf 15638143177)) (node (lf 7584211047) (lf 8191327234213792120864) (lf 7584211047) (lf 7584211047))) (node (node (lf 7748434236364146507923) (lf 102263037575175) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403384938639) (lf 95665028546606) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396576851988690042896) (lf 846759202847375374) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1007707) (lf 8191327254005001420868) (lf 1007707) (lf 1007707))) (node (node (lf 837756402512576650) (lf 1035922479140667420) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 3825655849) (lf 927843783860142138) (lf 3825655849) (lf 3825655849)) (node (lf 12691760790363645214744) (lf 7010483405318030360596) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3326247))) (node (node (node (lf 122887) (lf 3408241) (lf 122887) (lf 122887)) (node (lf 1351717) (lf 774706005648179230) (lf 1351717) (lf 1351717)) (node (lf 13758931139) (lf 1130488178395004942) (lf 13758931139) (lf 13758931139)) (node (lf 1108016365787996358) (lf 846773497304055834) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 81605370723245044590043142) (lf 86869740339207) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12550791339) (lf 918828888023990316) (lf 12550791339) (lf 12550791339)) (node (lf 5167947789) (lf 846761401736445964) (lf 5167947789) (lf 5167947789)) (node (lf 13577312605488510992464) (lf 8191210143922015158310) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 47832447000599) (lf 116557292978260) (lf 47832447000599) (lf 47832447000599)) (node (lf 7583703057) (lf 918833288352202804) (lf 7583703057) (lf 7583703057)) (node (lf 14430134467) (lf 8559982882616152113166) (lf 14430134467) (lf 14430134467)) (lf 3547567)) (node (node (lf 10477894764999764770828) (lf 927840484519739420) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 103916399648923) (lf 102263038115898) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777817) (lf 882808890990297108) (lf 1777817) (lf 1777817)) (lf 3211577))) (node (node (node (lf 598041) (lf 3416479) (lf 598041) (lf 598041)) (node (lf 56628540153895) (lf 1035914782559354910) (lf 56628540153895) (lf 56628540153895)) (node (lf 118211393167559) (lf 1130507970812559392) (lf 118211393167559) (lf 118211393167559)) (node (lf 893027) (lf 7010501426313609642016) (lf 893027) (lf 893027))) (node (node (lf 3288473615) (lf 95661135872007) (lf 3288473615) (lf 3288473615)) (node (lf 130304007577765) (lf 94566456442924) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232238784583) (lf 8560009903114404757516) (lf 52232238784583) (lf 52232238784583)) (node (lf 2023635) (lf 7674728336952530599984) (lf 2023635) (lf 2023635))) (node (node (lf 1253401) (lf 8456454149) (lf 1253401) (lf 1253401)) (node (lf 12550824083) (lf 1035926878664048692) (lf 12550824083) (lf 12550824083)) (node (lf 118761551708308) (lf 7305739393590442262542) (lf 118761551708308) (lf 118761551708308)) (lf 3178773)) (node (node (lf 52228882915343) (lf 8456159260) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341815) (lf 112158642765900) (lf 4228341815) (lf 4228341815)) (node (lf 69825364451415) (lf 7305604289999667413014) (lf 69825364451415) (lf 69825364451415)) (lf 3227973)))) (node (node (node (node (lf 286727) (lf 3178841) (lf 286727) (lf 286727)) (node (lf 122606218076303) (lf 113255738097692) (lf 122606218076303) (lf 122606218076303)) (node (lf 105015844126878) (lf 116556554780756) (lf 105015844126878) (lf 105015844126878)) (node (lf 1826977) (lf 7969822184643240591382) (lf 1826977) (lf 1826977))) (node (node (lf 11476770955) (lf 98959536390149) (lf 11476770955) (lf 11476770955)) (node (lf 3825541157) (lf 963857189998084126) (lf 3825541157) (lf 3825541157)) (node (lf 5973352521) (lf 846754804666581004) (lf 5973352521) (lf 5973352521)) (node (lf 1126030764565676202) (lf 7305766425083811184672) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 1543675923) (lf 116557158711350) (lf 1543675923) (lf 1543675923)) (node (lf 91277957943850287122137102) (lf 918829989012013102) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131406606491791) (lf 8191291194421656813580) (lf 131406606491791) (lf 131406606491791)) (node (lf 2023641) (lf 972886383780364358) (lf 2023641) (lf 2023641))) (node (node (lf 14564139161) (lf 1035914782559158300) (lf 14564139161) (lf 14564139161)) (node (lf 846776247694688404) (lf 117656200593462) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135804653068487) (lf 8191029990041315360788) (lf 135804653068487) (lf 135804653068487)) (lf 3277089))) (node (node (node (lf 1597587) (lf 3408231) (lf 1597587) (lf 1597587)) (node (lf 2214830097) (lf 8322236444) (lf 2214830097) (lf 2214830097)) (node (lf 14161584323) (lf 126452293746778) (lf 14161584323) (lf 14161584323)) (node (lf 15839297700) (lf 6051252716781923729434) (lf 15839297700) (lf 15839297700))) (node (node (lf 112711552868493) (lf 7516422149) (lf 112711552868493) (lf 112711552868493)) (node (lf 1400875) (lf 810742499248603180) (lf 1400875) (lf 1400875)) (node (lf 6107553867) (lf 8559955859918876213260) (lf 6107553867) (lf 6107553867)) (node (lf 8523735143) (lf 999902482375884836) (lf 8523735143) (lf 8523735143))) (node (node (lf 83418980732527781374738436) (lf 112159112429644) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8781442908838841073806) (lf 1035923580129165358) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027448521) (lf 7969669057857863204878) (lf 14027448521) (lf 14027448521)) (node (lf 14093884496544902529118) (lf 8191327260602071187536) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 102264984453258) (lf 810743593928343580) (lf 102264984453258) (lf 102264984453258)) (node (lf 12416622761) (lf 954865381624414266) (lf 12416622761) (lf 12416622761)) (node (lf 1549287205720621080) (lf 7969714097152671875092) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3522861))) (node (node (node (lf 1171591) (lf 3539313) (lf 1171591) (lf 1171591)) (node (lf 10773132748219717271556) (lf 810734797969588254) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14295834821) (lf 1130488178797658132) (lf 14295834821) (lf 14295834821)) (node (lf 1908841) (lf 8191183115727181119514) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911371) (lf 918828887084204037) (lf 96217938911371) (lf 96217938911371)) (node (lf 1417261) (lf 927836087278747692) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 8191048000041778364428) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312604388730732592) (lf 8191183127821809025072) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 84023517438318590189256710) (lf 117653784674309) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97318457409704) (lf 927840487606960180) (lf 97318457409704) (lf 97318457409704)) (node (lf 5704933397) (lf 7010483402019495477262) (lf 5704933397) (lf 5704933397)) (lf 3227913)) (node (node (lf 34636831121435) (lf 98963563118620) (lf 34636831121435) (lf 34636831121435)) (node (lf 105015911211163) (lf 954875279510765644) (lf 105015911211163) (lf 105015911211163)) (node (lf 6107603021) (lf 1044938477575929876) (lf 6107603021) (lf 6107603021)) (lf 3391803))) (node (node (node (lf 1253511) (lf 3359103) (lf 1253511) (lf 1253511)) (node (lf 88859811120682653817520134) (lf 837756400431480862) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127007486173379) (lf 1130507971080994852) (lf 127007486173379) (lf 127007486173379)) (node (lf 909387) (lf 8191102054232423186464) (lf 909387) (lf 909387))) (node (node (lf 5435957261) (lf 95665028186119) (lf 5435957261) (lf 5435957261)) (node (lf 103915460010125) (lf 94566456721452) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232104501263) (lf 846773496364531724) (lf 52232104501263) (lf 52232104501263)) (node (lf 1728691) (lf 936852088934760504) (lf 1728691) (lf 1728691))) (node (node (lf 5972893719) (lf 126452159528965) (lf 5972893719) (lf 5972893719)) (node (lf 11363716797751741530148) (lf 102260621656118) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1761367) (lf 936852086116188174) (lf 1761367) (lf 1761367)) (lf 3293461)) (node (node (lf 52231030431767) (lf 963872580610506780) (lf 52231030431767) (lf 52231030431767)) (node (lf 4228309039) (lf 963883575995449422) (lf 4228309039) (lf 4228309039)) (node (lf 69825364451359) (lf 6493974572352735019030) (lf 69825364451359) (lf 69825364451359)) (lf 3211591)))) (node (node (node (node (lf 548875) (lf 3342681) (lf 548875) (lf 548875)) (node (lf 122608365592719) (lf 963886874261880860) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819218590) (lf 116556689277012) (lf 12819218590) (lf 12819218590)) (node (lf 1712289) (lf 936852086653059094) (lf 1712289) (lf 1712289))) (node (node (lf 13624270987) (lf 102263641554972) (lf 13624270987) (lf 13624270987)) (node (lf 7046897705) (lf 86869740830750) (lf 7046897705) (lf 7046897705)) (node (lf 14027399367) (lf 5534689831825006821388) (lf 14027399367) (lf 14027399367)) (node (lf 7584194605) (lf 8560145022098342395936) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403094675) (lf 8926494774) (lf 10403094675) (lf 10403094675)) (node (lf 105015240155303) (lf 954858784554647598) (lf 105015240155303) (lf 105015240155303)) (node (lf 8781650092566125297806) (lf 5903624714399380570126) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577667257) (lf 1044957171957956702) (lf 16577667257) (lf 16577667257))) (node (node (lf 50029859676187) (lf 810742494416699420) (lf 50029859676187) (lf 50029859676187)) (node (lf 30239992635415) (lf 8456454198) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571270) (lf 846761402273316884) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3227941))) (node (node (node (lf 172037) (lf 3228009) (lf 172037) (lf 172037)) (node (lf 88521290481808) (lf 126452293746716) (lf 88521290481808) (lf 88521290481808)) (node (lf 945866985711370435) (lf 126452159610982) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 108203214782563847118798886) (lf 846764701210902554) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 918828891447050372) (lf 8321728519) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3020251147) (lf 7527109346167288709164) (lf 3020251147) (lf 3020251147)) (node (lf 13893198019) (lf 7010438364923710062604) (lf 13893198019) (lf 13893198019)) (node (lf 8523735087) (lf 846773498109362214) (lf 8523735087) (lf 8523735087))) (node (node (lf 117110136283283) (lf 113255738097669) (lf 117110136283283) (lf 117110136283283)) (node (lf 1450033) (lf 98962086740020) (lf 1450033) (lf 1450033)) (node (lf 941365585509941392) (lf 6493947546356924235790) (lf 941365585509941392) (lf 941365585509941392)) (lf 115457101795695841518534718)) (node (node (lf 2214830107) (lf 963865983540641820) (lf 2214830107) (lf 2214830107)) (node (lf 32439015923739) (lf 963872582355566650) (lf 32439015923739) (lf 32439015923739)) (node (lf 1777879) (lf 846773496901402644) (lf 1777879) (lf 1777879)) (lf 3457327))) (node (node (node (lf 139271) (lf 3506547) (lf 139271) (lf 139271)) (node (lf 11611185315) (lf 7896017198347805163550) (lf 11611185315) (lf 11611185315)) (node (lf 47834058006599) (lf 1130507970141470742) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621357445551554600) (lf 7969849208440028119066) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 6420178585566483398790) (lf 94567060422700) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 90673421184014633310388236) (lf 954857687458938924) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130305886822541) (lf 6789122472035066576908) (lf 130305886822541) (lf 130305886822541)) (node (lf 958515) (lf 891816092124102704) (lf 958515) (lf 958515))) (node (node (lf 118207768879251) (lf 117656804884566) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466419) (lf 963869283820683316) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 8191075022739054264334) (lf 48933972254741) (lf 48933972254741)) (lf 3195149)) (node (node (lf 52229017165847) (lf 112155286749212) (lf 52229017165847) (lf 52229017165847)) (node (lf 9224218816401005428890) (lf 963882478765523020) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6107537437) (lf 8191210134026410508308) (lf 6107537437) (lf 6107537437)) (lf 3350935))) (node (node (node (lf 1384593) (lf 3473791) (lf 1384593) (lf 1384593)) (node (lf 127005338427555) (lf 918821193724297246) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486430125394151096454) (lf 138001327194160) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 614443) (lf 7674638256163890004000) (lf 614443) (lf 614443))) (node (node (lf 9731956877) (lf 98959670804487) (lf 9731956877) (lf 9731956877)) (node (lf 8707709976289488486564) (lf 954858784151748654) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644899552838074382) (lf 7674638245168773726220) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852433461) (lf 8191246182614638837816) (lf 7852433461) (lf 7852433461))) (node (node (lf 3825475609) (lf 8456634375) (lf 3825475609) (lf 3825475609)) (node (lf 11363716797751741415444) (lf 112156226453558) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 52232641372183) (lf 7969849201842958352398) (lf 52232641372183) (lf 52232641372183)) (lf 3227927)) (node (node (lf 88521357615247) (lf 102262903357468) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523341871) (lf 113257214591054) (lf 8523341871) (lf 8523341871)) (node (lf 69825364353055) (lf 7305631311597431685142) (lf 69825364353055) (lf 69825364353055)) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 1204357) (lf 1204357)) (node (lf 8191210140627843072142) (lf 116556554731548) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 3825606689) (lf 117656200626262) (lf 3825606689) (lf 3825606689)) (node (lf 811043) (lf 7969849206241004863510) (lf 811043) (lf 811043))) (node (node (lf 1155085) (lf 116553869918213) (lf 1155085) (lf 1155085)) (node (lf 15637749927) (lf 86869875228702) (lf 15637749927) (lf 15637749927)) (node (lf 14564270277) (lf 6789068428839538032652) (lf 14564270277) (lf 14564270277)) (node (lf 1941709) (lf 7969885240535582031904) (lf 1941709) (lf 1941709))) (node (node (lf 12013723795) (lf 102260621656071) (lf 12013723795) (lf 12013723795)) (node (lf 131403519221903) (lf 963865985285799982) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843434573) (lf 5903633721598635327502) (lf 62127843434573) (lf 62127843434573)) (node (lf 15638143161) (lf 8191291221909447508030) (lf 15638143161) (lf 15638143161))) (node (node (lf 50031738707979) (lf 927836086473162780) (lf 50031738707979) (lf 50031738707979)) (node (lf 93696104730989123407757334) (lf 7896125300132025040954) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061472918) (lf 8559982885914686996500) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211559))) (node (node (node (lf 1220741) (lf 3391851) (lf 1220741) (lf 1220741)) (node (lf 11476983971) (lf 6862963501421172195358) (lf 11476983971) (lf 11476983971)) (node (lf 11953832472922519257092) (lf 1130488178260787212) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 135805324288167) (lf 7969714100451206758426) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 43433863667727) (lf 86867458637831) (lf 43433863667727) (lf 43433863667727)) (node (lf 11611234467) (lf 837764097012875308) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921869) (lf 5903651734897633214476) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040714415) (lf 8191183122324250886182) (lf 16040714415) (lf 16040714415))) (node (node (lf 7822230218758660702340) (lf 113258019799045) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3288719377) (lf 837768494254080052) (lf 3288719377) (lf 3288719377)) (node (lf 6107619411) (lf 7305604285601620901902) (lf 6107619411) (lf 6107619411)) (lf 3416479)) (node (node (lf 18143888187405) (lf 95665967710236) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178124557991190806554) (lf 102262903619642) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777877) (lf 7010591491709087449108) (lf 1777877) (lf 1777877)) (lf 3359031))) (node (node (node (lf 598021) (lf 3187075) (lf 598021) (lf 598021)) (node (lf 12148088997) (lf 837756396002263070) (lf 12148088997) (lf 12148088997)) (node (lf 98531217785703672605851654) (lf 1130507970409906202) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257833) (lf 8560289133987883630618) (lf 15638257833) (lf 15638257833))) (node (node (lf 7600842271574514024582) (lf 94566321848325) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 95119232770189) (lf 963864886713696300) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062962225558880396) (lf 7305631306099873546252) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811059) (lf 1044938479454978096) (lf 811059) (lf 811059))) (node (node (lf 7895918115861830975622) (lf 8926396506) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550840499) (lf 98963563429940) (lf 12550840499) (lf 12550840499)) (node (lf 119311307530389) (lf 7674638246268285353998) (lf 119311307530389) (lf 119311307530389)) (lf 3162383)) (node (node (lf 17044242358287) (lf 6040240156) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685099180) (lf 112158508269644) (lf 12685099180) (lf 12685099180)) (node (lf 8389304349) (lf 6493947550754970746902) (lf 8389304349) (lf 8389304349)) (lf 3522881))) (node (node (node (lf 1646761) (lf 86863432089605) (lf 1646761) (lf 1646761)) (node (lf 1035923583082487942) (lf 927828392979054622) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1646665) (lf 1130525564072607792) (lf 1646665) (lf 1646665)) (node (lf 1941707) (lf 7969822190140798730272) (lf 1941707) (lf 1941707))) (node (node (lf 10805715085) (lf 98964972896308) (lf 10805715085) (lf 10805715085)) (node (lf 8707709976289488437388) (lf 95665028251694) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405666967751) (lf 855787292689154060) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523800631) (lf 891817192441036862) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805780631) (lf 774706000279355420) (lf 10805780631) (lf 10805780631)) (node (lf 103915996995733) (lf 113258019799094) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441748167) (lf 8191291195521168441358) (lf 119311441748167) (lf 119311441748167)) (lf 3244315)) (node (node (lf 105014166282391) (lf 963882476215304220) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823216705591) (lf 1035941172449427534) (lf 69823216705591) (lf 69823216705591)) (node (lf 14966972575) (lf 8560009908611962896406) (lf 14966972575) (lf 14966972575)) (lf 3457359))))) (node (node (node (node (node (lf 548869) (lf 3424597) (lf 548869) (lf 548869)) (node (lf 105014032031895) (lf 112158642372636) (lf 105014032031895) (lf 105014032031895)) (node (lf 69823216672799) (lf 963886876812034132) (lf 69823216672799) (lf 69823216672799)) (node (lf 14967054497) (lf 8191147084731138834454) (lf 14967054497) (lf 14967054497))) (node (node (lf 1812062219) (lf 94567060045852) (lf 1812062219) (lf 1812062219)) (node (lf 3825541159) (lf 954849990877544478) (lf 3825541159) (lf 3825541159)) (node (lf 5436416069) (lf 5903597691702104670220) (lf 5436416069) (lf 5436416069)) (node (lf 2056395) (lf 999902482107449376) (lf 2056395) (lf 2056395))) (node (node (lf 14027202705) (lf 98964502642695) (lf 14027202705) (lf 14027202705)) (node (lf 91276186993368266130636814) (lf 837765196524503086) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 122609439694991) (lf 7969849200743446724620) (lf 122609439694991) (lf 122609439694991)) (node (lf 2023639) (lf 891820490975920196) (lf 2023639) (lf 2023639))) (node (node (lf 14563877013) (lf 954849988058529820) (lf 14563877013) (lf 14563877013)) (node (lf 846777897163571364) (lf 1035945568885194806) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 122609976631495) (lf 846759203250028564) (lf 122609976631495) (lf 122609976631495)) (lf 3178785))) (node (node (node (lf 1335435) (lf 3342687) (lf 1335435) (lf 1335435)) (node (lf 2214846489) (lf 117656200593436) (lf 2214846489) (lf 2214846489)) (node (lf 175925618933792) (lf 117656200904790) (lf 175925618933792) (lf 175925618933792)) (node (lf 15839592644) (lf 8191291199919214952470) (lf 15839592644) (lf 15839592644))) (node (node (lf 81000834017446539126980612) (lf 6040027141) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15637815465) (lf 7527082324569524437036) (lf 15637815465) (lf 15637815465)) (node (lf 1663051) (lf 7674512144379207122956) (lf 1663051) (lf 1663051)) (node (lf 8523751535) (lf 8560289137286418513952) (lf 8523751535) (lf 8523751535))) (node (node (lf 1220629) (lf 112156226453509) (lf 1220629) (lf 1220629)) (node (lf 131404458745999) (lf 95665833852974) (lf 131404458745999) (lf 131404458745999)) (node (lf 12396716465226405969936) (lf 7010438366023221690382) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1007675) (lf 8560226107782356140102) (lf 1007675) (lf 1007675))) (node (node (lf 86871821664394) (lf 94565516541980) (lf 86871821664394) (lf 86871821664394)) (node (lf 3825655833) (lf 927843785336537146) (lf 3825655833) (lf 3825655833)) (node (lf 1549287205854937112) (lf 7231844334202947633172) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 3375405))) (node (node (node (lf 188423) (lf 3441009) (lf 188423) (lf 188423)) (node (lf 29140078370853) (lf 774706005782396958) (lf 29140078370853) (lf 29140078370853)) (node (lf 14295802051) (lf 1130491476929937422) (lf 14295802051) (lf 14295802051)) (node (lf 1108016365787996326) (lf 7010555466210603302938) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 96217938927759) (lf 86870479306782) (lf 96217938927759) (lf 96217938927759)) (node (lf 11745452171) (lf 918828889500385324) (lf 11745452171) (lf 11745452171)) (node (lf 100344827885064449117683724) (lf 7010456379322219577356) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13577312605488510992432) (lf 8191246172719034187814) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 30238650327059) (lf 116557158940756) (lf 30238650327059) (lf 30238650327059)) (node (lf 97318524526761) (lf 7822347327737772490804) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134419) (lf 6493974567954688507918) (lf 14430134419) (lf 14430134419)) (lf 3383707)) (node (node (lf 1302559) (lf 954862082686615580) (lf 1302559) (lf 1302559)) (node (lf 103916399583387) (lf 927853679464792140) (lf 103916399583387) (lf 103916399583387)) (node (lf 6376087579) (lf 936852086518841364) (lf 6376087579) (lf 6376087579)) (lf 3277113))) (node (node (node (lf 598057) (lf 3441021) (lf 598057) (lf 598057)) (node (lf 56628540203047) (lf 86869740535838) (lf 56628540203047) (lf 56628540203047)) (node (lf 127007486189767) (lf 1130512368859136032) (lf 127007486189767) (lf 127007486189767)) (node (lf 893003) (lf 7231862355198526914592) (lf 893003) (lf 893003))) (node (node (lf 5435957263) (lf 837765192095219719) (lf 5435957263) (lf 5435957263)) (node (lf 103915728511117) (lf 1035922479812231212) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535523106831) (lf 6494001588452941152268) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023603) (lf 8191246178216592326704) (lf 2023603) (lf 2023603))) (node (node (lf 1677910037) (lf 8456454151) (lf 1677910037) (lf 1677910037)) (node (lf 837768498751226002) (lf 98964368916532) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 972894631594852500) (lf 7674674275065304383502) (lf 972894631594852500) (lf 972894631594852500)) (lf 3195157)) (node (node (lf 52231030431771) (lf 918836583665713180) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228341807) (lf 954876376740692046) (lf 4228341807) (lf 4228341807)) (node (lf 52232909938719) (lf 7674539171474529533974) (lf 52232909938719) (lf 52232909938719)) (lf 3260741)))) (node (node (node (node (lf 548871) (lf 3211609) (lf 548871) (lf 548871)) (node (lf 122608365592731) (lf 113257214492700) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819316910) (lf 116556688998484) (lf 12819316910) (lf 12819316910)) (node (lf 1777873) (lf 8191183113528157863958) (lf 1777873) (lf 1777873))) (node (node (lf 13624254603) (lf 98965106622492) (lf 13624254603) (lf 13624254603)) (node (lf 7046766629) (lf 963857190132301854) (lf 7046766629) (lf 7046766629)) (node (lf 7047094345) (lf 7010402336126691033100) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 7674701306558673305632) (lf 1941613) (lf 1941613))) (node (node (lf 1812111379) (lf 8926216246) (lf 1812111379) (lf 1812111379)) (node (lf 91277957943849737030778894) (lf 918829989817319470) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781650092566125297862) (lf 8191327223218675843084) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023609) (lf 999907981544636486) (lf 2023609) (lf 2023609))) (node (node (lf 7969822190145161576596) (lf 86868935032860) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 846777897163456660) (lf 126450683035702) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 122609976533143) (lf 5903651739295679725588) (lf 122609976533143) (lf 122609976533143)) (lf 3326241))) (node (node (node (lf 1597603) (lf 3424615) (lf 1597603) (lf 1597603)) (node (lf 10625473221738958618640) (lf 8456454172) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 13624729795) (lf 8322416730) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 6125039693076896153626) (lf 1892455) (lf 1892455))) (node (node (lf 774698310208405636) (lf 7516422151) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3154485291) (lf 918828887084285996) (lf 3154485291) (lf 3154485291)) (node (lf 13893214411) (lf 5682272791614206427148) (lf 13893214411) (lf 13893214411)) (node (lf 7449927759) (lf 8191210142822503530532) (lf 7449927759) (lf 7449927759))) (node (node (lf 83418980840614172431630340) (lf 112157702848519) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8781505959783715651726) (lf 95665834033198) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027448465) (lf 8191029986742780477454) (lf 14027448465) (lf 14027448465)) (node (lf 14093884496544902529086) (lf 8560289163674697580624) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 837756402512576650) (lf 95661135872028) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12416622745) (lf 954865383906115642) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 8191075026037589147668) (lf 14564384981) (lf 14564384981)) (lf 3359023))) (node (node (node (lf 1237127) (lf 3359091) (lf 1237127) (lf 1237127)) (node (lf 10773132750418941878276) (lf 6862999530218191224862) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 14295867589) (lf 1130488178931875862) (lf 14295867589) (lf 14295867589)) (node (lf 62129454243913) (lf 855787293628678170) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 113810124955787) (lf 918828890909671468) (lf 113810124955787) (lf 113810124955787)) (node (lf 26941055082509) (lf 927836088755142700) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 6051252709085342334988) (lf 130306155323589) (lf 130306155323589)) (node (lf 974965) (lf 8560118009296671146032) (lf 974965) (lf 974965))) (node (node (lf 84023517546404981246148614) (lf 117656804606038) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 97318457409680) (lf 954862083089530932) (lf 97318457409680) (lf 97318457409680)) (node (lf 5973385285) (lf 7305631307199385174030) (lf 5973385285) (lf 5973385285)) (lf 3260681)) (node (node (lf 52229017165851) (lf 98964368424988) (lf 52229017165851) (lf 52229017165851)) (node (lf 9224227824150620029098) (lf 954875279644983372) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389353557) (lf 7231979442191768993812) (lf 8389353557) (lf 8389353557)) (lf 3473723))) (node (node (node (lf 1384583) (lf 3383707) (lf 1384583) (lf 1384583)) (node (lf 88859811120685952419553286) (lf 837756400565698590) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 127008023044291) (lf 1130525563401519142) (lf 127008023044291) (lf 127008023044291)) (node (lf 909355) (lf 6789194540624220913696) (lf 909355) (lf 909355))) (node (node (lf 3288604689) (lf 95665833492485) (lf 3288604689) (lf 3288604689)) (node (lf 130303739076749) (lf 810743596478529582) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465414) (lf 7010555458514021908492) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 137455463973042) (lf 999902483718062136) (lf 137455463973042) (lf 137455463973042))) (node (node (lf 2214797333) (lf 8322416645) (lf 2214797333) (lf 2214797333)) (node (lf 11363716797751741530132) (lf 102262903357494) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 52232775721031) (lf 999902480899489806) (lf 52232775721031) (lf 52232775721031)) (lf 3326229)) (node (node (lf 52231030431759) (lf 102260621656092) (lf 52231030431759) (lf 52231030431759)) (node (lf 4228309023) (lf 963883577471844430) (lf 4228309023) (lf 4228309023)) (node (lf 69825364418639) (lf 6789122477532624715798) (lf 69825364418639) (lf 69825364418639)) (lf 3227975)))) (node (node (node (node (lf 286739) (lf 3359067) (lf 286739) (lf 286739)) (node (lf 8191075032088930599054) (lf 116554273030172) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228325425) (lf 1035945568885227606) (lf 4228325425) (lf 4228325425)) (node (lf 122060287901856) (lf 972880883672088598) (lf 122060287901856) (lf 122060287901856))) (node (node (lf 11476885643) (lf 112155286536197) (lf 11476885643) (lf 11476885643)) (node (lf 11342766245) (lf 86869875048478) (lf 11342766245) (lf 11342766245)) (node (lf 14564270279) (lf 5682263784414951669772) (lf 14564270279) (lf 14564270279)) (node (lf 8389501005) (lf 7674728328156437577760) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013707411) (lf 8321941511) (lf 12013707411) (lf 12013707411)) (node (lf 97318524477583) (lf 954858786836348974) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092566125265038) (lf 7010429358823966933006) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1908953) (lf 7969876249829001691198) (lf 1908953) (lf 1908953))) (node (node (lf 50031738724379) (lf 94561624227868) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638307581975) (lf 126452159529014) (lf 34638307581975) (lf 34638307581975)) (node (lf 8191327264458147414166) (lf 7010456383720266088468) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3260709))) (node (node (node (lf 303109) (lf 3260777) (lf 303109) (lf 303109)) (node (lf 2617548835) (lf 8322416668) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 126452293828710) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 7010483408616565243930) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 918828891648401540) (lf 9060712476) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3959808043) (lf 7822257251347178405932) (lf 3959808043) (lf 3959808043)) (node (lf 13893197963) (lf 7674521151578461880332) (lf 13893197963) (lf 13893197963)) (node (lf 7449731119) (lf 8191147093527231856678) (lf 7449731119) (lf 7449731119))) (node (node (lf 117110136316053) (lf 113258758094926) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719405) (lf 98964368441396) (lf 3288719405) (lf 3288719405)) (node (lf 1728595) (lf 6789095451536813932558) (lf 1728595) (lf 1728595)) (lf 3195139)) (node (node (lf 15944730714125) (lf 95663551791132) (lf 15944730714125) (lf 15944730714125)) (node (lf 11585104751532957909034) (lf 963872583160873018) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14564384921) (lf 7010555462912068419604) (lf 14564384921) (lf 14564384921)) (lf 3424565))) (node (node (node (lf 204807) (lf 3539315) (lf 204807) (lf 204807)) (node (lf 12148056227) (lf 810734800385507358) (lf 12148056227) (lf 12148056227)) (node (lf 56630151012419) (lf 1130525562327777302) (lf 56630151012419) (lf 56630151012419)) (node (lf 1908967) (lf 8191210137324945391642) (lf 1908967) (lf 1908967))) (node (node (lf 7600770206283894702214) (lf 1035922479140667399) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11068532859376786292748) (lf 963864884297777196) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1062963875027697860) (lf 846764700271378444) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 974947) (lf 936852088397889584) (lf 974947) (lf 974947))) (node (node (lf 118208171548823) (lf 117656200593413) (lf 118208171548823) (lf 118208171548823)) (node (lf 3691421747) (lf 963869284625989684) (lf 3691421747) (lf 3691421747)) (node (lf 5704818709) (lf 8560009904213916385294) (lf 5704818709) (lf 5704818709)) (lf 3244301)) (node (node (lf 34636831121423) (lf 113254932594716) (lf 34636831121423) (lf 34636831121423)) (node (lf 9224227823600260169882) (lf 963882478899740748) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389353501) (lf 8191291198819703324692) (lf 8389353501) (lf 8389353501)) (lf 3375425))) (node (node (node (lf 1646737) (lf 3506559) (lf 1646737) (lf 1646737)) (node (lf 783718705347707014) (lf 918821193858514974) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8486466154191170060422) (lf 855780692867924016) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288176133264657432618) (lf 8191147090228696973344) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10805715087) (lf 837768490630152199) (lf 10805715087) (lf 10805715087)) (node (lf 8707655931444491223180) (lf 963865983540707374) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858300615) (lf 8191147079233580695564) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023543) (lf 8191291218610912624696) (lf 2023543) (lf 2023543))) (node (node (lf 5972959257) (lf 8456732677) (lf 5972959257) (lf 5972959257)) (node (lf 103916265447603) (lf 112158508154934) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511432038939215151174) (lf 8191210130727875624974) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3277079)) (node (node (lf 105014166282395) (lf 102263037575196) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523341855) (lf 113258019897422) (lf 8523341855) (lf 8523341855)) (node (lf 12913148743045081579550) (lf 7674566193072293806102) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3457357)))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 8191210140077751713934) (lf 116556688949276) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926021652528) (lf 1035945569556414550) (lf 175926021652528) (lf 175926021652528)) (node (lf 15906709701) (lf 8191210135125922136086) (lf 15906709701) (lf 15906709701))) (node (node (lf 24740957921293) (lf 116557292929052) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879653541) (lf 86869875327006) (lf 11879653541) (lf 11879653541)) (node (lf 15638012101) (lf 846758103201513484) (lf 15638012101) (lf 15638012101)) (node (lf 1941677) (lf 8191246169420499304480) (lf 1941677) (lf 1941677))) (node (node (lf 14161207443) (lf 102262098051079) (lf 14161207443) (lf 14161207443)) (node (lf 96218744414351) (lf 963865986091106350) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434569) (lf 6124994650483552600078) (lf 62127843434569) (lf 62127843434569)) (node (lf 135255501242552) (lf 8191327250706466537534) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 85232590831888008332066826) (lf 954857684640038940) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 93696104730988573316399126) (lf 918836584605384762) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798001593970114710) (lf 6493974571253223391252) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227943))) (node (node (node (lf 1351813) (lf 3457387) (lf 1351813) (lf 1351813)) (node (lf 12013854883) (lf 7527046288075924013086) (lf 12013854883) (lf 12013854883)) (node (lf 11953868501719538221060) (lf 1130491476795719692) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 128108608413863) (lf 8191075029336124031002) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81604190059559036492267526) (lf 86870479028254) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12550774955) (lf 7600977387255553949740) (lf 12550774955) (lf 12550774955)) (node (lf 5436448837) (lf 6125012663782550487052) (lf 5436448837) (lf 5436448837)) (node (lf 131407076245678) (lf 8560118003799113007142) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 954862087049461892) (lf 113258758373454) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 7583703087) (lf 837768495193604148) (lf 7583703087) (lf 7583703087)) (node (lf 14430150867) (lf 7674539167076483022862) (lf 14430150867) (lf 14430150867)) (lf 3449251)) (node (node (lf 2214830101) (lf 98959670804508) (lf 2214830101) (lf 2214830101)) (node (lf 105016045559987) (lf 102263037837370) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564368537) (lf 7969822183543728963604) (lf 14564368537) (lf 14564368537)) (lf 3424567))) (node (node (node (lf 335889) (lf 3219847) (lf 335889) (lf 335889)) (node (lf 12148121765) (lf 954849988058726430) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821732469624815622) (lf 1130517866014703642) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908937) (lf 6493992592248802672672) (lf 1908937) (lf 1908937))) (node (node (lf 1187857) (lf 94566926483500) (lf 1187857) (lf 1187857)) (node (lf 103915460059277) (lf 1035922479141044268) (lf 103915460059277) (lf 103915460059277)) (node (lf 1062963875027648652) (lf 7674566187574735667212) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 679987) (lf 7674701315354766327856) (lf 679987) (lf 679987))) (node (node (lf 963853893275631750) (lf 9060614234) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12148170915) (lf 98964368736308) (lf 12148170915) (lf 12148170915)) (node (lf 117112149942421) (lf 8191147080333092323342) (lf 117112149942421) (lf 117112149942421)) (lf 3211535)) (node (node (lf 34636696870935) (lf 126450682740764) (lf 34636696870935) (lf 34636696870935)) (node (lf 103916332548268) (lf 112158642487372) (lf 103916332548268) (lf 103916332548268)) (node (lf 8389238813) (lf 6789095455934860443670) (lf 8389238813) (lf 8389238813)) (lf 3547567))) (node (node (node (lf 7379454317793767374980) (lf 86863432089607) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1035923583015338118) (lf 927828393113272350) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4899528773) (lf 138001461510206) (lf 4899528773) (lf 4899528773)) (node (lf 1941675) (lf 8191183119025716002848) (lf 1941675) (lf 1941675))) (node (node (lf 11879456909) (lf 98964368424965) (lf 11879456909) (lf 11879456909)) (node (lf 1433647) (lf 95665833558062) (lf 1433647) (lf 1433647)) (node (lf 114912858267791) (lf 936852085981970444) (lf 114912858267791) (lf 114912858267791)) (node (lf 7986798679) (lf 936853188714823742) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416393367) (lf 810734797835190300) (lf 12416393367) (lf 12416393367)) (node (lf 103916265447589) (lf 116554273030198) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881991) (lf 8191327224318187470862) (lf 122610110881991) (lf 122610110881991)) (lf 3375389)) (node (node (lf 122606352326807) (lf 112156226453532) (lf 122606352326807) (lf 122606352326807)) (node (lf 69823216705583) (lf 113258020077646) (lf 69823216705583) (lf 69823216705583)) (node (lf 122609976598687) (lf 8191093041535610290198) (lf 122609976598687) (lf 122609976598687)) (lf 3178833))))) (node (node (node (node (node (lf 90119) (lf 3424599) (lf 90119) (lf 90119)) (node (lf 122606218076311) (lf 954876376337989660) (lf 122606218076311) (lf 122606218076311)) (node (lf 69823216607263) (lf 1035944469373599828) (lf 69823216607263) (lf 69823216607263)) (node (lf 1827025) (lf 846777895082197014) (lf 1827025) (lf 1827025))) (node (node (lf 9597722763) (lf 95666437472284) (lf 9597722763) (lf 9597722763)) (node (lf 7046766631) (lf 963857187716382750) (lf 7046766631) (lf 7046766631)) (node (lf 5973286981) (lf 6124958620587021942796) (lf 5973286981) (lf 5973286981)) (node (lf 2056363) (lf 1044938478381236256) (lf 2056363) (lf 2056363))) (node (node (lf 7674638256168252850316) (lf 102258474139655) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 91277957943850287122169894) (lf 837765196658720814) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609439662223) (lf 8191210129628363997196) (lf 122609439662223) (lf 122609439662223)) (node (lf 16577781975) (lf 972885284268736580) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416458905) (lf 963857187447488540) (lf 12416458905) (lf 12416458905)) (node (lf 846777897163571348) (lf 117655261069366) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 122609976631447) (lf 7010438369321756573716) (lf 122609976631447) (lf 122609976631447)) (lf 3211553))) (node (node (node (lf 1597579) (lf 3514795) (lf 1597579) (lf 1597579)) (node (lf 2214846481) (lf 126450683035676) (lf 2214846481) (lf 2214846481)) (node (lf 4765294659) (lf 126451354222682) (lf 4765294659) (lf 4765294659)) (node (lf 15839592612) (lf 8191327228716233981974) (lf 15839592612) (lf 15839592612))) (node (node (lf 81000834017453136398098436) (lf 9060433948) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 15637881001) (lf 810742496966901804) (lf 15637881001) (lf 15637881001)) (node (lf 5302231115) (lf 7969660049559096819724) (lf 5302231115) (lf 5302231115)) (node (lf 7584211023) (lf 846773497975144484) (lf 7584211023) (lf 7584211023))) (node (node (lf 46732801187861) (lf 112156226453511) (lf 46732801187861) (lf 46732801187861)) (node (lf 7010555477762724118670) (lf 95665968070702) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027448525) (lf 7305586271203111387150) (lf 14027448525) (lf 14027448525)) (node (lf 2056379) (lf 8191327255104513048646) (lf 2056379) (lf 2056379))) (node (node (lf 102265185853586) (lf 94566321848348) (lf 102265185853586) (lf 102265185853586)) (node (lf 3825639465) (lf 927843786141843514) (lf 3825639465) (lf 3825639465)) (node (lf 12691760790363645214744) (lf 7305631310497920057364) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3391789))) (node (node (node (lf 319495) (lf 3457393) (lf 319495) (lf 319495)) (node (lf 88253503491431971867082756) (lf 783713200205316126) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747322053) (lf 1130507969604599822) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108013067185733798) (lf 8191147086930162090010) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 113810124972175) (lf 810742499852582956) (lf 113810124972175) (lf 113810124972175)) (node (lf 12550758563) (lf 918828890305691692) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082885) (lf 7674539165976971395084) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577312605488510795824) (lf 846777896827027504) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 47832447049751) (lf 116556554731525) (lf 47832447049751) (lf 47832447049751)) (node (lf 97318524526737) (lf 927840485325258804) (lf 97318524526737) (lf 97318524526737)) (node (lf 963886882651390098) (lf 6789122473134578204686) (lf 963886882651390098) (lf 963886882651390098)) (lf 3178761)) (node (node (lf 18144022454295) (lf 963869282075574300) (lf 18144022454295) (lf 18144022454295)) (node (lf 105015911276715) (lf 927853681746493516) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909840411) (lf 972880883537870868) (lf 52232909840411) (lf 52232909840411)) (lf 3309881))) (node (node (node (lf 79791760605869320014184452) (lf 3473789) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 88858040197222780681601030) (lf 86869874753566) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023060679) (lf 1130517866417356832) (lf 127008023060679) (lf 127008023060679)) (node (lf 892971) (lf 846768000148488224) (lf 892971) (lf 892971))) (node (node (lf 2214731789) (lf 927837189810274350) (lf 2214731789) (lf 2214731789)) (node (lf 130304812916909) (lf 1035922480617537580) (lf 130304812916909) (lf 130304812916909)) (node (lf 52232238784527) (lf 7010510422517748121612) (lf 52232238784527) (lf 52232238784527)) (node (lf 2056403) (lf 8191291214212866113584) (lf 2056403) (lf 2056403))) (node (node (lf 2214797335) (lf 9060728922) (lf 2214797335) (lf 2214797335)) (node (lf 1482805) (lf 98964503232564) (lf 1482805) (lf 1482805)) (node (lf 117112082825364) (lf 8191183109130111352846) (lf 117112082825364) (lf 117112082825364)) (lf 3227925)) (node (node (lf 34636696838159) (lf 927843783054671900) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228341791) (lf 954876379022393422) (lf 4228341791) (lf 4228341791)) (node (lf 69825364451407) (lf 8191048005539336503318) (lf 69825364451407) (lf 69825364451407)) (lf 3342661)))) (node (node (node (node (lf 155659) (lf 3227993) (lf 155659) (lf 155659)) (node (lf 105014031999119) (lf 113258019799068) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819316894) (lf 1035944470984310868) (lf 12819316894) (lf 12819316894)) (node (lf 14564335777) (lf 855787293360242710) (lf 14564335777) (lf 14564335777))) (node (node (lf 10403045515) (lf 3624108039) (lf 10403045515) (lf 10403045515)) (node (lf 3825606697) (lf 1035914782559649822) (lf 3825606697) (lf 3825606697)) (node (lf 7047159881) (lf 7674485122781442850828) (lf 7047159881) (lf 7047159881)) (node (lf 8389533805) (lf 7969849211738563002400) (lf 8389533805) (lf 8389533805))) (node (node (lf 1812127763) (lf 7516635143) (lf 1812127763) (lf 1812127763)) (node (lf 105015240155307) (lf 927837186790375470) (lf 105015240155307) (lf 105015240155307)) (node (lf 8191291231262545068174) (lf 5534689832924518449166) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577798361) (lf 999913479102775376) (lf 16577798361) (lf 16577798361))) (node (node (lf 1269787) (lf 86869740339228) (lf 1269787) (lf 1269787)) (node (lf 34638441930775) (lf 7516930102) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804653068439) (lf 6493947549655459119124) (lf 135804653068439) (lf 135804653068439)) (lf 3178789))) (node (node (node (lf 7158066364012550996100) (lf 3457383) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10805829785) (lf 126451354222620) (lf 10805829785) (lf 10805829785)) (node (lf 14161600707) (lf 8456634458) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 6493974574551758274586) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 918813498284261508) (lf 9060614172) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3020251171) (lf 94564040228908) (lf 3020251171) (lf 3020251171)) (node (lf 13758980291) (lf 5903633720499123699724) (lf 13758980291) (lf 13758980291)) (node (lf 7449927727) (lf 8191327236412815376420) (lf 7449927727) (lf 7449927727))) (node (node (lf 83418980840616371656237060) (lf 112158508154885) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8781505959783715618958) (lf 95665968349230) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432137) (lf 8559964868217642598414) (lf 14027432137) (lf 14027432137)) (node (lf 14093884496544902398014) (lf 8560289168072744091736) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 18143888236565) (lf 918829986595848220) (lf 18143888236565) (lf 18143888236565)) (node (lf 101716906541208) (lf 954865384040333370) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564384981) (lf 8560009907512451268628) (lf 14564384981) (lf 14564384981)) (lf 3408175))) (node (node (node (lf 1368199) (lf 3391859) (lf 1368199) (lf 1368199)) (node (lf 95119098552483) (lf 7527082316872943042590) (lf 95119098552483) (lf 95119098552483)) (node (lf 7822338331541218279556) (lf 1130491477466808342) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129454243881) (lf 936852086921494554) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 113811198697611) (lf 918828887084204039) (lf 113811198697611) (lf 113811198697611)) (node (lf 11068262641749675245580) (lf 927836089560449068) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912724033677) (lf 6125039685380314759180) (lf 114912724033677) (lf 114912724033677)) (node (lf 958563) (lf 855787295105073200) (lf 958563) (lf 958563))) (node (node (lf 84023517546408279848181766) (lf 117655261069319) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 97318457376912) (lf 954862085371232308) (lf 97318457376912) (lf 97318457376912)) (node (lf 7852466261) (lf 7674566188674247294990) (lf 7852466261) (lf 7852466261)) (lf 3293449)) (node (node (lf 18144022421519) (lf 98964502642716) (lf 18144022421519) (lf 18144022421519)) (node (lf 9224227824150620029082) (lf 963882476483821644) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6107602973) (lf 7674701299961603538964) (lf 6107602973) (lf 6107602973)) (lf 3506491))) (node (node (node (lf 1253509) (lf 3408255) (lf 1253509) (lf 1253509)) (node (lf 127004935774371) (lf 7896125284738862252062) (lf 127004935774371) (lf 127004935774371)) (node (lf 127008023109831) (lf 103365904982064) (lf 127008023109831) (lf 127008023109831)) (node (lf 811051) (lf 846773497706709024) (lf 811051) (lf 811051))) (node (node (lf 5436088337) (lf 95665833492487) (lf 5436088337) (lf 5436088337)) (node (lf 130304812884109) (lf 810743598760230958) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364644900102929465358) (lf 7231916387398939181068) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389566549) (lf 8191210153817619808312) (lf 8389566549) (lf 8389566549))) (node (node (lf 3825410069) (lf 8926494832) (lf 3825410069) (lf 3825410069)) (node (lf 93091568007182266614972436) (lf 102263037575222) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 52232775720983) (lf 7305766415188206534670) (lf 52232775720983) (lf 52232775720983)) (lf 3162391)) (node (node (lf 86441664369572614550798358) (lf 1035930175722176540) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341879) (lf 963883578277150798) (lf 8523341879) (lf 8523341879)) (node (lf 52232641437727) (lf 846764700942467094) (lf 52232641437727) (lf 52232641437727)) (lf 3260743)))) (node (node (node (node (lf 548899) (lf 3391835) (lf 548899) (lf 548899)) (node (lf 8191210140627843104918) (lf 1035944469373550620) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228325409) (lf 117655261102166) (lf 4228325409) (lf 4228325409)) (node (lf 843875) (lf 999902481436360726) (lf 843875) (lf 843875))) (node (node (lf 13624369291) (lf 113254932381703) (lf 13624369291) (lf 13624369291)) (node (lf 11879653543) (lf 1035914784036143134) (lf 11879653543) (lf 11879653543)) (node (lf 15638012103) (lf 5903624713299868942348) (lf 15638012103) (lf 15638012103)) (node (lf 8389500973) (lf 7969876233336327274528) (lf 8389500973) (lf 8389500973))) (node (node (lf 14161191059) (lf 9060712502) (lf 14161191059) (lf 14161191059)) (node (lf 105015240155279) (lf 954858786970566702) (lf 105015240155279) (lf 105015240155279)) (node (lf 8781650092016033906830) (lf 8191020979543525720078) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1908921) (lf 7674737351848366751806) (lf 1908921) (lf 1908921))) (node (node (lf 50031738740763) (lf 837764092583575580) (lf 50031738740763) (lf 50031738740763)) (node (lf 93696104730989123407855654) (lf 8322416694) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571222) (lf 7674539170375017906196) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3309861))) (node (node (node (lf 565253) (lf 3309929) (lf 565253) (lf 565253)) (node (lf 11208532131) (lf 8456634396) (lf 11208532131) (lf 11208532131)) (node (lf 46734412161093) (lf 126452293927014) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777095) (lf 7305631313796454940698) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1171471) (lf 9060728860) (lf 1171471) (lf 1171471)) (node (lf 3959775243) (lf 837764094731173932) (lf 3959775243) (lf 3959775243)) (node (lf 1679437) (lf 7969669056758351577100) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 8560081975002093977638) (lf 16040911055) (lf 16040911055))) (node (node (lf 810731505810817156) (lf 113257214492679) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 62125695688749) (lf 7822257255745224917044) (lf 62125695688749) (lf 62125695688749)) (node (lf 5839167571) (lf 846761401870663694) (lf 5839167571) (lf 5839167571)) (lf 3227907)) (node (node (lf 1946378261) (lf 95665028186140) (lf 1946378261) (lf 1946378261)) (node (lf 11585104751532957909018) (lf 1035930175722438714) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14564384969) (lf 8191147083631627206676) (lf 14564384969) (lf 14564384969)) (lf 3473717))) (node (node (node (lf 598023) (lf 3252619) (lf 598023) (lf 598023)) (node (lf 99517413531813) (lf 810734802667208734) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687948871) (lf 1130491477735243802) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257833) (lf 8191291202118238208026) (lf 15638257833) (lf 15638257833))) (node (node (lf 7600842263877932630150) (lf 94566926385196) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11068532859376786243596) (lf 963864885774172204) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 936861435992506508) (lf 7010483400919983849484) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974931) (lf 972880885416919088) (lf 974931) (lf 974931))) (node (node (lf 118208171532435) (lf 126450683035653) (lf 118208171532435) (lf 118208171532435)) (node (lf 3959857203) (lf 963869284760207412) (lf 3959857203) (lf 3959857203)) (node (lf 102762974708232082422267924) (lf 846773496498749454) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3260685)) (node (node (lf 52229017165839) (lf 116553870131228) (lf 52229017165839) (lf 52229017165839)) (node (lf 103916399665325) (lf 1035940071327088716) (lf 103916399665325) (lf 103916399665325)) (node (lf 8389304397) (lf 8191327227616722354196) (lf 8389304397) (lf 8389304397)) (lf 3408193))) (node (node (node (lf 1384601) (lf 3539327) (lf 1384601) (lf 1384601)) (node (lf 8486285992611741450374) (lf 7896134291938117009438) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489772093574) (lf 855780694478536752) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958125) (lf 846777895753285664) (lf 1958125) (lf 1958125))) (node (node (lf 11879456911) (lf 98962086723589) (lf 11879456911) (lf 11879456911)) (node (lf 8707709976289488486540) (lf 95663551856686) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858300559) (lf 846777894411108364) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523800679) (lf 8191327247407931654200) (lf 8523800679) (lf 8523800679))) (node (node (lf 5973155865) (lf 8456732679) (lf 5973155865) (lf 5973155865)) (node (lf 101716973740197) (lf 963883575726948406) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151126) (lf 8560145012202737745934) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293463)) (node (node (lf 122606352326811) (lf 927853678659469340) (lf 122606352326811) (lf 122606352326811)) (node (lf 34638576148527) (lf 113258154115150) (lf 34638576148527) (lf 34638576148527)) (node (lf 14967038159) (lf 7969714098252183502870) (lf 14967038159) (lf 14967038159)) (lf 3408207)))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 1138823) (lf 1138823)) (node (lf 1318945) (lf 117653784674332) (lf 1318945) (lf 1318945)) (node (lf 175926021652512) (lf 1035945570361720918) (lf 175926021652512) (lf 175926021652512)) (node (lf 15906709669) (lf 8560145016600784257046) (lf 15906709669) (lf 15906709669))) (node (node (lf 42334217805837) (lf 117653515763717) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416524453) (lf 7527055302971760164908) (lf 12416524453) (lf 12416524453)) (node (lf 14564335817) (lf 7010429357724455305228) (lf 14564335817) (lf 14564335817)) (node (lf 15906480301) (lf 7969930276531855818784) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013756563) (lf 102262903357445) (lf 12013756563) (lf 12013756563)) (node (lf 105015105904783) (lf 963865986225324078) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843434513) (lf 6493929531958414721038) (lf 62127843434513) (lf 62127843434513)) (node (lf 1024123) (lf 8560289153779092930622) (lf 1024123) (lf 1024123))) (node (node (lf 102815008776339) (lf 963864884028997660) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515577) (lf 918836586887086138) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 6789122476433113088020) (lf 1777753) (lf 1777753)) (lf 3260711))) (node (node (node (lf 1613957) (lf 3285391) (lf 1613957) (lf 1613957)) (node (lf 12013887651) (lf 7895981169550786134046) (lf 12013887651) (lf 12013887651)) (node (lf 11953868503918762827780) (lf 792710506875322380) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 131407143297191) (lf 8560009910810986151962) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81605370651179753903570950) (lf 86868935032839) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11611234443) (lf 7822338316140471222316) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 6493947545257412608012) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722695761) (lf 855787294433984550) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 954862087250813060) (lf 113258154016773) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 7583703085) (lf 7896125296833490157620) (lf 7583703085) (lf 7583703085)) (node (lf 14295916739) (lf 7969687072256372719630) (lf 14295916739) (lf 14295916739)) (lf 3482023)) (node (node (lf 2214830093) (lf 837768490630152220) (lf 2214830093) (lf 2214830093)) (node (lf 105016045559979) (lf 1035930177198932026) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564368537) (lf 8191183112428646236180) (lf 14564368537) (lf 14564368537)) (lf 3473719))) (node (node (node (lf 598033) (lf 3375485) (lf 598033) (lf 598033)) (node (lf 6641602578041397330052) (lf 963857187447685150) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821735768226848774) (lf 1130525562596212762) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1908905) (lf 6789140497428692369440) (lf 1908905) (lf 1908905))) (node (node (lf 1140973581) (lf 94566456066055) (lf 1140973581) (lf 1140973581)) (node (lf 103915728511141) (lf 94565516918828) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 7969714092754625363980) (lf 1695823) (lf 1695823)) (node (lf 111830139851395718072385586) (lf 7969849220534656024624) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 963857191877664902) (lf 8322236421) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12148170899) (lf 98964502954036) (lf 12148170899) (lf 12148170899)) (node (lf 119311307415701) (lf 846777894545326094) (lf 119311307415701) (lf 119311307415701)) (lf 3244303)) (node (node (lf 52228882915351) (lf 7516635164) (lf 52228882915351) (lf 52228882915351)) (node (lf 12685050028) (lf 1035940072803582028) (lf 12685050028) (lf 12685050028)) (node (lf 1826911) (lf 846761402407534614) (lf 1826911) (lf 1826911)) (lf 3178821))) (node (node (node (lf 1138699) (lf 86870478536732) (lf 1138699) (lf 1138699)) (node (lf 1384489) (lf 7896161313535881281566) (lf 1384489) (lf 1384489)) (node (lf 5436416071) (lf 1130525565012131902) (lf 5436416071) (lf 5436416071)) (node (lf 2056431) (lf 855787294031331360) (lf 2056431) (lf 2056431))) (node (node (lf 14026940557) (lf 98964972994612) (lf 14026940557) (lf 14026940557)) (node (lf 34637904994343) (lf 95665967775790) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609573945487) (lf 972880883000999948) (lf 122609573945487) (lf 122609573945487)) (node (lf 7986798647) (lf 972881985733853246) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563877015) (lf 86865042718748) (lf 14563877015) (lf 14563877015)) (node (lf 103916265447573) (lf 116556554731574) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415303) (lf 5682272796012252938260) (lf 135804250415303) (lf 135804250415303)) (lf 3408159)) (node (node (lf 105014166282383) (lf 1035940071326973980) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823216705567) (lf 113258154295374) (lf 69823216705567) (lf 69823216705567)) (node (lf 122609909481630) (lf 8191102048734865047574) (lf 122609909481630) (lf 122609909481630)) (lf 3211601))))))
set_option maxRecDepth 524288 in
private def p30333 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aac5955031804e12d481850798e0a16542cb842f08e5411e2a290788b8317048235069a0d2280c5e585cf17b541e62dc8598a0ef062c1d750758b721652839c1bd037e32a2838cda91a2613946d3506f99ae07046d1506d9aea3c6c2728f18a0d7007c01081a4a0d341a42ec85d3181541a650d85cb1455419e30b86af0dfe099431947c98e3e1f22832c03b007e418a394c71f0e511ea642487a8a0c716ec2b450619c5e36740da8cd0a0bf3cdc20f505d856a405a7a0c2b51e813eb616c868a8f931ca47d687c88ff721243fd505b8bc61caa82cd05919aa06d47195059835e06ec661505790d21d0c20e50438aa6410a82ac2b1202d20b619a882ca0a70d541d08396a0a33eac3e647ad90da1eb281fd03f00cd413e188831707a920b615683068ff320b442c87f8a09b16bc2c9504b8d5618c23a5c8570e96019a3c6c803045a1f4c3c64c4982fa01f2620d04b1892310c2c681c71881412e0e781c9189a163462f4c4f98d2315c622858d03b6313a824c80b0edf216c3b750478b8601f2816c1872059213e431884f0dbd40d611690350ee5410e821812b208b20343b2c85d0ec9410e24385aaa083019c050903fa05e1d2281ec10b02953e660bf81588ea73e643a9503188ea145a815d02b20622cba81dc3e3173140e61ab8359166940de1cc88710f7b21643de485190b2214436f475b90b61d6a81ac8570f11409681a9025183140d62f185ed17e940ce1f483ef16d940c61fb8b988fff1ffc817c85d0ea540b6080807ca0570fec1fe8afca053040c03e47b7905e1eda407c80f10ae20023a6c0670e9a20fc40885aa8f27215c3c950279e6e10720d4c6e70dc2409a0d3c1a90046069a813c5b30b2d40962f38beea0470ac41dc502182d205dc2bb47d187721f442e4501f885e10a42b0501d86c60d847ee47d18fa21f7440f50118e024042403c859100d406e3ee87d0905f21244174fb38e4a0fec7d9486b866a0c223e4c86b0f921cb6390872d0db20ed280ccf5710bd405e39283e31f653f0e3498fc28e7f185c39f50158dee1aac395501381ee0352808c1470739403e22b8630a01b0d842b08441005d402e0d981bd1b29402619a8420a00f12b426a5005893a01f27cfcf9f00cd1f1e41187c69ff314ec2bb483d8b5a3fe233ac83d0ce9400e38f86f90e5d21862a88f1c8e771cec43050018a361b1a7ffc2c30d153ff606885129ff7113426a4fe99fd2201a7fcc53d0b2d3fde3758562902b21b440a47318e421cc27fac6b10e613fce2108ff190c2218c3eb4fef8df61cba7f6c1190349166e08c8160869b14fc2a0802e86970d34039834a8b2b166c37185949fd71acc39086fb08061cb27f4c85910e13f9e25a84b3005d3f9639086f70d561cb231ac6170c693f8e35b846f0e0e19227f0c4ad1f0d20e614d82950c4d1d163a288390ce9207679d8f650536189a3a0c741103916f62de807c9fbf218c40b4fdd896212bc0174f559eaa205a7edc02b034910c604b8431024200ba7ecc313069d3f5e19f86c49fab3ee44384fd38df217b439547f590921fd27e8c5190a253f3e430886310853f361d2839b02ce108a7e5cf3510813f26349883b0d8a1eb443688409f0f1a7c7c34fc78d4a3f16390872c9f870cfc3634fc181a20b0c204832c9f7f0b0c1964fbd9f5a21aa7dac721055a3ed27ddc7b11f732164416483b855a0cdc18347b3907619d239fc4570c691cf630b86a10d021cb4435887110e61d1439e873f108220b43d98635060e0c2c2288667016e143c28c86c69f6f0be407e834e9f6b0fcc19a87331f520c1a7d9c35907691cae390872a9f63036c06c808f01ea03dc7388e03038e39127d7c2b5067a0c1a7d6c86d10bd3eae42487b29f531ecc42488729f4f09d435c82789f4b013c13a86b91ec93e8e01c8f97026d3e8603387c51f3f20fc3a64f9d885211ca056c03905ca02b27cdc7651f3321743c34f97822e04543764f9586b60f327c9c49309f614ca74dc6e50dd6164a74cce991d3611fc74f4e998902122c74c4f918076060c03e4f7b8c7a125c7bd4f8f8c7e1a2a7c6c051085a12b42384f8b9d16120c7494f89852e0a541794f878e4e0af43454f85895a1a2a7b9c2b91ee50bb601c82ed09a202c27bdc04f1ef53e0e027829900f93e0608981369eff044c0c181369efb01d403980691ef709e401684749ef3162c2c286ec9eef061c1194f75881e104c1e58f738d720caa7b8c051092e01f27b7c2e506a13db6393840e9ed70bac7b34f699ece02bc34f82f29ecf00e4056479190ba1e4200ec04f00393d9614a804f046e09e27b1c04f0532007613c801d00f93d86027829704f5000600980070002019c22c87470fd3216c3f44f5f8a5e01f27aec7210df610143994f5b894201f27acc6bb0a2d16de38285b70b253d5e43687c89eab1cec4374f5388d200ba7a8c3a1083d3d3e1ad838a8fb721dc21087438e861f6a7a6c14703dd3d2e221802e9e9309747a1c44d0c553cfe37886970e511f2e3908f430e8a217c79f87cb0e7621bc39787310d9a19843944f3f876e1b4c79f4f4790de3d1643187ca9e871c843e4886b076e1b643974f4186ae0ed279fc3b90cce1ca23fec75b10b61ff279ec67510de20ee431883a9e770d8413c4f39866a1acc1f9841d0e5a3cde3ea8f3590da21aa799c42d08f13cc6038807706a1) (ReplayFast.packedGroup 6 0x23c0d2514781e602d28a2c1db1a95049e37983a106aa049c1b6513787da44da887c355221d450e1ea836302c145061cf841ea27f0a347cf513d8eae1da289dc071069d44d67cf9134a27304842a38027034944de0a38701073144d640885a6a267423c1e651318232056a1ccc3a106aa0e62884c3f1055a4422897c1a71c69449e40f8741203621d4893512d8d6e1c1c2378642a257101441a51298ce60eea893c3ff0e621cbc33686d9077544963598730a2470ae4196512185721a2a88fc25d071544761ad908f1f29446e84783d2a1b31adc86c4b298d662ca288cc14708ae15e288bc17902b1445612e8626a227099418351119faa419a887c6170dfe21427e4c6b51f91443616483d0a217192c322510981761ad4184474f8e9e217a883c74b0ebd441634482f6a207051c3808ff8a2030d641db50ff82fe057a87ec29904f542ee5cb90bb171d43ee19a841ca1f314f42b150f78882158287ac35b070d43562f990d4a1e705ec0ac50f184ba43be34e862aa1db1aec34550eb8782103a874c2bd0799439e1ad86eca1cb0b0c20950e38122036a870c2bd1f29437e16382c9069943760458f66a1b7094417950cf8e06433a86cc46f0a19435e32a9030a1ab0fd47fa442b8856113a869c6970e513fa67f48576a1a3192c2288642a19f1954866c6430c8e19dc35c90c59072431413a50cb9f7a1ca2864c6b90c85431e11c825ea18b08dc3135019885211c2404c72920320eda3a8c8090ea1430e29e8560a1830a6c13a50bf83060eba85ec4390fce019a85dc5d513bd112634d84490c4942e6427886ea16f0b0c19850b5811e034a859c119216305f40ac50af85460eba856c183026d42ae16183cca15338dc2b88e3aa14f023c06d50a59f2e04da851c25d0709428639a875ca13f05343b78738a1331134844c53d0b5a1582827c527095a3fee34d8ffaa097023c06a50478232068a81ec527095a1432818c69b089a1892816c0f901b1408e08c8158a01f16542c9854502b1403640385749fdf03dc06c4fc9855a19d2287c6810a1d3ed621484749f631ecc415473d8e421cf27d1c36320193dd61068f748fa31c943e84f6f838a3ec27b4c04b2131313e00f9030988331046274f41866e3f2279cc1811f4521b601c8f6890c71c8479c485d8dfa403a42dc6b31f69216630b908890af054c82348558e4e413a429c7251e812136022903c9093185c8254847854640b241fc72520452076027881c907705f41d748378d5220ea41ac7211fdd20ce07e8f6e87731c941dc4129806604a2318c6170c61092601a8248849700d41254247806a091a21dc037087510e601b8438887b00dc21e40a580620292050c0310141028e01880a2814f00c4053414d808a05320a5c0450295053e022814e829301140a4412d806604b205ec0430179030602180c0817f010c05f40c38086030a134c04704d109ae023826a84cf011c133412f806604ba21fc037087d093601a824c84db011c136412b806604aa22dc04908b51176024845c88b3012422c445f8092117a397c7210e5d18ce30b86328f4f218c3d3474f90da1d3a414c86d10511eee43687ba8fcb20fc3f2479f907e1e7a3cac83f0f291d5e41f8756904f20fc41a4761907e1d823f7c83f0fdd1cde42b87368fdb215c41947e390ae1f8a3cec8570f391dce42b87728ecf215c3b347dd90ae1fb23dcc7dd0f711eae3ee87aa8f071f743c14809904e20223c0c8270f0119d64248674904b212442347b590b21ed2402c85910091f4e3e988248fcf1f4c3f348138fa6204a401c7d310051fce3e987f29047208c41b47a190461e823cbc8230f2d1cd642e87348fc321743f0479990b61e6236fc8550dbd1d4642986de8e9f213436f40678ea2019a3a4c74f00cd1d1e3a480668e731d1c03340198e72006239bc73700311cd639a8018a13b17ac1ff8197076e1b7439083b90ce61b643368733102f21bc43188170b913fd63908ff4876b1c941da43bb8e4a0eea1dbc725076d1cce39087328b931c8c2e4508380a2420a842c0512109420602590809f3301347cc50138096404a7d2c2951f493e9e0278fa6815b03f40564f9d80a23e727e0c6bb1f81166e026859a9fa71ac47e94f958e4e3e527bfc03b1efd3dee14d8f7a9f0300ec7c042ed81fe0bb27b5c0891ed509d6027827484ef013c13b4279809e09e213ec04f04f911d6028847488f3014423c447380a211ca238c05108e111de02884769e670144799427b809e09ea79dc04f1e750f5639383d4816700e405940af807202ba09ec03b027904e601d8138826f00ec09b40d78096035a06dc04b01b5056e026815a82bb01340ae4161809a05820afc04d02bd036602580d881a7012c06940d580960352058c039016102d601c80b4827700ec09d4159809a056209fc03b027d097e01e825e889f00fc22743cd8e4e0f321e7c727079d0f4639383d087a71c9c1e94f3f8e3e3cfa843c04b210d41fe38f907ea1370c04523509981a6024484bc0930d15425603381290eca1d22849d093067a0cfc5515093965a0cd4574509188ea10bc376508f85920b1c376908d8a861514017504382e200dc821508b9d663b1c1c88e00a1131aac319508781f213dc840508589ea420e2168472a103024c06a507f8e461c846185079a0f201442ca507d8dee1be460f507b8d66)) (q (ReplayFast.packedGroup 6 0x474e04380f31ece02bc8c580d323a312b435d9120a39f09cc8e6c6b90651472e01481f921e547262a984dd821604b226bc4dd0cf6135a3c6c0ef0f1a148a8e3c361058e0f4a8d1c47d084e04ac8d18438a38b060409c42698c5e09a28e1c69d0c4d470600380a2a37f18bc134845f0f471fcc3d14f85889e1a6c7c251bd8ede1e640a48267038a0bf406951bb806203ac39c51b98c7215fc23a51b78cfa1a2426c51b5805200940d551b3837604aa8d8c10d035e04aa8d7c4970c7a1a6c7c28472a35b1fcc3bc4e238aa6109c21c451580e202ba287c50f0a2923c602480451c4523961f983e507d62dba471c8f111ca0fec471513b80ee44ea8d5c1492353005413351a78dc6158a8d2c6770d021362890c69f2241468e3f3876ca3433e5c09c519f89061d2a8cec07b069d466e7a88ff123331a3c8cbc6f10e51463e21286c5104a1f628c6c4c909a21a2a8c0c28b006a01140b48f9ea13705c40858571029915662ac86ec829f059408581e90256053c05f509189fa035a744c11f01120f0c0d5414f8ece1d7a03fc07f1d1e053c749848d2319208629384708f37047c3764793821604aa3c7c29504e91dee094800f01411c3e34d8626899b1c3c376426b822604e20a7c07f0e2a3a3a03fc06300be0194247848b0902121c7498e8d1d163a2403f8df1029e03e407f81051a96335c738808104d61e3c31084df09f2398c74882cd0ade07a405f875f0ee61e4c0a58015049109ae2458e8d029e03fc66b80f91a96041473884871d1212047458429091e3a4c23d84b70a5211cc316863d1cd213348c7823504d51336166826b8c42398a0a7c07f1be2121c74484811d1610a4028848b1d1a123c749877b00c6019423d8c63200a0a6c15082a7054a39a47318e791ce208d41c88821096e133c26384cd19ae0b343cd8d4b09fa11c4239856b0c5a18dc135868b0f4202443bb80d5038a053a3cdc05f00ca0c04040879b04cd208614d8e691be20a9c73c8391054a39c429984f909fa13ec7488d4b04360cbc0f4909a8f1f123c74984871d121204745842908f61884731848b1d1a019423985330c5a18f407f81051cd2335c738823506021e3a11fc10d036a04aa03fc4811d1601442438e8909163a342478e930ef6017c23d91811f3a137c27e8d4b00fe12dc267852919ae4014040829b05420a947348e631ce20c0416680c10eba029203fc48b1d1a120474584871d1211ec8c08f9d09fa352c27d84df22c216442c4856b210a10a48488e91007e01442478e930b3e017c631844f0c3a158c376868b022208fc017807f012a38d42e281e30bea02fc3b08820a303122c74684811d16121c7448051091e3a4c3bd80650c5a18dc31e8e692302465c07c80ff020a352c66b8e710c420c0473182350f1f0b34134878f0491465e23d84811d16121c744842908e200fc028848b1d1a123c749877b18c6401429982a1054a12dc26784c7099a398c7388cd70d1608d4166918f1a96024406b80d50582055c017518f80be0194180808104d21e6e052902f0f35460629686572009424627c858d08e13e2e04480ae8ef71dec74784871d121204745848b1d1a123c749806b00c611ec631918f0a92465c6d1919909f213f427d84f50a4e188430e8e630d16466c37586e30a7a424431e8e69046a46740be8e7906d23e2c8c0906ea33b352c7488df10436042c2b781e9150e213453787710ba61d94095519b8ef6463c8cb8562a33310a487c8470a32f463c3bd8e8f090e3a240bc8df102621204745848b1d1a123c749807100c611ec631844d0c3a14cc27c84fd09f613d47488d4b04361a2c2b781e9232a460471a8cd7010606e40cec5c50339465604a81a4a31f1dec74784871d121204745842909163a342478e9300ca11ec631844f0a4e188423884731cc618b4383863d1cd208d48c78da302f2060c7cb8df11cf20e44135879b0f22092c1b3813ca31f1dec74784811d16123c749847b090e3a2421484730c7a39a411a848b1d1a131c63184cd0c6e1a2c238856b099e335c0388063024a07042a88f8b06d239e40be8df1021604ac8c787631a961dbc04880d5038a21327c5c06300ca092c3b5812e8f1f1e643c7477b8ef63a342468e93090a3a2423f8e8b0b72464a3b5c7970ed51dee0c2817f1be21dec2df87151f15464e32a91609f17137c02f847b1d263e2c24484f909fa3a247488d4b085207a422784b7099e335c8379191810202fc051875da05e1d728c7cda300c6017c25b84cf19ae41bc040812b227a028a3bdc5b90ef646363068e8c8ef711ec23f84851d16406474440c1810203020cec10f033a052c3b9877aa317021c07980d48e5b3cd47ab872ca3131c948c386750f9a21cc39651878daa1b6c8c2cfc523073d1c1da5181811603fc0574f53a11a45a42c981571ea545fe7f3914ca2fb0d541d0836aa00b00fc802517b881a03442075179869a15928bbc6d9076945d607180e11ce545ce04280bea2e303bc0728d44a2df0c84209516d8aa204aa8b5c6970dde1ca28b4d08d0b2d459e37b8fe51faa21228b2c6e50dd6165a8b1c2b5061145862488fb4a2bf08d412344498c4a11247da515d81ee0d228adc36321cb0f4c87283cea2b3061409f5157857a0f428aac36307a5454e0bd815ea2a303d406c514f8eca1dc28a6c6b70d15452e04481a4a293) (ReplayFast.packedGroup 6 0x4c0e6d9827f00524bfc76d82871d6609e43818275051a3a9c97e8c7306ce4ac42a281211c864c0c982c7191dad4c0e31d8e0100ca018498184911da2154c8e4924ba4961db2981c63b1c02018402e827f021200ac959847109be03246ab92950ebe1d9c2a8812ca5ff09fc0148c730e22125c38d93011f2e3b5c7598db305023a9c3108ed10aa6195476b863b1c020194030805d0046008400d8029005631cc239847509be15ac84685970b4e1bb4283880b023e355c3ad92fea5fb1c5c97e53018c7a09e297ec3ad04fe00a46398edb051a0a1c7538eb304be4bcc13c82750d3a0ae497e92d8a5ff4a5472152fd85ee132c7c752fb84ea3aca97cc1b525a94bde24b8474a5eb141c06a52f3a466097a972d2f119d518ee13f863b1d8e05f497283aea053008400d849920514bc625b92ef81f602ba976c56b0ada057c0fe8ed88c770a4c76d8c7304fe00a41428eb30c7609e2975c1af1cdd4ba638991d4a5cb4b9408e8c7325d63acc14092e91d4d4bae9758edb25ca31cc31dc63b23a94b269648d56a5d74b9408e8c73051a0a4c7538ec725d31c0c95852e584fe00a49728edb050e4b7a972cc7325ca4752973c0d51aad4b96088811b0e220e1a971c4b7097e4b860578ceaa5bf09e475952dd839e072470081191c854b6e2a48553089e3b4296cc4290922113a96bc0eb097e028a96ac08301454b4e23f8458a06b059c0e3903502954b4614c83aea59f19ec28b52cd893601f2965c08101be02fa964c3211d9d4b1e8ea815a8427039c0708ceb0426355a962c20b23a54b0e63981c5039e4b068e98d56a57f04640ae52bd810e03cc05752bba316102492952b985423dc2898c1c5039a074c70091311c854ade2e281e30372262295ac08910d9467e024919ea567006c010807c847308e41b252b186ee1bb2957c4c301454ab624f84f90afa11c2955c7050e0611d2954c049084e42f2953c1d324894a9629685c0a54710a48b0847125431adc322529f86fe42b28d8c16d23614a7609081aaa5370dfc7bf408b81160234345529989ce075c05f5225852a489294bc4e5017d4a560ed9172a4bb00cc92e5293806605c4245925ca52307e48e9528f841242d2946c2e706954a2e04084bf014944c60bf9130a513260c4c485e713214a1e0798f66807300e407d807c89ef13dc280868a90a70f94429472d87d20ac439650698df60fbc1d090271f892f2683492871792176c2eb89fc97934a1c50a85dd17914a1e2ea85cd0ba227e2942c5030a121a2a188c31106361a2a941c10d036e15548d14e2388f601d43ef8e23096e02ba940c57102950b5e086836902510b3e167866705ad49fe24b863d210544fe01a816b008a123c89f527d8aa248be917812aa4f714148405279804e035a93bc50708e149d601280d2a4e70a0411a824aa4e30a9c14f8626a4df141c825526d8a7a16bc2b2526b8fde3e7c00284589f3708b47cd812aa4d3124428390189eb704147ad5267894214cc25b843aa4cb00dc2438f9ea4c70bcc17c80fd015d4986151883aa4bf012c0348331069d49767cf87690255496e079808701a5496604180a0a4af05e4088813884af01dc12b813e825f04bc3a3477b8e961d1c3aa87650ef504be3b2812ea4ab03dc18b834ea4a7021c06b524981ce020c924525182f607ec119524f830204fa824c16b0ade052c82485a2a49b044c09e524b902616aa918c1792461492605092478ea608b2922c1670295490e3f28774a483031c2894213842648fe27f918aa47b060c09f523b90de0ede7a283b6a4730a7c17a5237810e02ba91ac6770cfa0cb2919c69d0c4948c60888136a45f1db440985a2a45b1f94408522b8b1216443765229853209e2913c11102f20572912c23704bd488e07e8f66a4430d8416383cca18319248608642a43f18ac1508624a43b06147c0521b9a023aac1668ed8a4331c3437652178a7617224dbc6fb1f89221e44389b6a42b1c1c4ddc53d0dd9217630b885c9373079c6a449b5a1a63f3c7eb4887910e26ea4d9c17d02bd26be414885e910f26d44dc868f110e1ca4352885f1e6a416c4d789b2936311bc3838592935f26e42e685d1136242644d75213889a158282dc6f920b5484634e82f6a41f432c395520d8e761ca2905d01b10ee3f12904c35b0709481e1f78fc4a40b1d5405052039f8a19b41da51ff867e0b428f5c7070c853f5e3498fd6876719bc1d9884e93571d143d248898856113c2148592910f221c44491ff135e1a6c4dc86ef0de226c44d585bb089a158431585690a8209548f551ffa3fe26e2900c6a507d246228ffc5d1136947f632a871ca3f7115c7e985ed10e61fec27651f98c960ccc36251f78c9640c24d6c3ef135947d629390069e931a7c7a44441888210ca8f9c4051e9947c6226869b0c560e0c2b351ef870615a28f6c22307ea1f6c7e248e98d1e176c2ea85dd0e521bc457688e916253d3e1ad8f4e91d32c24226869b0c5600f412a88e90b7615842b4854123d704d47ee91e49e9f3d3c1c28183027147a637283d2a3cf3cd47e251e58d36135426d862501fe197c32e807ca3c71b8c38e51e19f961caa88ac69d22294476393911ca3bf046c08e84cc9043208422751dd8372076c8c841538052008c0a99168a3b73e5c8e251d986d2091a8a6c47508e23e348a651d782ba475608e811b0dd9))) (q (q (ReplayFast.packedGroup 6 0x2043028ed903d2139c05f47e78312008400d81191c861f9c7698495007201f467580f51aae08c430292b71db11f9e08c8e4300ca3b6c38d8ed5091a06243888db3006601840848021003600ac02487e71da2126c23e803900fa33ac06e8083233e49743aa8549014640fe25b844e8fcf012408c8e43091a00cc03087e719d606d404180eb207e4b5a3f3c1191c86008c97892828e2336cc0b2817102de380476b87111d8d1c6e24f871a8e2331cc97444a389be138c2728ed91aae084406a426382f6061c84541518ade15c476c92691da501966d9826300ca1c5476b406580ca05442cf87171b663a9c0118021003600a4763838d06d24c0c4e242638e2a128a0a8cdb302a218ec17d802104c6128e2a88ed684c7128c13141519b66054431dc1bd1cdd14562668ed682a336cc032815108fa380428a82fb838233aa178c2f10cfa0bea28ac1651d4e01840848023004200a401c80fb1ece061c43682cb1d8e0ae41b4812d0ed21e548af92fa88fb008408c8e43035e06d47378ceb02f600e20a8c07508f6125c25084a3093a3b4c76a8ed71da205c423e8e01023205449758e4288fb128c76b8171093a3b4424b8ed3084e128476a847b00ea042401185710a2a1fa43b792d3086f4a0426f84e50fcd05460198061004631cc08c8e43036a33ac94880af1aae12dc23e40659b66019470081191c8610dc0db815088fb0394954443798e6188431d8ed082a336cc0328e0108fa1c440a88e6f02f610dc03081090046008400d862124ba3b4406e807d1ee212847698ed5234603ac25b92e088fb31cc0b8847c8e2300a494541518e2236cc0328e010232390c0d7816d086e01840848021003600a463991df23923b54250807d02fe054476b85532516497407380e1258233aa945c049008e3b4c9808eb2a393477c21b80651c0204647218db32516472476b528b81de06bc0b680610212008c2a9925d1f36012402181c5039a3b4c933cd5725ea3b628efcdb300ca380408c8e43035e05b421b8061021200ac03a80dd23923b5c2a9925d1f36012402181cd1da6355c76c858d24ed472603290919c0231cc8ef463b8aa611f68ef8ed6886f0194700802b08f611f476986211da2121c2428ed71daa05fc2c092b30a5a11c2032cdb300c20424011801b005605040b2863b1da6125c3108ed100ca121c2428ed71daa4ab476c871b1cde10dc7b8818b25921ddc3d090911aae13f423980d70c5a18f417e8eb3211609b2848c165090e3b5c00d81090056121476a92ad1db2125c38d8e6f086e3dc496487750ec246e402f8c732122137c94a91b39c861e6e090879aa123006c7b884970056472221bc1d3090a3b5402f816501f203fc6ab8ceb0376020421b8787045910de0dd805f205e1d94051843723651c6e0c481032565019631d8ed30c423b4424b8db302ca01140198061004200a4848926700e2037439c874b0ede1d5438d92b11cde00e408180f519d63b546ab928b0596019412f526782ca01140198061003600ac7b892c90eea499c7cf52c9831239bc0c592b1892e0504084802b25623b642be847524ee18f46ab908b25ba0522958c14103a64a9c0a4856b1ef6422a933c1891cde125c07780e11daa355c27e91c98b6a11c2848c63b1da618847688db300523b5c8e4825f24ce187c2a9849702ca01140198061004600ac63992b1087e1f84406874721220b6c057914d0ad6169a848cceb05ee03ac06f82b91daa42446ab52b1804612dc05784c319d5499e2a98165008a00cc03080dd0e9947266d9863b1da61884768855302ca011401980610046006c1b3835f04ba47241c387690fca3e7c21f80dd096e3dc4058818719d6039c73751798046008400d802922f118ee6d9847d0c763b5c38892438ae20594022803300c2042401184270aa610f43ef87e10fd21dbc3a384592502037426f80b90fcf0714973463b88fa1f9c31d509b8282008400d802901ba01f40c581891d8e422c737838f04ea038496447e7828200a432a82790e36422a23ec47d0e2118ee6d98165008a00cc030863b1dae128c3108ed1084e426c2b98ed92486019c3f385550879490e010801b01ba01f40c48e6f01de180476a509b884e128c02280610212008400d814d0ee21dd43f087ef1f3e116406e84df00fa062473780ef24ce3b5231dc63b0e231884768451582ca011403080230942127476a8ed12376388c675406180c23b1c1428eb304fe00a428a82788c77154c213909b248610f228ac0611d8e0a4c32a8eda84c7062401c406586be0e1a030c7111db60a34753802904fe018412f869d050e3acc13a82b905ee098c81880230a2a0eba030c27f00521c4476d82871d6609e41468ea70042006c0118263069a1524030810918e60d9c09992b11b6619040968ed30eda204c03285bb1dad019631d8e0100ca018497f471198e61c446d9871b024a008400d80290046098c981c34d0ac54bfe2b885a6a5fb1c0c13c428183e6474a131d2fd04fe00a41318edb050e3acc867827884c74bf4769863b1c02019413f802918e61c6c76b8571219e09e475982811d4e188476884270e2236cc2a9843d0fbe1fa43b7845d04c6426a388c7111f2d48b691685a2a5fb09fc01492ff1db60a1c75982790e0609d41468ea725fa31cc7cb930304be4bcc34e82b909224b6417b80ab2565) (ReplayFast.packedGroup 6 0x124c0c5475180ca3b6c0008ed7091e1c4492545b9892613f423840a780ca3b6c0008ed7091e1c446d98061021200ac7008045014e16e4768855324ba1d442b5856f0ae23b64769843b8876124c76a80ef01d603947378ceb1aae141c100918a8ea3123c91745b9814e38040328edb00023b5c24787111b661d442dc47f39f3e20442d44751808a00cc0308109005615ac2b785711db23b4c24884710876137c27c874b24ba3b5440092db0c8712dc29145b9814e019476d80011dae1c446d9848f021249f22d3c7f300cd12563818642871f3b3c1c78ec685f7154492e40c18c5a18bc96f40a79c0201140328edb00023b5c24787111b6600cc0308029014e3b4c2b881bd1cde125476882fb01ba03ec07a8103233e1ce46758d571daa1d7c3f484e50182117c17e862f25f512560008ed700ca3b6c24792431b650bee6d98023092a3b5417d857f899e02ba24ac0651db6000476b8711092a36ca2bec1c11b65125624780610aa2125221fc1c50465029e70080651db6000476b848f0e2236cc0308023014e01d424984911daa3b442a992e3092a15bc76c843f01de0884737443f80023b5c6d98553008a019476d848f0e2200cc03087470fc210fa24ac045006631cc2d19135101603ac072876f2391088663980eb01ca33ac6ab820123a5029e6d981bd1cde029c2b58e0100ca3b6c0008ed7091e1c44084822104c7052c3bc88130b510886053856b1c02071402280651db6000476b848f0e2236cc01980610212008c010802918e615440e08ceb23a600e407d8d571ece02bc2d3880b10221dbc7cf814d01ca098c76a8fa704ea132489040a79c0201140328edb00023b5c24787111b6600cc0308023005611c426f8495014e08843a588010afa3b6427c92771daa355c96e8e6f038233ac97885228afb07140008ed70e220424010801b0ade074c0ef81e903d605347378e431aae3b3c07a90b50642098c03e4221838a12540008ed70e220424010801b00560374110843b00fa39bc76c856f03be07a40f5814d1c86355c7678263064242d224ac02b008a019476d80011dae123c3888db3006601843ba87791f3e204c21d8ed90ade123c2d4443b88e213e493b818b9daa03946ab40a7805611d423884df1c0201140328edb00023b5c24787111b6600cc03081090052052c0a4856f1db213e493b8ed51aae039439c875b252a030c72182fd04ea3acc1ca8f751d9d000638880651db636cc0198061021200a40158c73000239bc0538ed3092a062c76a80ef091a10ec23e81bb1c0233ac02292c30e721d6c3b7814b029215ac238847509be1adc2be827505fa030c6ab80d123a515f684587130c8910ee0328edb03163b5424680011cde03bc0538ed3092a167c3888db300660184015857d08e2137c21d8e01023205fc72192b30afe355c02192dd220e45ca21dc0ef1da600cc0308109005631c463780450e723e7c92e876f0ed204a4379843b1db249dc6ab92dd0296052429b87010aea0d543a8443b81de10ea2bec0ef0b0215f4700843b1db115fe73780ef1b6600cc0308507018e3b6421d8e010b0244c443e82ec887701140e982ed9f3e1e2c116418b814e3b4c24a80011cde01940118021003600ac17680f909fa01f4238847301ae062c2bf86b91d8e191419084171d9d0bb66d980011cde06f40538ed30056125438880651db600cc03081090042006c6ab804325ba0384176807d02fe062c7008ec70b7e16e423884df08763b4424487391f3e1dbc3b48149074204a221dc44f096e133c8c88cea85db038496e81bd092a042401585bb0a623e6c22785551da1029e38880651db636cc0198061014e3b5424f82ed1c0205fc95980dd233e1e248d142ed804636cc0008e6f014e3b540de849f0e22019476d80610212008400d802918e64a0c21d80dd01ce426c070807d19d605246ab818b0eee1dc476387a10eca04a41b383691d4e0bb412f82db09ee494c17e928b064641da945c49f231a14ca21dc0011cde029c76a92831b6606f40328edb09060124388803300c2042439c876f08754a0e0e2802303a64b7476c8d5723bf13fc07c80d4887710ec0a450779d6618bc136503f8e16475221dc04900c2019476d84830e2236cc0198f9f0ed204240948367074241dc76340a7809201840328edb09061c446d98033000239bc0778f9f0ed2467c3aa8789021200ac8ef807900e205fc0c58e011d8e10ec76881bd24ba029c2a4903e814f000473780ef0e2236cc084802902520d9c1b48ea704be0b2c0538ceb258608b221dcdb3006601240328edb0906018438880ef0e8e1f84011843aa3bf36cc019804900ca3b6c24180610e22000473780ef0e8e1f8401191df2566126c768843b884e4b8c21d51df80c2019476d87111b6600cc0008e6f01de467c3c48075234638040de8e6f045a074c3f351a3800239bc3888db3023211f4721822d039a1f9e3018ed8800300043028ed88003468c76987e71c0201140328edb0e363b5424681890e2236cc019806118e615cc271800109363b4421384590fd21fcc39c91bb0ef203948e4cceb109a355c0e291d28003138c2b9804500c2008400d803900fa33ac06e80f5237600046ab875b03d24a5a8d1c7e71c0201140328edb0e363b5424681890e220184010801b092a00e403e8ceb01ba03d48dd8d570eb6)) (q (ReplayFast.packedGroup 6 0x59c084818f038e49143bb87750f421fbc00d8d570366030476a813100be084c26f84ff09fa3b64769845900260672109c0e719d6087c0a0800100e601840118c7301ae0bf422d82131d9e105c7638299053e3acc7538395046a099a22dc02301ae035410b8325063e4634057443d9da605463178eda826304240d99034818304240d980ef2069019601b84851f3d006e0d980e1021240d2000c1090002044c0888e431c02019473780c11daa05446ab80e102623b5c21e80ff19d606c400d8ed3206a15cc3008ed88037019473780010226390c0608ed502623b5c21e80ff19d606c422d81511aae044470081090042006c015845d0ad64a94238445d81c240d2098c45b00ca39bc0a88d570002044470081131c8604c476980e102ce071c084802b036608b481a87850ad61d6c23884df22e504c60328e6f02a2355c07080c11daa00040888e0102ce044c72181c7008a0184084928109021dd47cf926500623b4467580ff0261116e0328e6f02a2355c07080c11daa00040888e0102ce044c72181c7008a01840848493093e12647698ed71da24a04932877482a3030476a800118e603e40988ed1087a3b5c0a88ceb08b61dc43f0845d1da6109c95e8487096e153421c445d81f2008c015849309fa4af4239925309921ae48908f6688b700040608ed501f210f476b81111c02019473781670226390c0e381090056052c940856b0ade3b4c76c849324ed054600081111c02019473781670226390c0e380e703620544116443d8042006c0c2849f00f905460988ed1006e00040888e0100ca39bc0b3804500c21e243c5874b24ca11ec76b8185256504c60608ed50002044470080651cde059c0898e43038e008c0158499256606cc098844f0afe12dc67580e70106491c05140c180ca39bc00081111c02044c7218117022a0184084802b01de029c21e8ceb0b5200dc76880c101e6116c76b81b3206a15ac0a8445b8042006c0c292cc818316a4002845d1db600ac0008115022e029c0328e6f01de044470081131c86071c0148d570c0a3b4c28a84e50ebe1f74060845a8c0b16a401b8ed100ca39bc0778001022238040898e43038e04240158491036640d443d856b042a17ec23845a980c200040898e43022238040328e6f0056045408b80a702ce011407781c71f3e1e2c0d9822c8a2b021494b445d8056000408a8117014e019473780ef022238040b381131c86071c0228061021231cc2d487390ede117476992810a2916a601b80351da21884753445d892e042403080010226390c0888e0100ca39bc0158115022e029c21e8ceb01de059c0e3802100521d6c3b78149029615ac98084712116137c7c8929501e6355a053c47b091a11fc76d80a71da510f60d8803101de059c0e3804505d9029e639848b08ba3b5a032c001022e0454010802b18e606040328ed5014e4acc01c8ceb087a1234245847f1db63b5c769845da3721bb221ec1131c86044470080f51aae037422e8ed309ca10f222ec1131c86044470081db0062011403081090056117476b816b0e721d6c3b791730296137c2b5847088bb044470081131c86181476c84e7087b13048ee44378e263e5a053c0a70c223b5a053c47b00ea00040888e01008a044c7218061004600ac0b580a71da612447688037031610dc2b5856f1db210ec7cf88110a9a16aa21bc1111c0205ac084814b0ef2204c2a685a2831707140ef81db24cd029e00081111c0205ac23d807500ca3b540898e430212008c0148571014e3b4424e8edb03161fa43b79281038a076c6ab80c101aa137c22f418b822238042b8816b08f6202c2d440a7822238042b8816b08f601d40848023084e029c3f4876f086e1162053c427006e0444700857102d60114030810918e61ce48dd80e519d608846ab91d31db207142719281235a4b4a032c00103020444700802100361c6c08190291dae01f4768847b0942124c76d8ed30ae2109c03287df0a9a10f2032c0290fd21172000c0610212008c010801b1b6600cc0328edb0e22000476b848f014e0464721818b0ea205ec3f28ed5020640a403e8ed10926154c76980492552497425b81b525c11f966d980011dae154405381191c8636cc0db80a70ea205ec0c580651db6000476b848f0e2236cc03081090046008400d925d025601240218007001a1da47698d570eae1f9407a807d09223b4496b92e508711d460c580a70232390c0328edb00023b5c3888db3021239bc0d7875120863b423a8c1191c8606bc24780610212154492e8f9b0092010c0e68ed31aae3b642c692688317000476b8db30aa2062a23ec0ef01c2039c76a8d5718de33aa0c5c18b1da6037405380651db6000476b848f0e2236cc084802100361d4403e847d02f639bc07780e101ce48bc76a8d5719d615b46378ed88ea3029c3a8818b1da6029c08c8e4300ca3b6c0008ed7091e1c446d9802300521264768842710fa33ac71187e918e21176060845c98e3008c6d9871100023b5c0328edb091e029c08c8e4303163b4c213887d19d615b476c8c6f1aae03843048e6e98df084491f487d81ba039c06f823f1cde355c3b181f901aa1fa426f84ff08b215b476c475198e63b5407780eb01ca39bc67592911aad062e0008ed71b66154405381191c861c446d9810918e61d4409591b1047e11f47378ceb2522) (ReplayFast.packedGroup 6 0x1cc01184df09d6355c10080d480cb006c70081111b6600cc030804900be00040428eb3052a3a9c14c8ec70232390c16b87691f3e01cc011847d1cde019425186091da9019600d8e01022236cc01980610092017c3b48f9f08fa39bc0fe87630fd2000403b8073004611642138ed100ca355c06a85f702bd02161088ec7010a355c02f801b1c0204446d981191c860004639821305423a9c12682d7036a18ec9488cea849b000410982a11d4e006c70081111b660844763836904431da43ca9272842702146ab800100e6008c10080d509be018476d862f08be09b43f84211810a355c011800100e6080406982fd01aa137c030829f054e3a9c76d8235237d080600d8e010422055c0fc801b1c02046472181111b6639bc0d78ed90b8a287a042c01b1c0200040398023010a128c2758ed51db2053c00d8e010092017c0888db3006601843048e6f25ba0384176408580363804024805f022236cc01980610212021400b84590fd61fa43b2873901c203947378ed5029e04ac2a8860f1dad053e00d8e01022236cc08c81b71c850216024805f003638040888db300660464721800100e60184011808508be116431784271db63b4415082a71d4e3b1c0328f9f0e921da43cb82d70a2a06d46754065800201cc01180e501be0192042c01b1c02046472180850092017c0888db30066000403980610212008c3f587e90e6a1ce421380e501be3b44032ced50afe33aa02fc01b1c0204446d98c7302e205bc76b92e91d8d006e639801b02ca05a40b58db31d8e10dc76b401b80ca3b5c38582011d8e00040a0807300c204240118c7300360a6c1508eb321163a9c7cb879b046a36cc721836907521f043b791bd0292076c6ab401b803615ac1008edb04420004015807b03160a540a7805f0426390c75384750c5a3b1c0398061004631cc32888310eca1e447cb8db306d20b5c12681b505963d9c675414f98e646cc12b8ed90056000403d801b0ad6088423884df1db6019476b838f091a122476a8ed109fa20846ab85490abe02146d981b7029d0e3e000802b00f6006c2b5822103160a54753803508ea18b476d804500c20b6e3a4826d9046194212bc001005601ec00d856b0442062c14a8ea7006a11c426f8edb00ca3b5c0228061255a10ec93b82131daa355c721848d220e4a52110c01b00ca3b5c76985730fcd084e639879a84030194982418b88e24a8423a4065803615ac022800100f6018401585710ade3b4c76c8471087649dc26f84f91aae3b5424580651c86044c6d980330e961d5440081131b660e3c00040c181020302032c01b0ade3b642b88ed30056000403d856b08e213e476a848b24ee355c26f843b008a0504030810903b645cc3af87730e96052401a8ea7053e0a54845401b80ca006c3098e6e82a31a6c7a140c181be028a032ced500ca05940b4816b1b663b1c76b8c73086d0196022800100e601840848023005603046d98113022a045c72180a702a20804109814b0eea1de43b780651f3e204c8dd8ed1006a33ac7b38ea704ae15242af818a842700040398023038a076c973420182a200ac0608db3022a045c05381131c860114000807300c204240118c7309be0804768821302961dd43b787611f3e49ac8dd9295006a3b4c6758f67015e355c75385090a06134c16d868a840305440608db30226390c0228061021200dc0328775029611740a64151818236cc0898e43003639bc00080730212008c63980eb01ca33ac6ab91d304423d9c95e81c51db21a7c0a587790fa605447598f890572080406b4151821231cc0728d5701d633ac0608db3003639bc8e981c502961de43e987770f4207fc76782211db2044c721839502a2080626f85a68317168c76b4151800201cc0118f6700f60184015925305fa0ae4136886d0c5a0a84239843c8183006c737800100e601ec0308109005605440c580eb01ca33ac6ab918b24a6071410081ff05fa052c76c8ecf0eee1dd43d087c70fde0304759839504da099c316801708e63b4c27192d28183000426682710181062e0a8804508b61dd401980611f3e000403d802b091a11fc76d8ed30cae11ca0a8c033008a0004030849f0f2a05447cf848d1db60a6c15082a71d663a9c763823506d2092a0a8c01b1cde31cc07580e519d6355c0a882811c8505460728d5701d633ac24f87ef0f3e137c00d8e6f021205440a587790fa6062c1008ed90b4f17142fa451586d2457c1658f66899b00040308299052a3b1c75383690751062e63991d282a303946ab805f000201cc0308023038a07740c580d31d9e3b4c17e832102a24b4c759801704cd127e3ba845a88bb0714022800100e6018401181db0316355c76980d308fe169c0a8445b842621321c7c38f19d613040e0808101450e3e03986431f15084e0e2801b1cde00040cec07700e608ca0a8c14108be18b40608eb3211618bc1538eda818301dc039807b1ec60c841c7401b808a0504000807300c20424011802b02ce006c7218121023e044c6d9803301823b5407780a71f3e1ce43ba87e9109a053495381c503a24b7476c8ecf1aae4a3c19080d524de3acc84584df1da60a9c0a8845e8183006c72181131b66059c0849283037a49143b8876f0eca1e1409585490aaa030476841319dae133476d40c1800201ec015844f099e33ac073822c8037)))) (q (q (q (ReplayFast.packedGroup 6 0x3ff40df8420a48f065454a510b8d523eac412883722163f5a922c6fd10a13eee1838fbb0c65490e7d58825060e1b14885c261221500663cb8018a47f192c88a4ed186ba0aec7685187895a461a917c2c104e60902916c191032e28aa905c513094a19d225dc4bb0d8d06b601381aca3f712b426c41ad805606b28fcc795043147ce04f869905a947761f58420a3b301dc0388348a39303f405851bf9cea38bc0ef8deaa37b0a8c1a44ea38aa23a8a8ddcd491bde07a474251b9972e0cf457e51b3a366385c0eb8d22a367074c0e78d6ca36338c473e81df1bd946b60c1826aa3470af41ad83d707a543861eb90e0a33f14e42f4919189561722800c6a72001461e2938512a2f30b0c1e844d38aaa3742265c4cb09a61a2a8bacee10b8a39128b9c7050b2d45c689d9076a2db022c05742f9a4c6022417c515f895a3e2286dc0fd01691a0633b868109a941be86d81bd20dd44ce35486c4a263195488dc7030c893f6e0138fda9e8710247a1406780ce200c29151178caa433c883c6270c521244214869b089d439e03a8079046541be86d81b71c5d327e83781bd037e327a86dcd8f03663672865c64b0486189a16dc48d05b5426e028846d005d424607f8130a11f0a747d9508b86520c9c35d904aa10b3cc483bc1010465415e04b808909b1410e026804b043540d60828350a0532ffc61785e118453e6674d8f990b3940661b08c7107a9400e3258fd69ffb1a4c16a4fcf8e4614e44274fb381ee0d427d2cc310b9e28e27a5c69b0c4a189c12a8f4a9f4718ac90f825e9f3b0fb45cc4f9b87ea17c48014f898d763ff27bac3ef10713dbe161840907a93d9e1fa85eb0e613d8e04480b28e8b3f5c3a288409ebf025c0d247bf856a0d641328397060e3eac3df4f5b8576436a5b4cb6907d20f8c5c04b69975e0fbc5b44f538d720ca48fc86449e870b0c7ca4f41818e143a79ec6fb1e6a3d5c7e2866d202d3b4e0d88420886f1aa421b4ed184a20902729c5311ebd390e15e82f29c471a9419f90689aaf1ca442f8f5707d21bec80b866d17e11c6e42f866d0e351f462f581970e621cbc336866b0dae1f42638c02500520692637c6b3067a1f6c39849ab866e0ab44d582d48f571eac4344bf1a1963f12546c5fd1ea529f6393911a936f1c9c899487d8dd63e8a3a8c7210ea11cd6347873488bb121c22e40178922005a43dc06d24bd2186393908e90bb012c7b7475b8df61d6a42cc07104d510f6347843c886f1a3c21b4857821e40d212bc5f104ad054e0d8924880df01bc0a9484d8222445a338c6b123f50ece33883b288931a6c22446698cd2461a424c6a91e8120e635289b685af05bc16b482389224a8a410c0df232109a614382688fe30a2c8ec464381fa190a2d3c4970b4d127e24b849e814f12c405347eb826645e23f4c0f325751f9e14d93008fcb1ab442e47e381ca45d23f0c0f122e11f7e37b88588fbb1c1442b47d382ca21323e0c6f710911e8615188328f2b021c9434793830209aa3c7c0f324a51e1624890188f07124c8424779846e3e923bbc4911f391d8e35d80d106611d6e1fd920b1f651d4630b8f3d1fc911f619e905723310d7e1af847c8e6b432c4db471b9eae0ed2389c223083d1c461f4819524160ee232bc6610cce4612321c29d05c20d4231cc29d04bd16960c191a08b431c3c22740638b42018c2d2460f81fe02d2304c55d0dd9181638386468c0301140b5874a8beb17f42ca45a9858a0c8c84b45a78c7a11ca27fc0f909fe082c825457f8cf6144a2afc5b30b29156635d85108a2b04340b881b722d910e601b87e30e96003421c450981fa04c227dc0df0102139c94c87fd0a4513e633b868305e5133607c80d689470a947ad4095812e0254345449f8c6e13ec239448981fe15fa241c83904f111f61ae802e88bf08dc3c7445da45a10e222dc72721cd10f619f90d308773f3c3634437867a1b12213c49308e50e561ca8a8d14fa178454a4395872a2fc42f48c1a872b17bc2f28bf6865f06041194327865e1a0c193438f8d520c2214ac1b71b0d09b64378f452201095e8f9878310ee3d7202fc05f09a908062f88200849b094c12042218d361362109c4290dda0d8401742118df62782100d12b23e61e0443a414f81f604c60448f66825b341c0e08dd2814f02a415f8098810b1544729406590c2374a030cd7d1e561394793405f8d3e3d9c26b401b82ca1e4a00bcf7920310006639801b1c02000481f8ed68003006c70081111b66005c2a88000802f12040328ed28003005c02f801b1c0204446d9800100ee018408480851da601242b68ed9029e497423e92ed1cdd0216015800100f6005c2b5801b1c0211d4316805f022236cc0308109010a3b6c0a7812b0ed2209c32840858056006c700800100f6005c2b5847518e618e48ea4017802e3b4c00d8e01000201ec0158c7325564752032c01b1c02046c08e800100f600ac63980a71daa019476d848f09123b5c768858110424aac2ac40658036380402f81111b660004084829b05420a9c7598ea71d8e0da40328ed70aa2088409640658036424200bc01b1c02046c08e8c73002e12042418130802f006c70081111b66046472181b7003638040888db30002021475982991d8e0a54753836900be0464721806105ae1d8c3b487e90f2a019476c820108b2005c12542018002) (ReplayFast.packedGroup 6 0x7246ba43bb8bc614ec3e79129077621bc3368732a32314ec8c852b7895a4ada9d1cfe51faa1f7a9d0c6cd1f894e7e37c85f10e654e763698728a7371bf439f466f8a6e1be43375399896a033428b526b87d2178c37c853b032a17243e7926a869f03dc1a747458d261d128c1c3e90f931f249cc86d323054e667e286cd0f914cee1fd88388e831a3c394472f8e8221d440f901b07d21cba98fc3f720ba09948288306a3cf0d8416383d49fe31acc8048ff10faa1b348f351559ad239fc0e78e0e8acf11142b348159e6a205429d85e32676416a39fc6ad0e7d447e09e924d22a9428e1f68223233511f61f5847c8ff30f5c8d1835b223e428c7a491ac8dbb4c2c3fc84f28daf1b7436b86d10e370fa432bc657263e1c6c3945241842e023c10d403b807a00ec1c445298a5249029cbc3850b4a0e2a783cdc70aaa3c1a9cacd5103ce37da39bc7670e6e015409453938dba17227f8d0d31fe2402226ac68909a94e460bd859694ff4e4454085e314fd4e462f585f118054e3e07880eb05a94e361fa83ef12fd4e2e234850ca7132b442ea899c906b0fbc41a538787e644929c2cfbd0e6145de37c8e028e5f1cc4397866d22ed154e2a98dc0a7071a2428183308d6b0ad435a53818bf6143a9bfc5e71fe91b660c88bf10db220229bec6a50e614dee1568337071d4de608285329aaf1bec6ab53778092011c985537588a2098498553738d62179c39553719f963f129b7c867104a10da823c08f208d4db619e9000a6d71c1438e536982020d4289ed13d003547b6352833f23d94d9e0c98e3ca43f113426b921f1ca54d9619f900098df0fcc637520781a23e247ac852b08e9213e1aa86f3109d46ae19e8420977f0cf41568ffc976f1bec903479d977e1e745db49ef88c6143a3cec5d513dd1dce3b9879d23554d8e04080bca6c30b94284535f85be48929aec15f02b21c148ea471387da1c4a9adc1811f014d661b183d4a6af03f41a8535599a607046cf526780e204da876c2c321d9488e9339222a3df054422691eea6a712a433a47d187fe1f4280cc2c7203101be035806ea6531be4994530b8dee4c2a39ec6f70e79084e0288212a0e741cc6d681c119c14d467a2905ca69f08ec13e534d81a23d626b9ce8f039e35ca96ec5f725b94d2e15a83b4a0031a448005349857609d2894cf451fbe44a29a3c6a50d8549ce28f84ec803300d400c9272a68b011c022839c886b1b0c21a84c48b7b159c2b1844b0b7944a689485c8a6871c9435982b50ce94d062068218a67f051c56c53318d764cc284ec48f0e951f4684e8f470fa14cf62f88c188f9f406c43b87cf0e8214ec2f18733267719ac2e453398b2e1c1c3bb53378a7a16b42ca85970e0e1ddc2b253358d120caa999c19522014cc6068832aa65f2b7c0ca89a4a65b1aac988532b8d62179c39953298d6217b439953238d664c8a6abc35907f6355a993c2b906554c9638386b90c894c8e3588b10a6431a1c19644438d363f74221802ea4230af49084443888613528f9c2ad066e47ca1a4c2bd06914c7e32b8bf085a70ab419b82d2a3d71ae48f5531b8e0e4c6a98ec11b02c11cd635287348417082c8a44f4f86b60e2c0898f4e886711a4219531b8c4a4b64866531985621d6a868c4a70d8643442764f53a3aa0582160c2c11ea54c5e0be815c9eab3d5482d53158d4a416a989c09503554bbe04492eea30b0ff435982b523094c460c883ff24763f1235ac4ab0d694c3e068821aa01b4034438530d8d060bda901cf351eae480a985c6ab0c691d3e1ab874f232d4c2607a80d4a60f0fa43e553058e5a1e92981cf450db61eca889c2ad066a444a980c03d00760e2a860c46f0e0e1adc8604e0387e64bfa6acce711c06073c6ac5109866a442293bcf4724ed19be390866e9aaf195c6ab52f18e4a3d1497852ff8d663f1236fc6a50d1e2fc2337c6690dbe214480d8871240519a63378668a5f7086c10b808f01ad4bd634b8bf0814b020406f80a4a33b01d48ce52dba5b60f52978c6db109d497604a925c8f771eec3ea52ed88e61652975c33d22654ba619e86a90d8d04ee0c1813aa4a71a5c8698335055a494c43352e78c2e1ab425586748f731ee443450fb87d643ea972c051211a48ac09148018ece2002971c2ad066a47ca970c08b01654b7e24787f2a5bb149c30a52db857a0f7a8afc5fb22bd4b5e0c89276a48b1bbc38f853724891b6e33786db07694b4e0cb819114593c7e3608f1ea59b0ccc17a52c38c964b0a7a9c2731ea54b261ea83d106b60f7a961c39f0e394b0624682eca5772e4c1f58b269e9b088c7a644fb891a13ea95bc6bb0a2510d632584350c494ace2468522a2bf149c8af52b1858610241e852ad86b63dba954c17305d94a9e023804306154a96372871c9f4b3e94951c5cd0bb628b235ac6b50ce93e867d083a89da70ac419f883f1da63ff23cfc04f00a219223bac2670f3e1dd213bc07b04ed4a662288634a52f17342ed8a28a52b0fac41bc265106d1ffe3ff8522a5231a6c3125281832a4a02945c197233d4a1e35386c4a48b185c92252839f2e04f2940d277173149f60ca83e5056a0ee2410c82105a949de1f19100a4df0984319526b8ce60ee2934c0890355499e0118138a4cb07d4119525f8d76143292ec79b0355494e3d482d4a4970ac441f833f0f9a3d5c3d487d52493)) (q (ReplayFast.packedGroup 6 0x2a04490c5db152524762f685f3150d244e386879a921f06142ad91a0921b1a9c41287fb0a364342485c4a70d4e13b247fc541034923ee34982ad066e0b42478c03b0dd240747ff48eb804e00ac0d548df87ae0e1246ec17d26b9052e0b5814a81330b14067809886530b0c19448d98d7244c4912911691af10b497b48d58076013462448d1995a073c64148cda6de466245fcd6106023ae2456c1d503ce37aa0d7c1bb035e32fa3e7c2b5263d18fe2608ee28c3b0ff415a87ce807f09949d5403da6ee194201dc03f007a43c401d423b8dde1d0201dc8ad007a18fc11d88bf0dde244c30e892106b625bc01d88c9873e231a30ec23b0c3a244a45fc8ad119200f41ad88bf0476244c490861d8c3a4c62464c23b115a00f401d839f117e244c4b788c787de0cfc8138f74917f22fc11d890d07de1cd44ad48bf8b9a18fa456c63f047623241f788dd0dde1cd446b47ffa04e1cc2315c519268d175e35286c4807b18fc11d803d007e175c31487ff11fe23ec32588c70dde1a944da45d7915a18fc01e803f0c561a6c3ff88cd0bae2372456c23b115a25bc7118912915b00f401f8f3f10ce2094315869b0c7e08ec01e803f0c52175c325892b10f31a947eb47ff807a00fc877463fa0ca18fa3aec3331f8118fe11d803d007e242c4a286290c56192c34e88d10c7b1a947eb8fcb1ee91876352896e8b531a94347920e898f0cb47d38326897f011484f423ba0ca08ea22ec3ed1e990c8e0f181db1bf10c766a981df1a350c3671a91451be109de34f82f484773e944a440d7993a36840d88d92812705cc6de40818102037c3ae93628083030427287fe803b010434d80431a5a23c400e8e25012303e493c401d803a38a406b823a803b024c0488cb9003a01040218d2d008e37fc14d861d0c3e38846fe84bf119e0b348ae8e048477024c0488cb911b224b404f88ac81271a74020409180821a7402187951a5900760218d2d008e37fc18a80410cfa02447b2823b003a0bc4079808710d900760218d2d008e37fc1908e1d062a381404980431a5a03d4020823b0d3e02440238dff0642387418a8e0511e210547068299276a061c38c801d092215a45e4423b808e37fc0488f651bfa010c69683151c0a08ec1668795197108ee04888d511be011c02493bc812323c40238dff0c7a38a40218d2d0642387418a8e0501221b047128613012710646fc4091921e0fbc4b94041808634b40238dff11e2315402080f91c4a024418e8321064603140648e1d0d1649fc71480d7217625cc20288be8123010c696804101f238940798cb901ee381403980471bfe23c413a827b08be08ec31e8dfd05ea38a416680d711b101060218d2d008e37fc4788c5500820244942823b012609d206bd4010d823812049c8f1008e37fc049863d1c5231540218d2d008202442379285055613f471282971c0a1b04475894f121e1c044b98043008e100c359830d1f521cca049c8f1008e37fc0208c55008634b4048934f2509024606b8027004a02440498f8f04ee11ca020c0431a5a011c6ff88f118aa0c7418a8321064616a49428e051c3a1a2c06a927f1c521174478842d094a010443c8937098e18fc7998273121e00bc4b983fb123a1b760cf83631edd18fe02180470092119c4b489730d5a1b72263c879085a010484184710c8209c4139807d22d2426c487897303120fec10b819f123911760218d2d008e37fc478800d00aa31543608e25092613f429984b70c1a389c31f831d06461a2c7c684c70ad638842a6845c8c7f13f43f880d70c7e12c4048868aa803011c6ff80431a5a0d3e18a8297069d49e624984fd0a651fc607c849309fa49e423942d78fe21dac16b53ff8e4e0f629fec55b0dd94fee4f485cd13d91dd61e681aa82931dd40a4528f81ee4a3a9fcc747205e06c496a53f79426285c22b8a06901f122c291880f0b454fd64fd8bd30baa2f3a9f9c2a71f214fc65058a070b9a283a9f7ca0f27db174450553eb81f60cba9f4c6ab241d2f169f48bc50bba2fd29f4c5d30baa2f1a3aec75d0141098e0b58262a4b340bc92c528f862e4a3a9f3c187215d4f9607d9265830e49929f1c0f51eed4f86300875ea7bf061c83b53dd81d61d1a9edc0ef045942560859094a7b30fbc57847db8fb63f929ebc3ed07c629b25c0c5db17014f565cc85d517254f4e4d485d515c54f4607a832ea5a70f041ec5247a5a6491c4c853cf853609e23dfc6ff0d5e0fdc3df53cd8bf221329e5c07900f60eba9dac18327694f261519034a47b0dfc91e4ad39f4a2b4a9e3cfa518254f160bd82328c671bf43194bfb8d461a9c5fd53c38d4626d2980c29706a14476980911ca78317e42ca53bf820246f29ded0151faa4c2a9dbc5b30bf218549db80f904354eee3d387aea5b74b6c1e7457f8cee15fa31dc63b1b654ee634e86550c4d4ede2fc85b30c2a157c10d84fd25f54ed61bf83aea59f19dc96753b38a4e143a9d8c4a70ce14ebe2728e36a57300f495c53ad853209d2435c2ad10d54eae37d83ef20a54ea634b83f325fe0cd41568ff110e61ea48fac1bf05a943161f78fe49f331b947cc50a1a14202fa7c9c69f23e919b6898869d0caa431227ac3111ed10c2e2498f930a6613d43454305861619b4182531f8d5e4c7a9d3c2b107fa1f3e35987c88ea31be43e746998d560ac434c8750a74b) (ReplayFast.packedGroup 6 0x25562608ef492a3254465481b7199525460dc81c11b31252e296852b00f9251e94485eb0be6282a4a0c5e30bce282249fc9ed07f6276a49dc705107924ce51d8ab70326265a498cf61048124be37d839686cb00ac0168364923f379c0e78d4092230c7c843868a92131bc46ab48fd9d523ba41b48dc091ef036c06c802500e609d21dcc2b507fa0ee246dd2771ee922ae1ab83b484db09b499d48a9805a00a42a348a580e20eba44dc363033e0f3a44ac243073e0e12445cdc906d23aaa25dc6a505620cfc1f4872d08b2462442084ba8cdf1bcc1ab866e91030ac48c1484f85420a9c1c4482981920d1c99347378d561a94594424d86fa097a0ddc2bb0499003615c9348800f00340058009000e06ec39b9204900b00c40748f9e8ff31a4441284bb0ce91fd607592f88fbf0fbc82f88348ee70cfc19a8b0a8e7300cc0b680ed0e71052614187730ebe02f4007801102911e8e10b917b0429155e14e838488b30ac4352833f260a3ff21b9c6d30e810dbe8b0851085a70cdc89942678e464d4a02dc445026600ba002c69305a5000e1b783730006175445540038ba2155c00187a510be46642ea873f0009016612984db0ac10016440888b1e922252001c8a91e6a155c2e88003206224c47ba8908800720a42ab85d10c96001479a86a31eea000a002c9312132413c4aa87e5127d000e4148f35000a000c02d80590dee4dcc82d8e030fbe1f0422c87a304cd1cfe01880350e7d155e2e685d511350e4e1d58f9086e70dbc1c988a506e61774492437392b216ec4548037089a40c40a89099209e15842b4865d129624cc23b837308ae23dc1c18f0489331264262c0ff0a6510d614f83ae86e71bc401a80330d461a3c8cc886710ca217c41287b51e6a0dcc1cf91e30c961b144b184151fc90e4e1b788a50bb625021b7c36f12da16ec4a385b312a214dc2cf803700660e4c46d843510e220142ab86f311fa1c5488a4435898a22a21c9c8a9067e00c401a87f509890dbe454839306de10d44a347f590e61ea416744358726257c827892f0ba622c21b7c7f912a215244ba8031006a24441f7843510e621c43d4882f0f6a0dbc4b688fd0fea17dc3828975222a43c4325865d1112419c8b388ed08a225aa3fcc9750d561314439886f0f5220bc412896d123e192c7eb88db0a6e25d437b87210c2e00d448883ef109e419c47e88ed04ba257c2e5892f23a21fe48af840f18d5247e29b89750dee1c8430b8031006a244442788fd222a1fd646d873f867e0b3a262c911086b43144ba4393915224ec21a891f12a224441c98947206224bc4ba873f10e61fd4262896c87270e4c4ba873f87de4ca21c9c53708ae1bf4439887110de20bc403873f233e15e42ba83930a9e3f3a8cfc5ed12e93f3e37e86171f9e257a1b7c03500660e841aa86f306dd247e4b6893b12ea467c43987f5098a24bc84c8947123e257a262c031006e129c348851b0989467e7ba89109fd308bc118807c886b192c4b6843512213f563f28fd51fa510d64ba88a9127610d446083ef22ce114422b89510bf2257c4a28947123f173c45844358dfe1ab430b803107da25d43908f7522ce21cc43784570fea20944a88fd711b6257c48f869d0956251c84c892f0d22146c21a491f9fbe14e48cf928b109e063c48f91a311f93d762f881471fd23d728f2d3350ab145fe4038537248a0e4c2bc4f5d8be23d724b5c6bb207922a6454896a92af1a7415e83d7234609743fc82f89153255c2ea88a885a700c401a82d2807700ec90f45bd807616f2221c03b088545a601d92e4a13700ec84d4f4b80763d2a729c03b1ca50d7e01d835e842700ec10944a38076128a86fc03b21bd457601d91e4a28b00ec8bf4a8d80762a3253ec03b14f9447601d9168936f00ec4db508d80764232430c03b10c110c601d84308b8300ec2e048478076211a43ec03b10f93f9e01d8fe69fbb00ec7ee434d80760d327c1c03b1f053dc601d8f70805f00ec017407d807601f2677c727034d18fe67784c30c7d33be67984bd19dd440e87785dd0ba60cd459250ef8bba174c5704f538dc61b9c7a950eda70a1d02868c16b0ae2139440747fd89ce07a429187fd25951cde0198736a17717ec90349ab8d5226aa85bc35b22390eee37c83ba9f331bac7cc46b58e461ad200cc047003124b62fe892c921f1b9c487490b8a36242a84fc72721d9420e1f793d68a5312b429450658d764e0a826c5e522053d360b28f4c929f03e44a748df86b6237a04cc4b5013110ce2a18432a04f037c9b1401d808a00724d5c6931355006611a8018a03b1a9c9394fff8d2647fa79ec3ef1e7921ee027887a9f1f0f8c9994f8d87064d7a7a6c10b02513cce17085089dc71cec7a28357232e199c1da4eb98e0a26ea26dc03b089a15041a68fdd0152136a38dc6f90e3536f629e8dbc9c4314f42d785629bff19dc33d85109bfb07540f38df49b7b014402685af19071c142cc4c5583aa07446964c498a161414345497387b60f7c1e1838892df1c348ea496982fa05640af858f23a91fbe0c293fd23411d8601893f8817f1d843f780bf0026116241dc2991075256e01880eb0e9112262448568929f13f406a49498cfa19e433b84991f09251629e8705209924de06886bb081242da496c03b0d761c1c2378649269a4e641398fe7211a055c2ce492b9312))) (q (q (ReplayFast.packedGroup 6 0x12b48d2836f09ad23460df88d0a6bf451c62780b0925724ac2e785d515054d3e1ed83d905d60e226d7d3f119c72f9c2e78bf4995732ac6718daea37f17748b1c5d3172141469de94129a7b1a3c3488a0288771a3c21d87408d9734f43654e13a0a2458a6edcddb237d336626084bd19b135ae6b581cf1c25159e3cd91c304a6159a644c0eb01e20394644506183420d840174dfb81120f0c0d145a1a84206dc7194239847216820d7c1af20c1353e2568558992b06f40d981bf192934f6076934e8fc7070466144398fc610e2006c00d08be0bd2694cd4f1a5207249af4d299a7a071c6944d559aaa38fc0ed8dfaa853146c507541ba8361774a0bd41b0ba62a4a282c3171fdd13d628284f49b2f365ca0b8da8a1b70b9486d4df5867a0e3a594cb291bd737ac0e481c71a3d37ae6a281db1bd5353e6fa8d4f03b638e26cbc1bd0366365aa13c65b00f9509696483daa84707440ea8d22a84306f40d98d92a83f39bc0df8cea9c331b0470c414982d20522a0ec089016112c62588220a83729cc2ea8a70847b3d9411e8388a48306fc67e4d9da48206ac10b4c999b3a06fc0de8c989b1f069c06b41af9b1e06bc0d88c98a83310547375401a8023a1a886d22111364432a0bc1b71c7150561af8386a82737ec75281df1c7d05261c88148830b06141355353808a4d4a6f2d3bd1bca376e6ed81d3038e391a7d6c2e71f59363e0d78d8ea82306fc0d98cc2a81f0a944ac540d838233729fdc1bf1949386670c8e809b3b4fec6ce540b815202ac02f5409811223faa03c29704794b6e7c092db07b1501604481130355340e74381bf1a05500e02f80ae9b973a1c0de8dcaa80339bc3608e80a20b19ec882530d8cee4c322b3c34d0acd4ff69fe81bd037e32729feccd5038236826cdc1bd0366366a94ec0892539136634f84d8995706f40df8caaa57f4afc10d53fb83823342671c1c119c54f5e9eb841508363a429ebcee1082e39d26dad08314b60fa45334bfb8d4a2fea2b3c567005d14467f38510847308e43764db19b6a36c2650c033006e00c46504cf399e64f5a9fcc1d1039e35c29a9c04926a5004e261801299e703b467953d799e603c40748cdca77b4ef40e381cd1c514ef66f481d31cb54dbe0ef8df49bcb1b046f24f599aaa37ec0f38e92861b3d6418644d58cfa1352775c1dd1c6537966f281c7039a389268ec0451a393b560eb8d189c333b547754dfd9a5237f470c513d8a1e12cc23a4de59cae074c6f24ef189d63bc23f1c0ed0fc50c36186913d1a62079c6ec52afa77a36a221cc4390fc5376e6ed81cd1c0947060e381d103a639526ddce0d039a37726dac41b083236ea6d8cdb5082e36c285ec3bd0dd9397e144828f1cbd10e6078936e802710e48e0801283174bcc01682370315004e01b874b0eaa130c9578013217947063aa91c0a77b36743608dae9dab106c76a4d1d808e010c68e533b808a4cea6bfc04f052e01f26b0cd6103a23482103c2070b31343e6878d7ea677010c68d412f806604ba049cfcf01254be63b4875725f125660258958a597013c03e4d0fa59607240e38d0ea59736040ed8d129eb344f496581d503a23462739c3ab0e3933ce73980e701de33ca739ccd101d639ca647cfe71eb11b2e3658d4501be3342070c0e12676323a6adcd5b1a9d4cee07580e51909323e66e80df1a9d038607380ef01c2323a6adcdfd1d1903ce02580f300f91f8e3f187e11ab540fe81f933b1a1d4e9e14e82a307111b2e07380e119111b2636586610d914e7619f833d15414dc6352934712da4dc224ec49d0852195423953998cf21a1426c5385867a2a7a9c1c6b90f3d4d260b693489aff34446c681cf1afd425e162909706554dbe0718d4e9e5311fc794536380a2124403e5049821e077c824535f839e37929a9c0431a4d4d3e07180e9190902061818080a69305c40b28df69b13059c0ba8d88a07f073c0ea8d869a5f07446974e1f839e075470f415ba07e056a99dc1d11a2916fe38e85bf0b5e05723fac4c10fe94cd67ee915c9d9b1f4c8a7801a9d7b2ef41f18b929d6f08144264eb19d6e3ac414882831d793ac675b8eb1050e3b3275bc28505260a3c75b5333a4563d4a98fd18d0161161e2c38f52840f081c2c95305862a4bde14b8274a21b44340174f5d8df23d727ccc3631f314b963838598a0b3352471981db1bdd035e82c80d6a597378471a81cf1a7144f689e81e10396077468d513d861a07240e38d2482930c040a44323863a0c8c0e381cd1a590c7689e8323063944f66988dd903d238f2050d13d01414a2e120908ca4f30d6c4f9835b27f649e42dd927f889a3ff293cc35b13ca17444f6527786b6487e90f89d107de27d290fc3e3243d49ce2148e9aa48b1114314521f87d2278a903c3791efd0ed61588697273a0ed2902cfdd1f0d47fe15c919f8d3a1a2a8c4c2b10f91460e34b93a6a22344447f551338226452a88cc29d05be0d42131c10f0916098a7fec6eb0ac13f3e0b8817502ee367a782c67f0d0a144216cc2d905ce4a123bdc0330ef51d3e38f874e8e370d5c378871a9d571cbc9354d338ce21b047ea4c6b8d7244c25c2d021083e059c0ba8576864707241914b299a6638bc0e78dda961714dc3809118847b08f413c4a3b9d2a130c66e4a09a48e29b24b6c6fb0dee1be45c2496b891616aa4acc0f700f9) (ReplayFast.packedGroup 6 0x3d143a19191181630b49788b5d1da651f45704ee39dc62eec2e990d7173d3b8e8128ee317fa30b439791909dc7409438186f90d4a1cac439886f1fbe3d1493583e917ea1b6ca3f94731dc551fe3488ee2a8e7129c486934328e53b8e86b8bda8f971f2c771947b8baa176c5d5531f8bda4c7aa3bd05b1fa62e8a5dcc5d517713b8e2ea85dd21ae2e721dbc68f0d4a3f1c5f8886f0da60eda3e5cee30f961be41f485d528ee176c60454778d1e1a945f891890dde51f456847cb87d216ec2ea94770bda1f2ca3d81b30fbe0e7c8fe547d84ba4ee2a3dc5dd21ae2dcaa3bd0d717893b8ea3b865787d2175437c86571fa621bc77185db16992d160db8dc88caf51ec32b83570bb62d12a3dc6ef0de22d12a3bd4770baa51e66ab86f10bba435c5a054778baa1c6c59951918bc24642a3ac86f0e7623a2a39c6b91649136e34f84da83170a7c0c5547187d61abc9dd546f908a4baa7d1c69b1f45050e0a1874c88fb0e8423e41238266048a404c3e3101151b635b911a90b7099442d546b8d5641a27d1c44d1f454eee97193bb222551a624680669097210c4258f450f4e1d0c769490d8d222432978c53725e1519e0d985c8a32306548c8519b9e8e3e3a404c3590d1e1bc48cd81b31011519628c86c88e9f1bc43a754638f0a48ca8fec70323f9205e255881686930b0c1a452f18de64bc2a30c33d20d15176068945ca4770fa491d8730a8bb1aec1a291229117222c776425187b20f6c1ae82510711515ea2e8e84a57f4afc10c42c7858e0d8412041498dd6515a071c0e30291517e0e08cf4a89f38cc0ef8deea88b5114a278e90a8bb3bb420d8ed8a8b7506471a81eb1bb151666c493491b55464e8c9871ca8af437c1ea5455806600c464e425984b24d8a12fc29f04bd514e81a93c928a30a9438e4d2da8a235d40ee8d2ca8a307846ba4d798092010c6bc5445a89e51126bacd751caa076c70e53959e3a389c0ee8e589b0705ac0b881771b0534ae69593948b73253c01385b886033b646b683011d814e96a2881cb2749514672a81d51a81513ea2791c11bce07646f0541983be07946f84e779cfe506473b52c78e1a05f4963544f8396071c70e544d8392071c69150f7869a43dc017544b9aea38740e78e90a8933a140df8d00a88f3c442a88dc89e2b1964381846521913c1e66a81b91c651ee61b887b90e51236646c91609b873c1c2a685511b85134e2698f149ccb05ac0bb8dec806f00dc01a8e649c1705cc0b38e0a9ea73d4c2b154459c7a07746fc54438d760cb2a20c6e30ac150fe37c943d8df62762a1dc7090dd950e607f8f8aa86f25b4395533fa67e2ac2a1ac64b22cd34ae0e881d51a55507607f941ca86705a46fb54318cfa0caaa17c6a51eaa1722a16c1bf1cfd50861008aaca81b26744eb89c51c462862978c35725e14e5e34786a511014cae34b8880a63f1bbc90743b59e8a1cec1da525f875a497a1c9c3932159417e128939699cf12ac40b932a8c1f468c10690e086d3374c77783691d5902ce6a981e71bf102363ca80b30c1e02342894c8787e6417c70142ff99ce0bfc1818c8699cf339c6464ddd81fe4c7a69acddd1a6a073c71853d7835608529b7c04b00a2143a34cc4a90d312c861f78feb1fca2c829a5c21b0782085285cc7210dee42e480a52fb87de2daa973c3e52695497e1d5807ca4870e843ef51bb9fd62c8a85ecd5713bd42065dc83fb171d0c4684083109dab4ffc85e83d89be70c6c7f7430f861e0c643454de383c6352a6a6d1cf25f534ee7f3925e9a4f0c8c6a6891f9be6076c71b4323864634ec0e78de2864707240e38d26863b0c8c18e891f03a63b528d9c4ad2101347e68f8c6918ae079463147cf867a1f3a8a5c1192295336671f8cd90d824dba876c6a521d9010623f8040a2d346cc8dd5061833e41827ecc2971fb1024e0b680928647063c19147238e464b9a003c0e7000d3fc604b81aa85a71a4c16944bb8d2212ea48ec5e7123937ee1f98ff089bb059426e411f823e37ea6c4c16d1b11093614f824c921f1b8c4874f598cbe0962219c4b30865356635492429a8b00a48b446d987fe1b623b0c0e70ec10106075804084271c9c1094d1f9a3e07340ec8c5a9a3f31fc0e58c5e915b35644568d1f03a23512697cf591c3e34ba97cc21b20860464017459d88564b642ce4f1f87824d3a765c5fd0a1d3a9665781c11b0139b664281c11a2536c60de8db099cf0c046734e5f81d64be26d7c4ad00bd2f969f88daf0bb617545f24651891a194272ece5f1cba0a2c7364c97837a325a73ed3d71d963bbc20c8e7c92833a944a08a0b0bda287a752ca25145a17845084ea19f8e3f2c2eb4e759e363c7c7704d09868e50348e944c3a57a3e4c3ca44bd8986342425e8d0a898713042618f2099b33a9473a86c11d4128ee66c8a3a9c7f38bc71f86c11c7133860b6812a868f0d1c0d981bf19950d1e71e81b919c10d161a3834500f916862d094211b413c4e76c8f130d823c3aa15d42b1c7a06dc6d6542b836606f46cc540d98d206cc62f53fb9d02507c3608d02a48306cc62c4e81a4823a02651c50927f9325e0df8ca2992b325464b8cbb0382363264bc1b9036e325a6d4d3fb281a36a2a09cc9919561b04a0993fb837a4feaa09cc9919561b04a0692ae84b309648e153bd8d4a25b48f0d1e10d8d1f8e0db87e286df)) (q (ReplayFast.packedGroup 6 0x17e02f8267278e0ee4815907b20fa3f140ca886f164a4d445c843b9a0564f1c83d907d1f8a3d1c1dc84f280bf017c13383bb8a4e2f2202fc4830d6e1c0c3cf82670bf60eec118847b1fd2196c95084950532464c02f44838d6e119432c849488f718441dd405f979212b48c380cd00bd0eee2fd86150d6e1c0c3cf82670bf6170c20692bf018e170432d92a108be445a1d6c7030cb609bc95042678776184c1dd822f0462087c13383ad0b761aec8af80d10bf63e242bf850f0d0a1a2425a913d08a2235c8b0916d00f61c442b2821d08f60f842418c3088f716eca20819508f601ec2dd871d279615a49da838124c64da469b8ddf1c9e39446618c890ba61ff22b2d22723ae1b8c2b24711a36a07d413c9064890730b461487cb22ce1b043ed43bb84ce0eb42dd86bb01a217ec3a8852b189e0eec026802127ad0eee13385bb075a207c259915f0ea214b42fd80d10d7614ac62780af090646d497c83e107761f3c61843bb8a321aec06883bb0f95120e33d852b0a5a03442fd82150e22489c37280d707b60f6412e925f07110eee81984b30d121a1433d86bb236a497498986e50226120c99883330776497ca0a838905be0f6a1ddc19520720eec5c48c1f28d62d5240fc0d10bf64d3485d916111d610bc10a92270ac91f2e5c88bdb185a12ec79e86910d4a4dc457088410c961b1c19991c31eca4c9a3a8c0d10bf64dbc7c4850f0ea245843718565244e08540898ff0875b099c35d8f150e061e7c1388fe90ea21c0c3cf894b0a5a16ec8fe83ad03060f642de93fd253a16823a8c6bb01a217ec7c4857f0d0a4974388427184e2196c88d47118d0a1aec8af80d10bf6085491391d523ae3f9c98b807104a245b406b4267a09e202415a83e504ce1f2c93e87cd0ea21c4461286a518411f2e6188b9120f61d6a133c6b70e06099a388c7cb20fa1c42404cb250ba62c32133c2b507ca202493e87cd0ea230946108bd30d6619a41334751832a1d443e74809986230b460c86f91f8e51fc19e8d5910e51f3e2e98be28f9730e461b8be30c2e099e3488266876f0ad41f28df4856f0edc15b94828daf3e945d742b7876e52141db80bd0dae2e043e787cb22be177415b47cf8d1e0ad41fb905d0bb61f343e7833d181e1adc3818d588f97176c58b474fa2be17743a747638a324e023a7c5d517b91b5e2a486d68e4705f48eb43b7817a0edc5dc872322be1754399c5dd17b11c8ea4386f90e461b4c8c285d516451c8e6ab85d5171d0ede05e83b70e461ccc2ed8ba88e671be432b872f1f8e21cc43788250e761d0437786f1166e2c0421b93a90c96445455a472f87e64f62391c3b70e9e1c8c32bd15f17910ede39786a50d1e1d3c37c87230baa1ccc068915f0d760fa47e383b7231221cc43b81b30bba20bc3a184210cae2f5c5618333222a4c9c32582610c651d3e3a7885f1e7a17545c1474f8d1e187447485d50bba457c5e747338d4a1a3c39185d522be0fa48c485dd0cae51f4561472f8baa17748278b9c8e471a3c30e88e910be3cd435286f907d23f1238dc0d10bf6517415c852b0ec6143c13092988daf175460686bf8bba413c5ee46b58c9640c45f146ab8e5e4e4c91d46578e362d02279d10115f90ade2ed8bcc8287192c31240bd817a207c05e873302862fbc60f9025176a405460c84ab032a21bc7ef85cf0b92174c602853527ea16ec9094143817a1ccca3c948717f6050ca39868f0dee185c2ea86d711021d3c2ee8ad516a23d245e741438baa305205ec733038a050c32b8c37180225d45e18c391862115c35686fd0c2e14ec2f084ab2322206c40c87fb105e201c27984ed203a1f942ba85790d7e147432786010d6a1c8c3af82b70179195e0a187332906521467185d5185652042ea8b9310120f8c5af86ab0c961f944158f4520aa195a355d11520622b8c5ee833f1096400232bc5dd15c63d245ee464d9e1a3c2c2b78e108287050c3268bfd0d622f046168f552321193639981430c9a2e9c5dd879d1faa192c2e985cf173e40c45d6464d97f6409437c872b10e621bc43b87a90ff61d0c7a28fdf0df20fa49358ed318522fd457084571faa242c3258bdb2062445460592f116b9050e39981430f3a2ee435586f928ee21cc43887fb105e19342f684570baa3f54485939b16d6192c5ce917f20622eaa326c5d51745050e399800302864c7c2ea85ed0d62309c5c7908108ae1c6c983931922ce2d6c91f932e82871be45fd868f0baa1f2c2f6920f0da21b4c37786f10bba050c32b8c0716fa3f5498c864b222a2b420a1cfd310e2201c3de88730ff617b437c948907f64d1498c875b0ce6522c22b8fd50aea15e480e864f0c9a050aa45cbd715ba3d245ac5489971a2dcc8fb8fd48f971f2c5f2531f8baa2fca8cdc6f916264c7c58747cb8baa1c6c4408b47178a3d2456547338f961ccc40fcc1b0baa3092399c81f183240945f786b1176a2e241fd86fb23361cca40fc81f290f175460b54638caa518c867481f903e51e62ea8bb0903f207ca39c5d52503176c601481f8d4a17545c1931928f251f456a47cb8f9651cc6008bc31862464440f901b250152162ea8bbca907175461754738baa51cca40c5db181951ce2ea90d71dc717745ee4ce38baa2fda3e5c7cb1dc6338c994cbad0b9e2eea671cee30df20fa4671932910e621bc43b87a91fbe) (q (ReplayFast.packedGroup 6 0x178637c91bb1c062bea2bac0590d6e17ec02f87030f3e1784279c6dd0812034449b84f304e615d410c45e180b2178423e86730baa2b545a88e23170519ce35b866c88fb2d5c58f847d1715178602f80590ce60f7c2ea834b0d6e1c0c3cf85fb273a17840009187207a0334235802f238e082491046738baa1adc7f085e08cdf3e9458b45e188ae178457b8f75164d17868bb8b930b8711f45af457583424be42358c8e8a3f0fac3579112892b30c4a308c2c88af21bc39d8710888b17745e8405980be016422b84950b8630949e3844515d615d45978f430ba62f8c28f93c68aeb174c5f1857510361ea40a8824311f630e22bac53b180217842e98be3066a12ac2e4946703722e641f584210fb21ea433782ce888b300425585e10a764f1c870860f07ae468c0fa8209031e067c0d08b990b92206440387010bc214ec4bc8e851ada51242e981bd17c637240558135088a167c306857509ca3c3a2e1c35b0e4e40942e1867309561e9456c8815163a3d0c7b7818f103e21bc7ef85cf0b92301429a85d323e22f4a40fd025106a2e2240ac6b109560fcc398887310de21dc3d48fdf0e864b8c2e787fd17a63014a3390310a6a50ea3d2c4ab06b614ec7e9886f10ee3f7c3a185c928ce063c7b787a50ffa2bf41f7909308411ff61f990088f4b2a8c6378ae88ce740941ad8bef159e14ec3fe8f6f031e20543d287d516f60fbc41a886f1fbe17243398bfd067e49223fec53b26462c4482d83f3055a0cd4439886f10ee1ea47ef87430842519c33291f48b874094870860f23460f8420481f5040a08240c793230e6221bc7ef85c3095617242e9853b17a62e243fe8b1c8b87409499191a3031e2fbc5888b7b0b861ff68d183d7057a51243fe80ab06664ad422f8300892b175422bc05900be115c618835b12ae2fd460c902515c2207c36e8f6f03423f4c439882512c212546168bdb0d260cfc2eb864b1e95207e7e988770e8621cc5708b2507e60cd42108b250f522b8461681bf177d205e2dd86148ffb43841f083d70ffe385c1cf839111be117c760445780b2115c32bcfa5181a16ec4b385dd17ba054422682550ad21fac09a93348a3b4ba4278c5190c29115e02f805908ae13c428e86570f971bec5c1465788ae017c02c84f10a3a2b549d48b190cae4a047a1851f8b7647ba28ec6b106b63f4c37c8873104a176c28e8ad112861a5c9d4919b17921b747b781a11812400c7a5451d86b61be47e9886f0e76176c43988250b7617743e58f430ffa1a5c86986d11ede3d0c3fe91ef08123f4c43b874310e2201c43988250bda1be43588f63124e2f64492833f16e61b1c1f788c70a3e14745c2842107461d340df8d048ffb47bc56147cb8ea24ea44748b228ea32a8456f8ac30d6b47dc21b44f197d61be41ad8acb17e64ea458786dd1ede06845bc89350c7a192c7a58bc488af01644ab805e888b1a7c30a90f70a5e3b446bf8f5a80b3017c222805908ae13c461293c716ce3004575853b0bc22e641d08c3909561a9c349833f0ea2206c41290010d6a3f5a3a8d4670ba61ad48c744f187be40942788aab16aa2d2c29d8fd30ea212ac437887707de3f7c3a1946708420cfc5b244f1a04a0f7c27887cb17121d46255853b1fa6174c43785cf1fbe17240c791c716ea3e8c5bf44f1959e2dec7118bfc80b3017c22b844509e225e49e385bb0d3a174c02c8be289e3111481284f116aa240c5a5853b1fa612ac43788770ba63f7c3a18b430b92519c34f818f166a0fbc2108b6518de34cc5778b631ede1ae447844f1888a4094278875117121f2e25583a106aa20d4921887110de1ed47ef94670da206f41b64751895614ec7e985d310de173c7ef94670b92063c9218b7f16ea245c5cb8c6f0b762bf47b7887d0196029a278c44517de24f45fe931510e21ed42e98bc70d3e2dec0938be70b7601660a8844d00b1115e02f85d5088b115c1ef844516ba30c45708c2d1c462e42222c44517ee2d7c5718fa5181a30bc79f8867104a1bc43539365136a47dc5ee444589e21ac43a88aa711f22d4434b86f90bda4ea49078aed0dde102495890ab169a41842dd84451ff91d463a886718de2434c8cc8ade89e32d1c5658b791c462fca22bc7cb18622fd4812845707de2e4222bc6b1185a19c4592840918322d7415e8b911fa621c43de88730ff61be4358906920a60ccc13091cd064e30a405b8fd508ae1b04278467196ba0cf48348b90892b129c7e98873104a1fec61686910a36242c33892e9268e11446148b250c961ae424a47cb8f961ff440b8b5f18363e946068967185e1a9c347919910ce20bc412881f164e1b74204884b185647dc3f2484b8e061ae41609204903f47dc46648178ea2176c40b919911f2136c5a6481792ba302426dc151089a16ec12984db0ac11ff65fb8b4717d61be43788bf30dbe0fbc5bc47cb9dc62f14388875190be3cd47e98c171eea2e0a388c733233217745a046ab9f4a2fa2337c24302a1196e35c832c8caf30642ee8bce8b8714ec82d85e3102e2f122e0c5e31d5502f635880bc856f185c85c426787d219ba05ec1950956179c355405f80be02f415b93291776174c8278b9e80bf0adc05e826700bd13ce35d87030f3e13ca2b2d0332075099e133865689e71aec78a82711fd111ee5ba8b9723e62ac202fc0bd056e017a1dcc65f2009) (ReplayFast.packedGroup 6 0x4a942368461068a084a3a8c29125bd1c068da911d02ae06aa24bc70520f24f2c24b40e381c63ba21a2c40902aa080c1a287008e371c1438c871b02aa44723a7c6550c491cf602280431a451cde1f786fb206e2eda32cc659284d181638b93cb1f0648ac302472f8e5e36840b88e828e5f05d40b68dc68e3742bc21a886c8e2336146ef81b51961038e6b48e0f01c63afa380d0ab103a0c9a31bc3e90e5d0aee15d908c842718dc35e42078b5e14f438282070342084a364c0890ee919ce24591348ce316b47fb406f827e04f48ac806e8cdb326464f8415060d199687e928b2431195e91c83ae892f165483c8597092e478a2f0cf110ae2385a2e3c0731149170e0bd91d68aeb06048524573867a47722b6c3f30ffa3cdc97f454799be07046d5452986661b2224dc56d0ae63852104c65d2466126c38e41fd83fa0822225c65d089648ca279c53b285d11e62178478892b36fc0e08cf888fb517c6db447b88f6179c2f18bec88f72fcc2f68c16888b11140df81b3197d111671781b919a10c1618281bf03663302182c3051c610e9e1d381bd036636421d3ce31036e367a183d355037a06fc64d43058372334a114c773158908260fc8512835f32541e08c9e813b3e94606408d87e64bfc7d4882c80b3017c02c803f060e17ec4ab83a70696424c04681af0006082422283f30139082602f80590bf600fc1838957074e02340d7873712da000c84984df07c2027458e8afd164a2cb44778b2b1546178c34987ff277a174c3ed85751d41027639b896d041211ec25b809d172e30845748c330bc6216a04ec4df1f8a21cc43b87a91f5620bc4128743254e0c143498863177e21e43fe86c7052602741149468860b2ac41828ae688f711ec5cb8ae918664eec5f0447b92da11f47e288730f523eac971847b106e2f7a104cb9118522b845908fa90a3d06be4ab85fb074e424c1a586b70e0606bc1048445963a2bf459285e307de3b82104c3f31dc211142f18b8918422b641048f74835f1c0c22d89570bf60e9c849834b0e4e06bc40483e10d6e125422241af8e061adc2fd81ae892b12542e98be0892b1acc23e910b10e63fac82d8b8888fb174c56344458d6630646168ae10df23f14104d10b10e5023602f8059007e0c1c4ab85fb074e424c1a58b9918722cbc57583eb0d52023461b929527761ec43d78be31f721e9c34d9067219623ea046c05f00b200fc1838c3915d61a4c15686a907d625e44bb89750bf6137c35b84830e06116c1048c771dc231d47678c31011a111429391870a523b7405b879524be0e3c6768ec90f5e02741d283a30f4e1ecc03388fb0b8e122c1218e451dbe243c4b942098e061adc61c85fb0e4e02340d7c527230e40f43ca81ff041211ac40b81af1f2e151a046cc3120fe2bac5f1808d013e30fc222c09f095226aa183c03f060e017c02c85fb12ae11141d3c40901a23f041d38936888b01642ea845708fa2c8c58c88e91f7a111223ec4570d66125423e896d1f8a4ea44398aaf15ba3eac4178825060911f624a86b70e0611f224acc1715be1be49d4447d8d66115c347847d0bb61ca42ee86cd1f8a4ea44398ad1104a1d4223ec86710be442c79a917715a9111637c8fc70bc10c1e183803e874f3cc414b9369257d0c1e2ea8656860b0cf41328305060e18d405b866708a21d8c363403f888a016402f84f3074e30845b28b97007e3f0423e833328d630ca01fcb9707421be45968feb10c621c457487bd007e19cc61943a780be016422284f30d4a0e9c5aa8b8920d20ccc19e8fc116390e9e02f8059088a13cc2e183a7092a457c3364495966a3dd44398fab07de2d8c2fd8aef0a3e0cf41328aab0e7a19c21d3c05f00b2111427986a5074e3f048af833320d2458c5ba43a780be016422284f30b86000c37c84df092a2bf448a91b9172a0fcc70187db10ee1d0c20e83a717221be4701886f1fbe21cc4128229045614ec2f194670ba619949de946925d5125627984950d4a4c5443887b50ba641a419e8127161a413c58a45c38d6e1c0c23e85c3166a2bbc7ba83ef10e6442c55586719fc219b65a185d316b9170e23e86b70bf6170c2f1866d07be0d2c8498ed88b8711f45c884958d4a125459244f3973230945b38c390e0230c42798c370b862cbc8af87ce8b870e8419e83eb04ca10743dd905289e72e641d086b70e0611f4597833d07d610743ec910b0cda2baa23ec6b70e061e7c2fd84f288af0fcc1f78af6888b111402c805f08ae3f04199847d290617545ad8c2728d62e3a23ec05f08ae0b0c20480590d763f0443d8727088a24dc14b8f3b21560f7c7d683330e9e17544b686a50d1e457c06885fb0e22219c41788250d8e146489e80790e362d648348b8c88af111422b94830baa25b423e85e11c062c6a23ec8710f7a2c8c5ad8c27007e2e3a22bc4450006016422b847d12da170c57a8b3107e61bc436f4457888a000c02c84570df217542e1867107e62bda338c6df0de22cca2e1c5c311d2217c79a8f748b871a3c26f8feb080621cc43888770e6a20943de87430da64d142ee833d25d24bac20e84210aeb12341d183a50456019a22bc5d51726170c59344458aea016402f86b70bf61c0c3cf84f30d6e115c6118b1b16a62e1c20186b30de21bec97a84451fc22b5a22bc6b7290617542f0886f08ae1cec7f0867116b5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50f2481d051063a49546ed8de519b123eea2781cd03a6377a41ed445107a516c8e08de091f31be452f48df9faa262a46bc84f1ee122960ec945a83c322940f081e503b207b469841e1914a4e9471e81e11aa5229645288d71bc638d246bc1cd03ae34e2452d3a51d21220637786de90fb3f147f286fb13b921ee7d28a1c90db3f544ff47b19f4a2a12359c48d0f610eb629383ac89e7178c279408d8d660232431c18f1a59216e1f5911290974dbc69d483d839a506240fc6a9103d09c635c8270906f0394868403b8d3600ea41acca30b4120b634b91888bdf17bc585481f87ca3eba37ec6fd27d10e169e6922685430a841c2424d85d6093240ec6bb23c9206e010806b027120669208c60902f069c8ca8f949013123c30047f1a85a33ea3f4c84d07111f8e913838889bb453c26e47db8c1246823cfc1730f3d1ece1a685628f3f05a40bb8df68f0734d43c18d4703b637b23c1c1c9038e34823b1c461193e07540f38ea48d7b0c0c230c4611cd91a8635086bd1dd637ba38dcd5103b637da380cd771c3e3a4a364cddf039e34da35ec1d10396377a350ce7f1c1e071c726466d9ad2383c0ed8e4c8ccb1f8c64e81b91b25195e64b8da70382336a302c48d09163ca22dbc79f1c1650cc73d4533804a00a493380ae89ab135466481bf1c7513560d981b919bd134643083d4840f44340d0802e833f067c103926c899b16c42ca44c99b8206dc72644c5857a43721dcc3b903ea068491083cd0dca084a1dcc59500a20ee2183d235060d130e0db8d3089431b9c371853d2505125e3598308877347a41dc448999f607046e044679b72070467b4461837e06f464043b98b2e1bac53e435388363b3a127c53d0b3105be0bb816f1b8d07f62ca85970e0e11ca037cd890f6500fe01f806f03fa493c91885f9127508e61d08b7c84271654028911c83fb01bc127803f1c422f243828231045e184430985f904264dbc25683ad03fa16542cb936307721a6c93891e283fb17e49b78705046208bc0ab81f103f207ec0fe938106a619fc23493630922162432f8238875b135c34084c3230d084e01f8e21179208c411786110c2617e45f2821308c2165434d83ac88c300fc2fc8611046208bc34d804d0e0a0eb42c983b923c649c41d743ada6c61ddc93891fc86a70f3c939910c8427388438284d70d0213546e18353075a165424b859700a219641098460875b07e40fd83d116d23bf46b484e71e010d4e0fa81f10d92165a127c06f046208bc3088613007e17e49ff87051c420f641ef82bd049e16542cb8051068a150c5e48f930d02125c23091af0425093e03783df07b20af401f8e21049e08c411786110c2617e4026815703f6479c1ea8e9b068a2f2426b8fdd28150c1e15c864305e9093e037822f0c22184c01f85f903ea07cc0f8859500a20c1c1a9857f08c611a42378fe90e0a165c1ec83df0dd615141e281a128ba00bc127871a86a701bc308803f0bf207c42ca80510e0a165c1ec83df0dd60f140d08497211a119c7f4824f04de0902183c06f0c2200fc2fc81f10b2a08c41178613029e02247c583071b5e0d167ac9362860f0b747b58e89011216540288705092e165c88e86590482084e3b191e280df084c3ed803f0bf2183418388150b4248c40378217042a165437087070f2a4af43c187f1064a4482183c03f0bf20c1c185d2310e0a01ba183d3ff042632543ed803f0bf20f641ef82e51c422f2416f8527099202a47c386a1060e13343f48f6f042e0d4c0a0830b073e1cdc9e385d501390c2e83783a7082a2022183c2eb057a18342fc8219042a0ef42048155009a1c1407f83070e3a4f2c30284c501521992183c0ff0942196426286bd23190b7e16f8b7d0baa2dfa16fc5db0b9e2e42109c03f0bf20c2c16f87db0c1a00fc9fe821324d200841834213807e17e43ed860d05be4ff4a1c85270112122426784c901fe42440cf82bd1f0e084c10284090792165435e909b068a370c31d83ad067a2c542ea8b12875b30442ea8c0884271f6c16f93fd212250e429384d10c1a00fc2fc821285bf00fc2fc82df061748c449d924c85bf4b4c16f83d8860f23ac2fc943924d21c04293852f102d0b7e9ff87db0c1a00fc2fc881907be0b7c183930f276d0c1e1e1860d0e0a17e482181a1151a14ac1e281551296517412783ad0482199414b866c85bf00fc38281a107860f142fc9043060e125c88e93b7239e0b7c9174307807e17e482183c527fe055432b830b060e4f2c2e3853286170e7c40d810509464de4173830b23c616da32bc03f02aa0f142fc90431ca61a7c40e83070546195a40ec1550e0a0e7c40d84a30e39206e64f84151931206601f85f9208606841e287db0c1a50e407f93610992133c29387051032125c6a6911c903300fc2fc904302aa457240bc70702ae4bb2364c6eb0a8a1b221d7c155075d1e8617287a128a24d5a40ad4111e0d20266d887fd9c6a06dc6d147db807e1f662fc87bb8b6618523d9d34928b205ac6c047b18d8214923d2c7a51d3e121c74a47a58916121474b4643a2461de4193409381263f3c321406f907a01ba3cfc1751cc91dd6245874c8e03022438046438c8639ea3b1d3cb1f051c6e49882f48c8705bc0b98daa88c3196488d43458c863f641204213857a02ac0d0819f0e0a410c91090e90e3600bc88e92051d36) (ReplayFast.packedGroup 6 0x157c45140af915e22dc057888707e60cf4302818f114e1a943478051009617349be889d10e621bc6de88251fbe228c36392170a3212ac9c08898815f18140c780af1126229c45788b700d601a4028804f0042012c03689370812226419384ab06a2173427990e1113a228c09b8aa0815f02bc4484605912222dc457804b009a3dd41f7886f10ee1cec3a19199111a02bc44992ad0c0a0f9410a821f084102be45788b71eea21bc39d9199111a3d1443988250d4a1a3c034801f265608ec4429017113a0aac34e911504ba3d2432580af259a175a302c8af116e3dd4437873b2332223443b874310e620947d587a907de0714352868f00a2468c956888507ca221c43590fb1fae2efc3638dfb07460e9432586610c061812560c051009a157a55fd06b063926960e2906a8db70144025804d1a4d1b3e358932a8be70fbc52544a58be617a461841c7a36236ec0e981c71c95116619a89a487cb0cf4443438f8c961aba15ac33d05690afe25682be856b1a3c39286a9056a0f941c787290d9e1b4c22c92e7016e1f34412867525d212947e8438f856a1aa4392886710be3eac4128f57071e4ba436d80b70a32482a3dfc33d04ca4b0c3df4abd86be1bb2137d0c11fc611bc241826f2596055483a4ab388de433a15fc69f0d150aee34f868b057e0aea37fc69f2299099637f833d20ce09947dc866728dd2ab63a19140954b165429e933921852a7e72481df1c0d2a6e6ad93f91bf92a4607280eb1a62462c65d4a6f87ea2dba045c08b0131081e06885fd08121b74910820708d2323a51ece17038e3a124fdc31d109a2a421aac6a507d20d547eb48578366215a25fc285072212fa4a3c947251228b42f48a10919f044485848cb86f61bb22b7c03f110d098e2b7826290d305d484e485186ce00fa41fd30d220a47fa410c3791d71115e22b92ba90032d442f88b5e8fa704640f890f2885b009c2169402825713040e08523100204aa3d5c79b24d11dae08981f3229106ae0898089029e43840d542a7854e3dc23b0c7611ace3bd42728ef28ec31d846b184e31ac91d862738ef0849309242f28a748e6f2a045a6814516f91abe2d9936a8cc74f3c914871c8cc3010c073803105d917b635d86b90eed099635782651f7517066ef944d1bdd137626e87d28b3b1a5c86987ab05a1152e85892a4899b4b64266859c88b30f9470992e688a70cd42e8882086ab12ec1aa441f8c965192136c33f15920cfc136899886db065c29c85eb225109b619f836d15660fa4556826d032a2b0a1b6c36d27ea0cfc4cc8ac7083e00fc5528a3d21462ab220fc999158e1c9c1ad85db1d722afa1b6c33f133215ac02c833f147a0fd41b68abd1fa621dc3a1886f0e7621c440385ed0df21a9446588cf06860d041118aad028e107c56383a50bb61d043688f5d0af2114c3a6436d867e2b0c19f8999067a2a7c19985c115663f0451e8193044650821aac6a50d260ac422c833f107e3ffc20e86c708420a2c24681730ec109265ea823593f62f420a2c4050df61c7c3788355074229bc43490d30e5219843318fc50e6e21c443b81450f6a1ef4428874322fa0db49d587131ea20a2411a82490a961dac6704869880a1bec432885f10d21ef479a8743073244ac0e98f5094df0e843789069083a198490687d693f72d945378b7115ce21bc39d89fb23322cfa4fdcb6514de2dc437d8a9b173627ec8f6895715812a6e5b28a6f16e22b9c4378f4515352d9602c89fa96c707d48d143739e8a1cec1b992e695374b5c4fd489590d21d0c43387a905a2225420e4a77864e18da472c4e11f9118de4728636914b29dc4528a9a96b31be482d85e30a7640325abca29146e26343e889f096ab01644434b4ba1a60cfc7f94b43a8ea50da57fc6f90bc6483a57dc5ad25b918de31b8afe954314f42fc85ad234e164a0e4c1c915422bec0e685511aa12bee2a88d7c9543154469f41c9954207240eb85511cb12a8675181e30aa238ea548ca911b5a344c0f18d8c95232a4468b81c91b312a460eb81cd1a2125b692389f512da2ef2544c5e314a522964528afa94ef229454485f10bc62a4248ec5cd14c122962f585f1182d10ae21586ec907b5114452883c872b0e545508395123a178c2f58a76951f29e454387e5151d2cde7f3938b005d212e2a2827310952bfe57f83e3160d2cd61f492fa925f0e8c143892e8ee71c14846845a84531dcc9c2822883df179485481ee8c9b17ac9b345e1a13e104a24dc64d09361782550c91d15412cc6816832512212cae9d88a26964f17ac591c5e714f52c860c9819514d52c7e20489371f8243849804b1d8d1e4d1a58dc39f084513461ad84d0935b0fcc4d64b198d1e1a545004b17a22a50d45184b0f87de27822d5c48b0b56411400d4931926a24c44c84b0ba74e3eca580ca5f0bc62982555c5f900b1245e48b8aaa95f730bc2f28c2295db0f2473f46d98db21b34369931095cf101441c4ad9832648b45dd41d583aa3822498c931130e178c4c44acf891e4f82103d221040d2b161448e2a955730942f28c30954f2a2c2f18a9295432fac2f88a78951b316c0e38c6294fb04d40c64a099ef60caa4d5c1470b3637e24c5c113041525b60c98a089287213449d4935926228942f28a2c926317ac2f88a1e86233fbc07b8310922f17ac99e491587d22742485cfc7273e)) (q (ReplayFast.packedGroup 6 0x1a9439085f909c2219c4398f750e8a380a270c2ad0d260cfc7d5882506123f0c27084e718f23f223d6d0d51f5244220cfc19f02fe435443987a9104a21bc7a288770e86212439d84e90c961eb44b8c72713c23cfc8b589bd13ae23261ad8eb890932124462c88f06aa27420cfc693033e21244e882b1240212ac4ed48498e0a13a432585b311921c720cfc409059613a4325884907be42ac0cf85b32549067e204884905960f7c16192c90dba0e7c85688c7033e276c4f085cd1189212639384e90c960d6c75c86af073e231c4ed89d70b9a2782422c4e90c9627743d6c8c90d5d09ce20486dd05861c1c864932508da09cc01781a10196134432d8f31215e1aba274c693067e175c42188410e763cd47ba84e913b61d149b944e989d21a4c19f85d710823cd47ba88451f72068c35287ad07ea05fc424896193b24c544ed484993aa211c4e889dd126e1bdc93747ad8d260cfc2eb88411e6a3dd4421873b1d421d1636690d313c113a6349833f0bae259c4208f35110e0fcc701884904c21eb435282ad06124e1c39086d50e8a13a47ba896110f9259e4208f35110e380c37c893c92c33f8c4ea495d81de4b0200dc5510382006a4a5ca25129628824a9c94122be24c24a5ca2312964fd44a6c5d1143d252e51189eb13b20fa49cb899f0e6a1bbc26d8a12927b3dd44ec49398626446a1d6c5fb075924b6552923121f124a67d28c130baa28723a3d2590e8d23c62fb85b31361239e2a083630dd9237e8ec907691a70c6420942c185861b7420486b90582013c34548c59e86503245ec4ad213d200645e880114a922f62f58a88916f2c145838b030d4a221c474885f1e6a2edc57848b5835e11840f69072915f0b748db48958b76456242bcd09285604944fd4829882244ba3fed00b0ff91f0635d88288b2717dc2c943438686215a39bc7371795108e112902108451cde1cb85d513f1068e35281a28287114496c81430f811c4e32f825b0c4d0e5e6068239175622bc6058c090d1e08e45d5861d16261a943a091990d9a1b4c5a6932b07d22b4490191151eb2210450a83970c96197402c8aab268e224c278c5b309e108e650a823906b61cdc3898b13181622d45688335055a1a5c60683f3275222543668728916b255c11ccc0d116a1c4c5898b4d007e2a041118239190d1cde50a8c0d116e00fc39b48b7981a1c4c58983d718162b449d488b58df62df2389cc0d142a1c4c540803f1e86302401f83d715a201645be88c70c7a0e3e1cf838e8e272df450a8c090df647b47ba8ad110ee1d0c4ab87128e6f1cdc6054713969a00fc1d08713150115ee378869517e10e5e5408b7d0e6e1bec1cb8bab116e0d64568947d142a4cb460343978e6e2df437d8a8107ea255c56888b5176e4bd443886d10da61ef44038397180e15ec6018a7f028e40442bc862f0c7a30222bdc57b073e1c142d98c090e3a192c31e457b918e30221cbc6b92262433c381826108b60e5c808839f180615ec8fe48b798164cac45ac6a5181122be42f8f3d16f9229e245848f1e49228e341867d01f23da20bfc98d131e228c42f8f35114e26420adc5b302fe056a453cf7512fd228e45189810ba22622451c991114625ec8b58985209e40c484c90d71306192c46f89869147228c4be91991319228e7a489850b9a262244ec04f224104ee7cb813a803f007c55e42bb803e0aea103c01f040d226600f8b368ee7007c3b944d1803e1342288c01f0a211ece00f87b28cb3007c32c44db803e136a449c01f1fd1052600f81488727007c1c94891803e497a2b3c01f0acd223600f9414910b007c902487f803e4cd243ac01f1295016e00f805a90c3007c4784847803e24b240dc01f27e500ee00f803a8b7b007c2de4443803e110a3c0c01f1e951dbe00f8e5286bf007c1af4039803e00e2251c01f09451b6e00f90b68c8f007c86f4431803e40121a6c01f228907be00f89b680fb007c846406d803e2182035c01f086101a600f884680a3007c7f3404f803e3f72026c01f0699012e00f8f90805f007c017402180fa007e025801f00da0164010404b809617e4560404b803e00864628647003f01ac301806d003e25e42ea8966803f1dbc03586070db615ac03485df038a01b40288021003e012c02686a50df21cac43a8781034a17fc18684df1e0a0f84027881b23da21fc4b0819303dd21fe352806b0bbe01b42ea85dd11a624a463791d11685206e111806c8edf01b44b885d512b91b6e4d2876f00d617dc03486db00da012c02686071a5236f440d8be51a1e139411184c28fdf32549fe83c10ec51dbe036894d0baa254a21fccb903b63242035c76f00d301ac034843e8edf0714025804d157d19860f38de68c931fbc1c341d383a6352a323c06d0baa22f2302c6a523c112fe71381db1af910de7ef9216829b05a425f40af8ede1e648d4814c809f014402780af0e06192432386b70c9624e449e88e707e610dc7e5937c83471cb44208878815f1c0c9c1406d916a01ac0348021003e012c026806d116e22bc057887f0c0a08cc1fa937d10de1cec8cc888d0cc20c340d190e1110a0d4419f88ac8cc302bc20780af20d622bc30288b7015e21fc1fa937d10de1cec8cc888d00d201ac119804b009a01b48d1888506a20cfc5944605815e21fc45b85eb114d02be45b8051009a229c05785df0bc6) (ReplayFast.packedGroup 6 0x3002046c08d055f12dc5e4408d811a28e4137c5d11459092e22d840e811b16ec9f7808d04961c141598e21055e17e402e887304de213411342b38bbe0abe1258945011a4fbc2538691055e17442dd90c3125a127488a8224855f0abc2f38a2a855f1c142dd86a7055e21cc3fd882509da4d1c228864b128a093c9b585f9119e3882157c2110e5509be38285bb094e1a9c34887fb104a243427693470cfe11443258945049e4dac2fc896884974fbc046894104de288c7e993b110e628c44128703121a1ae4125426fa7de1744046826f0e062cac50f426f8ba2287c2e88fd3276221cc5138825163a192c35384a70ff613b422890c904974db44434235943a00144ce4227a1861ddc127422593420014516420790823cd402e419f807a4662046c51b27da50a201ec85f0e763cd401e405d807a3dd402e89d1011a221c1b989e0811b1a947ba805d13a20fa47e2943f10fa067c4ea88470119067e7ba805d13a20fa40cf405d800a3dd44ca803d0e760174443820713aa43540bf840921c226f48cc89e0840f3dd40028995007a1cec352820710fa0f8487089bd23322c3a103c05d110e3dd44b086a5108e089a02ecf7512c21a941f9887d00ba2acc4ea405da70e3dd42f389da807b3dd4421805d007a221c974868f13c100f67ba803d12c200144ca82bd00ba210c3fb86a5040e1bdc4ee8225044f05fc7b389da844b1a94204884713b6275425585e709da13bc22880b723d6196c3258528840f1c9c3528fc50e564e344ed85e713aa47447e083331a7a1b1a01ec03d040d067e9bf89da807b067c3d78f750d4a245401e8f6702fe08944e88fe3108e098440f888680bb1a9402e822712961be498a893f1f89089e28c8f750d4a081c48a8731044a177c86c85b308de12d44d885950a1e01f48e587ba844b1a9443e42079eea00f41038f750bce2752103c91526f9017602e86a5011b05fc7b3803c80bb3dd4352803d20b6276428c8f75007a210c415805d1c064dcc44389d5108e034449b89dd26ea3b2a02ec0051eea265428c803d0e4e1a9437a86f713ba01744ea937f0a360fcc4e988870d3e278434782c080bb17f423788471e8209ba01ecf7513b50016002886f044d0016274803d000a023437c820702862584002873b21a61b443d3873f233213a401e808d0df2081c349833f0d4a21cc4388877104a201c3a18fc3111e017411284252042178c4ed4225867e1a4c274803d000a023437c82070f4e1cec8cc873f10ee1d0c3528873104a3f0c447805d0a3221c440390d30da245ac10f817502ce15dc2ef85e30c2a16ec1cb405d844a0174146829305a20b3c21282b30982028c3a993da844b12344ae842507521f0c3e287c70f223e7c4ad938f059e0abc1254207867e1a941f78bb70e6a231c103887310e21b4c14983a508421ea441287bd268a1cfc4ae8fc2811b001401e814309d20cfc35288a1113e02347e189d907de231c1038293074a2574210408d8286210479a893c800b050c5118225007a050c27486a5046a221c4b38fc314561a941f986f91c0621cc7d5886b01ca1ea4002848d011a0a1c023835487370bb40ba81671ff10d5629d85e30df2380c438880707e631bc5c282ec846b1be4349833f145608d42f18604846b08d4161803d02fe10241658a2b2592063c27984b90956280c8af8a0e846b0894113887310de1ea44128f45118a41544f942278286067a112c1430faa3cd40cfcf7512c100f60a186a507ea00f43ea8f35121500f61fa8143007a288c274864b287e22045099031129a08d201ec03d1c46067a01ec4e913c20fd4352939f10de1cec439882f0f521a4c19f86f90be2181424691990842107439f8225044e0a4c1d487c5104e00f47cf419f87ea1a949cf8871100e17c437c819f0a6e22044f081470af2114486783f50d4a4e7c4378f4520aa21c440388731f5627cc51885ef10b6283c4438a2b0b96280c184c69b1179067e1fa86a5273e21c440387bd09d21a4c19f86f90be21814246864b033e22cc45889e11436051c8188a030a4228ac826853b08461d3414982870735067e1fa86a5273e21cc3d484e90d260cfc37c85f10c0a123436f8421083a1cfc36886d3044a089c149819f111e3e820cfd39f10e21ef437c8f5d268a1d320a1c14302fe0fd40cf8fe510ee1d0c274864b067e0c220cfc14302fe0fd40cf84e90c960cfc270820706131074139c39f0d5d081e35287d70faa1cec79a93a121a5050e0cf84e90c961a4c19f82cb0d4a0714103887310de21dc3d48fab104a3d143a18745028613c4896889706aa279c1398887055a0c24505845309c113c642281438bf2081c43b874310e620944378f450f5220bc9bb83550d4a3f0c28c8fab033e13c4711885b110e050c4f389c30e4e0d6c75c93f0828703447c492b70a1e15fc34284512616098449b89bf028649e475c44f1840e21dc3a18873104a21bc7a287a9105e4ddc1aa873b09e11d16103886f0e760fbc1f484f192e22742103c19f05963dd43a2888709e20fa44ea80d10bfa211c4e88727126e3f041038705052e501c1a89369206a4d2c37685891e8113c60cf84e90c960cfc35287311fca3f142ef86cd09c210ec2788b4a8e8b1a94274864b033e0fcc7ba887d225a2752278c21f09e11386507912d1461067e0cf88870f5a05fc1f982cb0696))) (q (q (ReplayFast.packedGroup 6 0xfac1c9921e87d7221c4d683eb13c50e4e0c3857707c24b449e590af0b8e1fdc19386dd058607cc1c983d50dd61c642b1887b07de27840cf89de88fb011401990948027121c009424f8b5e1c14710884d049d119e42690f8888717540bf4415807e1fda1aac4dd10a23b32196c22f06aa06040c484150c260d540c7817b030205fc19681b7194a122c30589510b8a24848244415994e06dc0bf435586aa077c20a86130c16342a20ac18903020d540ee81df021e076c022818f030e01dc3058ca912a2343467c8c911a0e154492a8cf5051e03c4949435582f606040c48163192632dc28a85510eda204c309896b19690cb60db8c928383139c2718d6e82df0d540f581ed03ca3462081c48b00ce176433940e3954a0e5201dc03f0466040c07a80dd21ce067401c844320ee18440b7935b246204dc09f8115022e00ac014854901c64ffc2ba8eb90e064aac001827926a64b6c2098885103a0e5401d943b1d622f14030876102ee1f0c3a640e3805200fc872840f0002038c13a8fa704f20cb438186870dd9038e53b866d01c505be308803f0466040c07a80dd21ce067401c844320ee11f401f8415081e104c908860b08ce5154332830102de1f4c147873d092a12246e381c119fd12262458488892b33f40e08dc489131fcc3a6856b0936152446c8dc2882b119c2448415060111f601f90e7033a00e422190770ef2182c4a8847d092a4b4c20a812c910b0f7c3e085fe8ef3184401f8233020603d4873819d0072110c3bc483f89622f223bcc7790bbe1c14710900f0c862224214869b23fa47ec23947798bbe0e5442d857f23f609262ee82488e8b37240e08d008c87135c5e4457d8cee50c2221c03f0aed0c062be8cea85e70ae417b8679107d06ae30882bd088606ac0fd83b903fe102432191a3007e0f4c9088363238e03ec447869f110a221c17987790e8a0c044a093b3045e4ae4952488f857a190c8d183d324221c9c3728f391fee2f22440c92901391d160c3843488870af432183d324221c9c8d186e51e7203ec11981891fee0d8c8e38613179202a605484428c8706ac90880fb24a207d4119818908264bbc3938281057a4ad49f286430c261a042f685950d3e22f41ca86210b2a126c78988808c8703ec11981890e8a47f47b241aba1d21bac90891570356190c30885628c8748448ab8727050203ec15e92b50c86438404490e906c6069401f8887244200bc3e9803f0dca03ec43d86110c26084c216938117ca25041f9906c9103288460b85d51841211614782851d690926422824917b921fe7768e0703d2357a2adc6ed0ab61c7243eca9f1dd9216e48b8aa71539212687a81a6835706ac9ad4845a7ea17c42f18a70906335cc70d47cb991a32cc0e78cd68db3306460d87cb183622944988a870db20fd436f46d998361a94543868f0db22ec4378880112ae47b42f2434d84a60d322f2c8310bca17ac2f88ad48bcb2b8c2f28ada9063291452085e3147d1ece105808f18e2044c3d9482786f2182240fc9a92062192c82790d71336268c7ea9099133d1ffe75c837b1c411fae38285d7859e089a12ac44d02a209542b487eb026a21fa2b2c6fb1f8a21c43de934510ee1d0c43988250bae1b1c21087ff0aca05cc4ae47f7903e271435a89bf0fee270c4e489cf139a1b3c4c985d109b6270240fc9c90b9a273235ac9cd103e27242e689c50b7649fc4e489cb139e1fdc4e185cd138a207c35a888705861c9c2558eb9138e13cc0c783d309b60f7a40fc7f7138202344e546b5939a27242e689c50ba227044e787f713860fcc9bf8873104a1ad44e547fb8bf2081439545f588de16cc2fa47f7939a272c4e786a513921a3c3fb87fb15fe271a3fdc9c90b9a27142e8909913811fde4e486ef138a413c2e889c08f8f0b3c49d45719d1e37c42b88e8a8f8b280c0468a3488b306cc46843e5910e0f9422c46bd985a4a5c1cb43ff835e1af464c426587d609921b6c3ff06d9133638284cc8acb0fbc49741af835e4ff227ac3b10ac9025628584f48117025404542bb8dce0aea359c0f10d6512be3739332888312bc22047c38902229a3d7c68711451eb639388e68e0f080c8234517a25a3f8c14d846f0b661adc28b832104ea1c1c807807124e913d607b84f48f4f008c6a247918e4e4d721fcc791080a0fe459e4791949a0fec52c47539a0e32340f48cb28e8f07ac0f68d228e8b4c9c86e832a8e7f40cc9e3407d86be007c4dd905f00f910b6214842c8e633d6c18a8ed08bdf2b642f7472b8b5a2a92348c3151fdd0d1e1ca85ff068d14062808911114613da278d25709e2489a30dc2992769165e37086e70b2d18664998195032229022fec6e30a7a46822f7cb211525160e3058c948af303d40fc93c48aef171c1194553925605fa131c1df04c50d061a0833f0e8d14ee2d990fe8a6f0e0485f452982e200cc24593dc847f397c11f451b807e363a278c583137513be817883089db186c30c90a089d324ec8d64431839605fa152c2a5086113866e98d9903ba362a25cc1c11ba6361c0f48d14894f3c0470781e91ad1114e81f8da2884b37040de8e7e88474e9c1a843a98516398c14782851ce23e3473443a58dca0dec85243739aea0d561aa81e303be34921aacd3903d23782168c5531df10b3e382853d1c42116c91842c1935e434a159c6a50d4e) (ReplayFast.packedGroup 6 0xcee6ec81b9195d0ce605d86070c16180c2fb85f90ad633bc6388339178a2f9425b854906760fc4426913302263dfc8d2820b0b6e22740708411101e0f7c74181bf19fd104654d90eb1d010fc62fb8e2117c90cee0d3835b19de3ae219cc5f90c16181c19c833b0baa176c1cb853d017617e40d382c31fb633bc30185f707e21ae49728eb91c42481c1e487b3254a169c19843f18bf2069c30185f70fd50cee1f88c3121aa21c43da8c3107ea088c2fc8c71034e181c3058b910df60cec6168bc9072e47b40938ae116ba1a7c82b8772867316348a58119109a195c6d4820b09ca0ce21f8c5f90c160fc49e382231f3a0cea1f8c4ab0b9e069c0c785df0d620fc47b3822310de3f7c2e485350e0a116c5a7924305bd0fc611183f50677069c6778eb907862bb205dc0bb06762c942e785d3162a4264586433b817617542ed85dd072e42645844323837e30ea05bc0b70646247a19cc84d0e79036669881b9190902ee05d85f9082502ee30580bb01b20ce41f887fc8673182c2fc81a706724d841f881ae8673182c2128401080e4f5206cc5f70bf202ec7f7860b109a0c3467781a7069644ec8708705214902ee30585f70bf2177c05d80d9034e21343fe906f06fa0c0c8c582fe81b3036442683ff22961ff4837830305ff1d840de84c28177181c30586030ad602ec2ea85db0bba0e5c84c8927124a0ce205dc5f70c160cec20387790c0e180c2fc85df0ad6104406c830d08722a6c05d913308a600cc0de933b1d1e154419c40bb861a40640d79155253616dc3d1807704ea347445f82ff051e00c40df84c100fe352c05d80668f47044c3938f810ffe04e206cc7272316036485390e3102a325403883a507a910460d384110bde0c340df918b19891de642e88ac8677181c30586030ad63e9419d897512ee0ce219dcfa50c0e182c301856b0baa25944b1833984460fc47388df11d1a3a3c19c833b02d619ca3b0cd130366344239ed14b08c1151e2a381bd037e329a39bc5db0b9e257a2dac53d0e0a16d236ec5d514c11b662528b008d2b2ac434a8aae8d5723c47f1846f0bee212a34ac5d5132916d601d85b527211a169f789f68cff3aa476782cd19f519b62a185950b4e4daa330c0890b630f0490844638b62118c4f781f90b2910462088ad9034e20a43058e5488eb01d423a46499cb2375c0da8d0c8c5738ac0dc8ccc8c3b32ec71982cd070638aa302ced708323a0a27fc4ff133114062808b3086a746744ac42599cee096420b83528c03103c3fe421398e2069408c82128bd3468c0d08772805b00b4012807c8bc3178420745e3a10636d41f38a6e838341b40e08d7109d63c5a164d1e705920f522c1cb351d79159615687a90ff22efa0eac1d51bda351c0f38e788aab2864046873689e71f440bf44ed8bce1812267ca05000a2662254c33f0d4a21cc43b88250e863f0c43c8421083a12340778293255112960e285f10bd61b621dbc3b71d2e15446d244998bd217ac355444b889612945fa8b271801112e5498b23153910ce219802e87f7133c24c43e596661fdc20a8a5516b62d7c7ba886f1e8a0f9496b8b3887cb1fdc5ae85db0472177426d8b40876f15342aa8daa873b16cc2fc917286fb160c4a843738baa0e5a15cc86306e619846a0424186fa43f412042599cee3ba420c8ec684530d6c3f441d59ac2073c0ea41979ace076c706414387ca440c11441419792112c4f98a390c0205042d690f913c20c2c4a283fb146a1f14228814308de2c5c4d34141889628e4515894b146a4c5443887bd10e627cc50184a909e6066c0cc818f0f8a137c3528d3d0df2178c3008197038a22c445983e9000a269c1db888701a20ae435d89e106b21594199832b04c20e740a087a30c2608bc1188f890a1e15fc3428f7b04b245b425e43b7904a3eac1db92e9268603942764601832e112c2fd87c4832f112c51c8a2b140612a44f98bc902fe17ac0cb9127242e288c2d684e70bee1f12273c94321f1112e30085d113ca2f245028b1914021a942dd83e90c3a4e5c02e819f0fa21f24443899910e621bc3fb817f0556209439d87290d9a3d64a3e844b222a224c4ff864b27463a849a382610666146499886150bf2139a300c9fd13da1a54300817f07ce28b430e8887145a27f434a8a2909c601740cf82250d7621bc3fb82b90e761ca4366947d222a097434e8a270c964e8c750826106661f0417a9237065518064fe8695145a2f2451484e300ba067c11285fb0b7621cc20a88251eb2112c88a88930c9618ac30a44e792961f142ff84e31632174450089e5140a27dc98a886f0e76465c20a939709ce4454a3e864b10d9171618e85c4863f122c3004087810e0c9418f8ddc8b8b08540bf457786ea1bb22bac70b0e3219222abc75525a913fe40f899c89cf26644d085d1134d138e4fe808d14511376148803101d22b3c81344958cfe4c82045c6bb011511f62fb846f0b66430428785952396185203dc07b00e6213c150c02110360a821d5c16508f90d260f98348872713fc047894f0b290b26164802e83e70a8c2ab41858b5a06120c3d21f030e0e4c1f090e103e60fbc4ca41f3830e00141f789de830f278c1f6817f04620e4c1f0921f21c249dc1f582c307aa053c0f981870756125458f8a3726d202347df91a51409125643a876f091328dc0468a048727)) (q (ReplayFast.packedGroup 6 0x413c1414337946a28dc8c189f085a70af434e8f591f6e390a156c9a1134e1734122c5d109fd030639082ad0d520cdc3498f3f0de2219c5f8859d0f523eac41286d50dee09145df849705a61b1c2b280c109de19421f8c5d516e5035606a8b1487cb28a451a85d114010ce6859935921610c8e18e83c122d10bf63769233218e18a2175c40921621c9c4b742e3867e3e9450e82e310ce209451c868f2062413c325928714210b8e51c91990fee09562dd825485371c9c1eb802c837706ec137428b90f628b41458a38837721ec5168a390fee06ec145d0310ba228120ddca371472192c46688872332219c412882f0de214f451286eb0dce1a3c32a8a330d461f949e186c50c6628444d4833304c21aec0dd869d212e0132137c87b0b76158443d8a39089a09bc50242858d5611f2141c9e5173e17545ce4277956e173455a41d3945a07360e98078813b16cc02c40799862073461885db072e17745ee8c1b00f2027454a822304ee181c293839510ae26ac5c942778c2a413c2ff409d8b76027203ccc2f013a16ec03c8059152a306c6188b9322a6051c13b8ae3210a0cfc3058e050d7e038a13bc27709b62f7213bc5dd186101e613b809d0a7a005c382893b08b62ef40e98a95034e25b41f3817b00f2316c9ae4277802e16d404e424f96c643820e9c1d31459093639388c883a7016461881cd8bb60e5c2ee909917b9072e81984f51785070e2dd85f921860d144a241918b7650242b1413f83d2074a09ec2c321c504de1078158824723ec51e8e50822b00144d3410399ca18bc67840d981d2410206ac4d30a9a15446e640bb86c600ba05bc2e3061d029606b817e8137026c05281d903ca38ca052ce7f039a393204dcf011ca2072c742407982f607ec3c8840e806b17d42d98fe3225a055430a829b10e9005e2fc8017283642642a940178446177c2fc85f70c06182c303833900f2462c2088017006a064c0db80b70136044469480a50e3502de2d08111084902962458035036e064c2ef85f90bee180c3058607067201e48c58411002e026c0888115016e346c0b580a50c1617e42fb80792316005c30383390bbe180c2088035032606dc04d81112676045401180ad087215142b5812306fe0e0c1cb8e5d026d02de00b85f70c16181c19c85f900f2462c2ef8603082200d40c981b70136045408885450176048c05b40bb806a182c19c85f90bee01e48c580170c0e177c3018411032606dc04d8115014b0f7c05d80350326177c2fc85f70c06182c303833900f2462c20880a507c902ee75c809c814b490c75c82de81371514011802b0bbe343c2c7858d003e41c45a38b7924862fda01ac5f90bee01e48c58017004600a419c86070c16180c2b58d311c7238ec02180e5006a16846c680ad006605c42a8906f0ce60a3c1448e31049a38aa01ac6030c160ce471d86071c7217e42fb8079231634c42ef8411002e008c2b58111014a38cc6ec816b061a0f840928d3101ca010c04d80ad07be070c59482eb0efa38ac79a8035051219cc0818ff51f49029608a81110a8a048c7bc93af17c901e600b83390176181c30586030bee17e42ef837d102a1354088811500f234a422c80af01b20cec0ed8cbb0982029405bcbe509ca3de405b407980460354809807101ba088c2228111102a15ac19d804502d601e465d8e39006204f4339828f050638c430d8e2c827b111440a85490bb6173c5e4813f236e0e0c30e827715c101e6088833b02d60114057856b032606e40ee8cdd19ae122c1908ccf050601e409bc7370fe501e608a8eb9072d005e19c860b0bee17e400b918b00f202be1918c57037230f203cc5f90bee181c00b83390bbe462c1be81910a92182c40a929f060a180c26a80bb05fa15ac42680790b6e06cc0df8cc7195a122c0e885a3198a202c1908cbd050a0e4405740798bbe0ce42fc85f7002e462c1be8607032214f43058815017604f42c588cb026e01e403880d524f6009c23986b923fe0fc440a413d8672180c30585f90bee005c8c584d50bbe0df4426833b02d6011430381910a92205494f8305017615ac74c813d06f60e0c3158035051644d406e8cf324f637cc42a8fad07b506468c5813900e220fc06a413d8bbe0ce42fc85f7002e462c1be824f0279005e19c86070c16180c2fb85f9002e088c2ef84110322162c2c68585061a34a422981b71a1e10944658ed4884b10946a44453861a15ac71d8a911bb2122c0b584530942168c2a4824b027912864088e331bb24a7c465878307be46041758e2a88a737640b5933b061a168468780330aa2092c89a83df05ca0bac5628b28832315ac0c88d311c6e38e471d8a9109ca2f145f284b70a9220dc4078dd902e221346c64191832216846a4884d084b076c2e04191836e064c0c885df082210946878c830a7a12842fe839700ee176c4198bbb1bd6468c570833f0d7910960db884d20e2093c5f244118e4e1b843738c410b3210942298c57082206440c98ba288a706cc0de884d1895109662e81b318cd005e19c86070c16180c2fb85f90bbe0df426a801718824e645e283230822319a191c1b30645104663284e51889005e40a884d1a52116406c833b03b632ec26080a517ca2f2409e84e509ae0dec00b80b6814b05ac245856b0a9214f42d1880d106e40bc05b80a50b160b2c1f8c8cb07bd) (ReplayFast.packedGroup 6 0x456c879409b81da011c04d917906423b0204dc01d01da04a492d801d109a0294209809a8253471c393820f01a2033444d83cf22ae0f44372868311321c8c11d4109a1e6008c06940ed803a080c12240e78e0e007206cc8e301b2241c1fe891881b3238c20183f71245035e20d8eb4812b025418840a382d205946df40818d7a173c2ea8c10808b12e43a94015819e10ca008cc3907e62cb2007c29f0a6d00360468a42800f0964003800d1cde005466a8c6102fa004438687170e3225bc74386050522123c02280811a92080c719808301460bc473082cd01ae003c85640d780621cbc44180d8814705f405183770869020614880810606409c19f875f0fda194a022c00d04b20054008817e802b31840be81c526b900360038259083200540228007083233ac073803100020964006817d10761c5c7598edb008e0a1c0ae87190ad618140ba92de81470f3c00c400d800e106412c8e010e2e3b6c0b38007083233ac0738011008a08b43c587890062096438c8605101244fc13f82871d4e3acc91282f30d3a0032022c007083233ac07380310022096405187170e323b6c302848f02ea035c700804506ce08b41768787051a1d947538f4d070236ca06bc00704b210643868c7300221c8c36d80188147106400acc73038a07640e88ed912d23802008c00700221064a0f4011800e09646308e6f00221c3438c8605002a060c85240158e2e3a1c01f8cd518c2035c28d8913034a465404783391a9237bc18181e709b9004612c93fd03061c3438b800f98c20e041bc87db0c51001e3f883ed001e001c12c80192442097c33f82b71341003e0038259001e269c00c867f2442097a007c2cb0871001e7678e7f04b2001c707810902ce011407680110146003a008ccfb0cfe3aa41448010800f39fc67d8c7d01da096405180150cfe04240038dc102220de40948eff02ea00440248efb24564c5a094c37909e1001e076836702da001c008401584b239fc0518377002a042400740a38522028a084c7170e323c0c2478efe81471c5c781400f870237040b68cfb01da004419a800e802b31f402480471df63afc915823724521904391400f81da0d9c1c08dc10756383c0b68cfb006204bc39c88050e9615243cc87690eaa04a4084800f002a028c25b87191dfe0b4431092d91e063bec1348ebf046e48a498b862326350046018836701b21d243bd80110f2e370412383811d5110e64d383eda42200621f4c5ad21f205fc00b884d0e550f764a18e20876b506c0bf436d876a435c1b643b5876a110c54343b5876a0db41ac8fd310e620bc818864b08862a3a1dac44315290ece2ee817e86db05fc2ea85dd14e10dae0ca817e86b305fc53d85d514f10cde75c833388860e5c2ed817e85c717e410b4087863a021c41e42aba0b251343644245811e3fb211cc5d50bb608e20e6c5d50399089e02c82ac811b089c2e6808d0489089e4d0808d8556176c2ea85dd072e01e4561808d15aa3e6c439882f089a40c434d904f0c962b2c3f2874f15b90236113853d05561a541f6870508b60aec207808d034e1864726422785c61c143d6853d0b5a388423391730bee089c85691fc85c70f74155808d0446005c0d386190b6a38ca15dc3db08b60f7a15bc5d505590aae0bf85d514810a6e01f801880f701ec73942738aea1852133c5e90e0a0a6a027c545009e0aea12ec3ef15f908ee2e1815d23b20962108c7e70661066e02c801883331aa42b24141a7d64d3a055c549134e13fc2e889a08153192c8188a1a803305040468a39146a017443887b5000a269c20884db14360064325911523861fdc121835704ce1bcc1b58273129500660468a39146a00144d3841107d20174439886f1e8a136c0558887143620bc35280a90da21b3436986f30fee51f488a825d14621c549d18631145610e41b68a0f02fe179c6738fd508aa153c0cd8199129600642fc8eae8157214c3fb947d222a28c438487150f7e2782054c08d082228ac51c83e9146a00144d3866909b6017443788730d4a10e45078a1b0a723d147ef83e90bce12ac2e480a90cce22ac3fb947d14620adc1ac89e081531c9433a82110765023615a82e309be023443d84db09110236208808d0fee067c48489de811b0b8c26f82b5011a02a47a48a010ba2138a054c08d0822286437790bc811b0b8c358841107d2137c15a868f00ba1f24439886f055620bc412873b04761d04366808d0aaa1a7c7ac947d21e2445412e865d142e1ddc32593a30c624a1c58e826127ee0ccc28c8ed105ea02ac05487dd0041023617184df011a0ad42dd833728fa43c488a89ff0eee192c7ea894b0e0a43e4113838512890cde26d82b485c70b8c15a833713be01740cf886f0fee1cec11d83b513ad0cde20882b505c60cdc1ac8d570df6242437791850fee221c1da8bc9072e10e68af84f2876b3d240a0433787d228344ea8685033e1cd43fb86ef1e92281a171c2b503a64a8c2e88a1d09b6281215ad21f08220ab41da886f056a0b8c21c8a3685c700147f28a2e856b0ab4229841102820ad41718a0d0d9e28da171d39705c50ad620885fb0d6e457c44382b5066d114e208817f08a626a43e889a088a710445ab939708730b8c0a0441193ea10444f989f1011a0014141899713da173426d89e8884b067c3fb441193e627b42e685d113d2)))) (q (q (q (ReplayFast.packedGroup 6 0x146443b8743038a12a42108aab043e09ca073c887155619bc3e3805881b30d6c393888701b219bc75c805881b3221c1eb83e10022036457e8aa321261bec34988c71d420e3c02c40d980220f84443835b0e4e23a442f8f3510723f1c7f286f915f22bd490a80d915e5036e12086ae81b3173457b40bb86c202ea06bc3151ef61562069c01121260cfc04640cd9a5e1c02063ce051c8e076c6ae40c58a56118a05ec1eb027d029649d84cc813708e4a3d4081838a0d5202bc6e90749015637385fc80a71bac25740518a7e1102024c0071af100d60e289fa8053099c02c4011809200442ea8035143200a41f24049945200d41cb801100521cca01ad297002100a6014844d20c500a68279099005211ec814402989b6004401482b715bd00a60148255002200d45ad85d50d6900d6008869700221bc486b90992062192c01a882b10de0124611901518390126008804917fe1bf45fc40498fca3f4c61a40358de24832014d0d704aa4264818864b002200a43ce8b3b17662ae45d287e50de20b02014d0d7024a095484c90310c96054412180110e3e00a434b82b1006a2d4c5ad8b611692185c35687e509563ec201ac697024a054412186f106ae1ee2014c01115522b945668ad70de20d5c1b887b70fc900460148011178228d400b80528023004461c8c2d006a2a6451a80bd17fa174c8af8be0806b30e43e88c2c802330e401a8c2d165a0044892886f1e8a01440248bc080a700a451a87c7010101466168029146a005c2e787c71821012693e8a34806b30b401a8bfd0bce30e201acc2d187217ac54c805318722e5c1f780290b661c1461685eb1532177c0248bc100aa1eec96e80350a5614b45f08c3311221a643578ae90c9644448b393a3165a1144130855f0b264d34768811d00a1015661680290c2628d41428f8f1866406c43b90c4809330e45cb86fb005230b42f58a9904ce2ba4024821f046215b458f8b2c809330b461c85eb153200a41338ae9146a2e5c2d985df0f764b7401a852d17c230cc58f9471165900a65cb802900922a62029c03f1469012602c8a34805300a461c4047819214b42bf4029985a30842f88a350326088c22e82570efe19ac21b400b91fa0e343fb4009858e00ba003c007008e002400e800b216226cc41d88dd11ee00a401187730642178c63f400b808e002400388f7008e00240038691003a0c840058e7c800f011c00e81f9041e001c18a8055003a012473e883b02fa1c3402b8ee518f6014c76c4057803a05f402484191e3231fc0298f0080ab011c0038315003a083c0fc80491d3a31a473e883b02fa3a14386805386ea015a003c01d041e07e41018047000e03648f393ad00a5001e023845f000e00243c7801d041e080c0e280551caa341c756834f1dc20b340a94007803a07e463480491d3a00243c7820f008e0d3c0038e7d107643f40be83750c82015e91591d6808f002400e8057008e07e48a8404780ae011c00e8e6b0136083c761841708323aec75a817d05460d4a04dc0471cd6002402b8fef01b63ad40118047003a42c40944057808e007402b820f1d8607e4735809b082e106475d92611d69026e023801d00ae083c76181f91cd6026c20b870d1d75026e04d8047003a015c1078ec303f239ac06280491d8a31b4004841708323aec7608eb502fa0a9c2bb831b0c8a11e204dc047003a015c1078ec303f239ac0248ec518da16442c4841708323aec7608eb5054615dc1d7405780120074005809b008e39ac02b8ec30012462c67480e71c8206c4218409b808e39ac161804700ae3b0c00e841706723aea02bc047003a0c5c75a80571cd60424207405780120074005c0a52611002602380ed01360024720800b01a2015c2078ec280af015c48d88b90326104202bc3e706d622ea005c0470012002c761809b01b1002e00e820f0136102a004c01d00120c8406940098012034422f800b0136002406880c700ae033400e81f90092036478c80d71ec239f206bc46b08de0d7c3f14057803a012414c90fd11aa03642328f188017002406380d1003a002c14c90fd09062352005c01d2462002401f80d1013603b406c800b1caa3bbc7568dd306d20b5c48088f5120a460c47040098136012400485e31e31002600e80091366454c0b0802900a74c1473e40098a0613f400e884d013643642c08f6501ae00a408d930524520e2473e8009025e3c02004c01d109a026c26f800900a6015402b85e302823c6c6e980650256341a097c01d109a222c1fc88f281af140c27e90d9003a43cc858815900ee09ec18a8e7c813703b400e809b01a2033c16180d70642479c1ea8363263a00bc2348f9881af026c16186bb019e0344076801d008e012476284fd01ae479c1ea836311324c7206bc09b008e032418b8eb501ae39ac00e804702130bac09440d7a4a2007204dc01d0212034c04d80f524a1034e10780d701a6009401184b504fa145c0b040d780e601c413a8029026d026e00e8109041e026c1df8727008e01247628e6b250a035c07b8eb511ba011c094c41b1d75035e0238e6b003a083c069802321623aec94680d68213026c393801d008e012408481291d863b147358419082e3ad475d80f705b246f2094c0ed23ce4eb497b8e7c821303d40fc8108814b008c879409b8092026c27e8f0c813703b400e81290136) (ReplayFast.packedGroup 6 0x13b45d040cf887a1a9436b405b8812016a04fc4090a32016e2fc87bb03f6104449d809a809700ac1f0800d00961a9402d840915762db4349833f0df620e4750887310ee192c41287431f86146404f85f90f761abc10f8b1a813f00ac006809f0095016e006802b0096016c04fc0590229016e025805b2126045499480d90bf20f842d982df107221cc43b88250e8646ac20e821f073e185420f86ae80b7045455580590f8e1032025cbc30e4e0d6c9e38eb900b228e2015c04b067e012c158869300560ec41f0805b081a2e6482a87cd0f520b540678be3013e0062067c00d22be074c4ba89770566300415886930e4a12ac98187d71086108420e86c50d8e05cc0778293091a0bb40ca924a80b7012c01583e100b61a9415886930762003439681a309761f54420864b0842107490086c702e60e7c255848d0f1a1abc02f405b8d4a0ac43ad8b90809700ac570869500562bac1d883e1107221bc7a28f8f003100ae1f0802b00961a94416805b0d2a4e24377873480b7012c35283e1105a0adc12a89a121de09b2025c33f27a500ae01583b1039a0062015c3e10d4a20b401586950d4a20b434786fb1d420adc3259031055a43bc561402b8d4a0f8441686951aae1bbc9c4400d8022033c015800d14b21bc48cc88650f6a299c8be82430f62074c0a885d114e90036015833301ce016c02586a500561a3c06783ef0c7a2fc400686f109b603b2073c05b0b76033c0158a4b0de216a42ef84e70db1016e025802b0d1e1b3437c86fb0dee1d044338825268e146452f8a63050a0fa2025c0cf0056192c02d810307de0fcc07386f10b521bd437c86f714be0ccc2d9853d0e3a291c53185c72796158c138804a81cf039c081c05b0c96033c01590ed0de21bbc528903101db0ecc527405b8c96016c06785df0212040c08e80ed0df2294a08ec02b0de21b7c39a88f88207016c32585df0212040c07341098e4e00ac19985b30e0a0cdc49d87ad0a95040e015919910be3cd41f78a5f262a2982076c5df0d4a00ac34780cf01ce2fc43778a510b76139c40040e7819e17ca02dc02b019e016c526919910be3cd452d8f7514d9033e02d80cf14da0044067805b0056296c2f187350dde29a412a83b4819f0d6c393802b0aa63ae40bf836d209e506a058cf312445016e067802b0162355c1d8896d019e0f8c07383b1081e016c1ec8e4c81cf0ec40d3405b80b6039c52e891d0055039e02d80b10056355c54a85cd1509016e02d80e70019033e0bf86dd005502c602d800d00561bbc05880cf01cf3d241da40cf8056110c1cb40b180561bbc378805b001a294452a802b0ba2136c527405b805600449cb82cb0762074c2ea82b480a7104c18c8938805700440768a43153a1a9453286fb07de3f1c43988251f86146419f86931d42192c0738e2314ae0d6c4178fab02122a5c28f8a49058600ac1308f650c6a189c38784510cee19ec539936506b237fc286832107aa180c3d982ae8057299454e86fb07de00447e3887301da290c412833f0d263a84325802b06b24d94539903115062a4c2e7817e805700ac5328a9d0df60fbc0088fc710e63eac0768a4302122a5c28f8a490d4a20947e18519067e1a4c75080e700a620741848a43067e2a7446188c114e6451c081809f0951014e076801114860cfc5328a9d1c46295c1f786fb0d263a8432586a51f8e21cc4128fc30a323eac0848a970a3e292407382c30056014c02d8a930162353c53940b18ba605fa02dcf3106b621548478b0b019e0b1c089805b0271014e35d92910c4a18a45398dff211e02c2015c0e714ca2a7437d83ef00223f1c4398fab01da290c0848a970a3e2924161833f0d263a8432786a5104a3f0c24685190c96388c52b8871100e230c460811d0d76014c013802b096610a42348781213e18a45458a7304b6148405891c9211e4da42bf85df14762a4c2e9839a816302c4195405394ca2a7437d83ef00223f1c4398fab01da290c0848a970a3e29244128e2314ae0cfc3498ea10c96047435d86a51f861464073835b0e4e014c22d870522c21124312812714e615f4058d1470c7d014e5328a9d0df60fbc0088fc710e63eac0768a4302122a5c28f8a49104a388c52b833f0d263a84325811d0d76039c16186a51f8614641ad87270dc6014c05881270922208c75c8f84824f1894314867b211e096c28983511ef211d2058c6bb06564a14067850701921a6c0588a730c7e0294411411d86b21ddc9b2929114e5042600880ed14862a743528a650df60fbc7e38873104a3f0c19f86931d42192c7d58721021231aca36841314920d2c1ac886b18ea2392084c62d153a299437d83ef00223f1c43b874310e21ef40768a43067e09847e68a43153a1a9437d83ef1f8e21cc4128fc310ee1d0c19f86931d42230c4608005118e10841d1822b05b503b653280e712ae295c0bf80ed0f6a049c54184db282d03b654e83ef10e220e400840e7802229945358a9d11b617bc00c40dba3a60bd206cc0110052039c1a58b5501b22cbc12e8aa321262bf459285f90d261bec7118ee10e0a45d47508aef0bce1b6c0d083c50c960d6c5888773225a036a073d0e10add00a601480d9910e0ec455580590f8e026a014c56f01b200a444340d981ce0f840088afd107223b4477856f01b20d6c3938aa3212621cc41286a51f86)) (q (ReplayFast.packedGroup 6 0x1842bc93d127c645449ca8e2701463bdc1909255108a1d2a091c47f090a3c9c7da8f22823b184c00440f1800e008c004800d0196389c32481db27a235f2065c19d21ce003401c91d302f612fa003c009006a047400380230c22184c0088e591cae122c0658e4701e21b0472d87090e2e392c0bb828f0e9a15242a891db1b31047601980311b324fac66540078086001c6a040cb806a00243098e570c223964842907702c605ec0c08de71b3215442d5837d05ca394201ac0230012184430980cb23a603d49e8811d21f200d45e440cb801a032c09b840f0762104c00486130c2204742ca893b01372f2404d85ed0d01047600680271269026e5e49187128e026c22540cb8012008c0bd935c806b46cc1104027801a216c25281cc804b176c1b940239eda1c9c006802318fe317c1fa896c80470024006802303ca078c0ef8c530af2311a011c009001a316c0f581ed189a15e46214009801a0024393840f1a3d0026004800d004a2f2400881e1081e00940118009001a00d40e486150a4e0e5c24c885710f608d450d91a308490096011800d001200d4092831d03c2103c3e38f5280470034004853b0639002600485b3001204ac065884d024e003430a859522ca14044a784fd092619dc33e8011004e0094011872b0a0a07f41e98091253e376c02781c7067e106c569808d15c219341564009801a032c426812b00120474091890f0e16116a08ed1a31129002600680cb109a1854093801123a6002408e83470a0a051208ec527023a04fe26782ad044a17440028a3880130034065884d0c2a049c28080110256474c8d1869f027e002408e81c70fee06ec0cf83a113c104fe1a387c502771fdc0cf81ba8257032c426840f024d032e8e980cb192a0062065c13f019604ac09385010cfa421c33b919f0c1a165427e80110a0a0542095c0cb0b66032c09f91d3192a1464095922b02761404008868d0f8e21ec35288dd0d5e192c10386c28257421c00686e50dd60d8c1ad86711f3242c43fb887b129e13f40958027205a109c35c80912242514c15d9456827f1eec065412387be048a065c00d027e032c0a48123024e00341ef861500221c547ac89028293032c87f86148283056c30a40cb827e027c2dc80cb028205241e985010cee421c8cf83de8293027c2dc80cb0282003498e83bd024505068a18126827f474c64a801906b6468c0a0861500222c2c0a892c7045204fc2b181530a0205220a9c6230ad105468e98c95001a05166ed833f055905068e98c950032468c2dd8011027f0ab4002887a827b05c411f413b9f320f54065c6830d1204f416187af0a1902f606580bc81bf34ac418407f83aa16dc9a987cb00621d8c0df83a91a9601fc747857101be1fca05ec0bd1a4a075c6f8413782de0ae2097c6e30dd601dc03d40b7816e16c2007c00f289504ae2f58a2b028a276a094c00d0f06474c182411fa00e17fa03cc0790baa1f3a08ec00d10ae092442d40c18ac62f22059c00d0bfe06ac8b440ad87ae182c12781ab01334f7c83b818121e9021ea078317227500a6044800d015a047c875943b153622b436080cc801f3154059400980121c9c08e809e8013004438687190e2e04ac296811d00120a7c00784350b7a15a404f86230c26191c27b8087081200a410a913b0cc2159a043c00d08260c7404588fe80130474008861302561c5c81881290e1a470c31492452792027c3d68029001a104c00483c921d6507430493fd126a486c0554009801a0c74043809922de0022014c3e1007e102401487f7037602ac0608114825704a4008870d0e2e0f84309852b0a5a0474293813b025643340978627238619dc967935f22f606bc3fb81bb099e50fc352857b022904be09d829f025e113c215862306ca0f241e383bd0b4213dc2e2412f85fa22a4979412ba20e4b640c5412992760eea093c83d042e0032077d155284603ba08ec52b0a5a2242084c7050b7e04243dd865f10e9042638285af1d7225142df849d1ff9040e25387471c2e079c6b6409f8536069c04f40ef937237ba076c1cf191500066e5800128021b046b540cb817a07640f68d1a813f0f6404f80190536003406586a124621682065c29b081d027e00c860b07b2027c728803b03022d1204fc01905360034065809f01cf05ec01d40cb80320a6c0658c591a6e474c07381810cc9039e0658d3701ea0a6c11940cb80320a6c00681df007605ec0c08d2318a2474c388409f83c607a46ef404b802e17fa00fc02b001a012c1ed85bb00322aac02c89452112388429e8705203e072c63e801f0696424c767404b80560034025801907b616ec5558059128a42243828e210a7a407c00f8c7d0baa160a00fc5ed003e1bb4413802501960b1410892a480b70dcc00c404b80560d2c00c83db0c6e17549ce8ece80570034015804b00b6103438f83e101b21aa419e809f0dde3e943a087350dbe43b421d88670d2a1b547d581991bf6494c4da84fb26f5027e06c835b0e4e027c75c8059019e001411340cf8516278c32582650caa28ca04fc09b0469016e0068409009600ac02d80590821016e20483e1013e016c067915f108e14ac29682830f3a1a8c34788910d5e192c36188411e6a3f942e88bbc819f016c04f84090c26033c84487fb08220f6c1fd8814819f09dc34780cf067e1b343778baf072e) (ReplayFast.packedGroup 6 0x1bcc29c805680d328ac39391d10bee280c3e385cb1435019635487f70376067c19e906913c1018609d81151471015e88789e0809f0f5498e830c808312b411040218042015c0084021841a3adc00886030042013c899810727f61c5c02086eb000229f432e82a0808333bca1d87090081013e008804f002e083492688592272092c7c5870927f5015e00b820d27fa064489c8cef081e0f24a1d92191b96386431d404f841a44cc08984b10349010612583c9013d00861068cef23a6262c9fe40018042010401f809f0022012c1e483c1001a1c9c027852700ae1e54899808922960694090800080af00fc04f804b009e149c1e583c907820f847ed8c710e4e46940d784d70226447c304844704164aac288404f8082008401f809f00960f041f08c711ec606bca0f8f7f022648747c08f5f041601dc0a1909f0afa47f413c40218082027c1e0803f210a0082020c09f00220f241e0803f0e4e013c02b80410b62027a02bc017001a50e497791331f164b14044914b032203f40d29139000350ec000404f813e00fc008804b07960f0439382bf0d3e47442938f930a16469482b91332296069402782e105a5013e01f800d09f21884305800080831a7401f809f00960f2c1e083e10e4e0be4799860b035e044c7c081a5011644ea010c5091e620102005c05727ce013c02b809f00c21f4c1b1800b0c1600348a481028017015c04f804f00c21f4c37586e524424d6c08081f7045e002c14e863904120082005c415007e002c44583eb0c220e742b189531791018604f922126b642ac87493bf11be18e401f83eb0015015e027810100ae0d6c1a48f9480af015c0f881f700c2066c274805700c218440f8819b278201a4248849303ee03148b2838b1e66066c99b864280c3015c0cd861100ae07c411781f7020245949e0838703e64d8c3c980550ac1015e04c81a6809f040493281f5065e212430581f5033a4da40fa809f079641dc0c48101065e45c4027831900ad013e0fa8fdb18e20404932928f24a2003443f809f079241dc0c48cef065e439c8b88fd90632013c1ca84711ada3c347608f111b92385c24d84810066042c0a6839101722dda027ceb922e6013c5e4405799de015c33d919e80af33bc8e88c710d1601ac0604041906a3e0440a403987ea3e7201ac407080a2bf2011c1a7000d00260d38008803b46fc1f88b7480370aa4010400f817a003a009c01b0b66004a00dc0130ad6007470e8e55021e006c00681271e3a052c3b887650a2a374c0c080550739004e00d800d024e007470e821f045e01640cd86110c263c0478d801300ae3dbc01140139e3a05ac0098dd2803b006c006821d024e087c00e805900322504068802381b200448d587d51e6a0174067401d824e006c006822f0ad616cc0d4870512764684309801d0032008c14a8de08047008c6ca8dd104c6373a011c1b7010a020200ed16500da0f5200dc1c5000d004e03285aa800f00d4004801302f62134873819d0072254400480070082008c009884d02f641dc873819d0072007400d8011043e0cfc8a990f3023601248d187f71d7221ec0cf924313c1012604689a6803b012467a401b80320024009884d21ce05ec0ce803912a1004e020800700460024006801d002604dc8e980610106031c00d818703ba3834702828f01d2028c270810d0142154494940a3a7a2002200dc013018e3b8470e800d000e008c09b91d300c20074020800927a24f8c2708eef00360a3c3b285290145031e00680070026008c09b91d300c2010400490770302138428a87690eae1fd405081dd0147184c78d40a18c263892041c00d000e004c011813723a6018400481b527a21382030ccb903ba341a024c6130105004e0098061003a01040038009001a184c050843f014603ac26092d50eaa1d6440187670a2a01240c09077018e1acc065817702d6065c38b8e288197130424580eb25aa1d64401852500620d02051cd7b03b63892050c041000e002400680fb27d63ddc6c180490aa214543b688130c2602840ed896b1af5028628a876d102615444b58e2480c3004c0038009001a06e40db843f27d6012668b81db1b15004e004802323a64f444a880090046474c00380f504660cb40ce925527c64f4402080131b0600743098061010603a414780491c4a362c245810d05f5020e6db8ee70aa2130409e4049851e0122030cdbf1dea25542a8813c809303a401880491baa130418f8556809303a4041804905961544050404987b60f7c1de836707120eac247848709163cb43108f2080270024003802323a603d4119832d010601049f193d11b06067492a801d001a3b6443e8e17051e043c92a8ed901d237242cf94470142004c949921b1e123c3c311850080830024308800700460024065804101e221343244041823a3cac0048023000e032c6868011098201241ee8bc910f646dc26b84b1234a006400282ad00820afc3bb80a326120182020c7050046010423680bb222e1bb4129804e8147139c5f240498012008c00380cb1a1a047479580eb09824b543ac88030eaa004487380490082028c95986551e5d028e22884df0d4e11c43c2842f09ae09bc9fa8b5913f901060048023000e032c6868f27008235f49f191fc8093002401180070196343479580eb00620674873800d0246148c26f84770092))) (q (q (ReplayFast.packedGroup 6 0xb449d856300b2001c63888ff00d6023c01990eb0e8a0e542bf85e0806700543058029005a24ec02c80070c22158c47f808f18e201ac2a09195033a008c0068ff70c260f340228027210a04b426c8079080a0072016c03300b200543058007005a43ac0068881094a0fd409640338052005430586110c2601242ca8033007e08bc5e484d704424d8c33d871280671c1430586110c26001c41f8212805b00a400a860b0c22184c3a2802d07621c9c332800b24220c0401987050b2a4594036879b03de0ee40d28413011e026a019c059067e1792016c029002a182c30886130092027c011805f045e4f041ce812f26c6190a014c0150fa6199401480150fa6182c00380591c42184c3214029802a1f4c02492510c16001c02c80e70e0a13441ed8e210af205ec309834527022f94012873f038100560248063001a00cc677802900123f6c638802d27fa06bc02b90eb078a00d482590b5007a050408c82cf09ee252400a402d80c600a400480331fb633bc006808923a6452c0d280bb22d2003c4898f1e805300cc03180170b3633bc00680291226069c0d2820b01121fba014c03300c6005c2cd86030c0e33bc024818d005200b402181311f1613149b082e9023e132c15288d3254a43a2021c02d0066018c00b859b19de003402493fd0fde446404a82e712e500b60198063081e00b2014c03300c6005c2cd8603031a010c014802d8bc6020464f40298066018c00b859b0c0e33bc006804f078a00b43f78029032244e2016c0630066010c3018cef009242d4047802d21161c2432c8c710cc5013e0198063002e166c3038cef001a4ff48e980828087181c87580208067018c00680490b42325400380170c06181c6cb807305fe010c07280690e4e131402783bd00ee41bc03a8d0f00de06dc0de80331c7e0a3c38b812880eb018c00386071b2e01242d08c95002e01cc03484c5009e0ef403b906f0d821c9c17f80e50086180c2c3896928760e9c0498d9b051e00cc957404f809e0032034c06300d101ce64a806323a6462c393917b0bc61ff2031c049007e2aac02c8073010a325404680750c1a43e40318025041e1cfc3fe408580e60164555803f0092080c3ec809d00c501ce039807500b22aac01f80490fb20274710870500c6055c0aa9269285608649a083e105fe009416f8bc9278e20e43b786fb10e609c4739882f0c9602142938be4810b1a9c27585e70c6230a203ac059155600fc3ec826721220192039c059007e2aac02493fd20e61184039872726960d6c1eb82cf2456108c32b83ff09d6036458f8be480e7325402c8aab007e01243ec809d1c42018c1028c9f00e3160c2ea873e80c716548b2849311221abc0c688d68093012407f86130c0e03e402b860d00b243e403a8531192a018c475844f194246d42b584610086041464c854727fa14b406e83db00e20814206806f0b2a41e43a88f730fce32aa038c04901fe184c9fe806307b6041407c8c9f060e18da031c0490c26181c07c80ff00ae00fc306805921f215ac0e284610086041464c90730a8e4ff464a853101ba01cc03a872707fe4d2c1ad83c507820364915865b0e0a0c9c32b8003111208f424084eb017e1c5c061881119561d7c031829110d20eda02bc00d00ae0022024c07100e6021402486110c1608c408080f50076008c0038cef204601143a290f51226069440b8413008e038c012844a808b001c638800d004643ac1e284c7008a006600c85d508ad0126046808500e232548118cef001a4ff48758763193e023c07b85e3006a0f0c00b804911fe44e2042c0dd00e201cc03a80fb01fa03cc0428d9720de0234006800705fe005c301804302be01bc68781b7037a38fc38b8033051e0e9a042c0fb010a023655587bb00b1021603a807300e203cc07e80fb001a33bc81181a701060f0400781910052005c89c4083a2d2008407740818112027c0d6835f269e223203bc0fd05ca108c1ef4047808e022a034c5e30c0101960e2802b23f1018679a8f3d1fd622da02ec323001d015e45a93fc806700cc0de81b71c7615443ba4049a87600b201ec59b228500d683981d903d63a92016c00523a6477ca094019806a2cbc2008b98800b004402b802d007a21ec00c800512ae012201ec057003200f44ab813e807b095402b402d805a006402e805710f628b44ab82550ba2133a016c02d287e1a9402b801906b61c9c02e868f00c23d0c2ba888707d63f144398825007a02b4307851c807b00f402e40618032017402b83d7007b00f400280aa807b08d42e68224805b0064030802d0bf2015c02e868f04ce1f1c11a86ef007a1ca2016c01900c2015c382872706b6116c4dd8543000a01248d190e107ae00b403e806b1e9e104c04480b680c3015c00c824d10f5017600c8a39022a255c02bc09f0fee0194443813b00ba288c0308a31145628e4390931510e201a43e28a0f1faa015c054406994724c5443887bd0d4a278489b90690eba0032030c09f02760174032888700c20af43938703145601a43d6869d27720d34a31406994361c9c2e58a0323a2518a02ec09f027628e4352872100ca221c03087270fee15ac2d9805d145621c443787bd1fbe01a43e28a0f0d3e179c25580770d72218475c8a1b13c214e41d0906907de1bec3ef83990686172203bc7051462015c2eb8a1a80af) (ReplayFast.packedGroup 6 0x350c0e78de8802b000400d8007002e003400980090029006e007808c8033000c1eb800b06fe1c9c0078001001a001c426830d08260efc0258001000e180c00b800d0026000c35d8009002a436c05a92e1065637fc8fe8f7c802b003c000800b109a003422c833a8027003c00180010016004c0068007109a005c30186070032012c2568015061a104c20783bd077e353c35d87271f0e0f7c1bf801b09ae0dbc38186088037132ca20871d0f42282200ac0130002001c02586070006142c00d869f115e3f8400a809e803700640098001000e012c28380510c0e000c00583df07b61e541c1837b06fe04cc09a872709ae182416484470e12104c42a83210192006a00cc00b0006000400980070c0e003c00c83df07b60dec00e8795236e50942098855088a00040038017001e002c426800d004a088c19f933f067500760058003247a00040078013109a00641ed872702520f7c1c180070c0616dc303800d096e0c3469483bf003a19dc00f84df00820b7c26580b104460e8c3d287e1267600dc033401f8002004c0258006803b004c007800d0002002c426830d0826001c0018019003a0f6a00cc00b002621340008007001a003c34f8019061a104c207801d917a012a00cc0030002004c0038607115e1a7c00a93ff1892012a00ac00b109a0004003800d001e000c1c183d7081e178c00a8a8d18a5005604a80da8027003c00180010016071401f8aab00b20e0c1bd837f0026495c171821500560f5c34f87d90d5e0e742af81a9081a45ec29780870a8615142138321064a425c917909a8027002c001803f06f60164555800f000216b48618afb0c2a0fec0578eb8801f000c000800b0c160604003805904621c1402a839d0576070c92b40038002002c001860b0302001c01d81c500b208c43828055073a116c92b81c3003d000e000800b00060e14555800d102a20648e982aa801300740a393f50ba6177460c4003800220640058007007e0164001821524ae044400940038002001c02c881500164af400192570b5a430c57d83fb0c29000e000800700b2002c00181170739000e000800700b20b8c40a803f00ca4af434f91a3103210343988325113900060048059001a002c08980010c1606049ad876b033a008c83b80ad18e2465400190eb098e009c00c80d31dc1000e00480590016044c000860b034a025c011935b06b60cbc89987930c22184c677859b102e104c02380e31ff6003c9fa84bd0aba50ec001400f8016002402c80010c261e4c08981a5012e3fec10f800d031e01e4100801c8007002402c80010c161844005935b19de184c3c98113034a0cbc40b8413008e166c071818120ee3c4a000c00900b2002c899800900b2002c0899149001e002402c859b000232c40df8dee8003003c0048059001a00542cd805d0c0e00a4000802108260c4c68e800b02263d7c301805300063a04681848d08260c4c070800d005e06fc2608e831cce05ac14387f30e9a051c2ed802c805f038400680ed005e337a000c00900b233bc209800b02263d7c303800f00420c3c38b80010c3e4822017c16b1d02122c2098313199e00346818053050e000c96f874d028e176c2ec802d84422dd2014c00900b200342cd80ee802b003c0048059081e178c3f8400f802a0f14014800900b243ac0058113253e00342cd9133034a023c00781d5115a1b2c303860300961e7c1478a9b01be137ca21848b0d82006406687cb00fe3dec01884c11a3a019a014c00900b243ac0058113253e33bc006859b002a0f141e18c71034a025c047800f0c0e012c01490e11e620d2c13586bb0662035c14b92fd0ab500a67c083df22760b9c84f4015801201640d340098016044c00b818500122134918925702f21f4c0e290c30c2a004c38287c7128a19e434386e9280a007c00a838306fe1abc25182f4802b01ec17b810526c5004e0bc88210211002600b800b02260c2c49d85b30abe471430a8009038a004c04880a5043643c40154009801a00241c9805c8027002c00b81a90e0a24ec2d285b322e6044c8e286150a4e19b42a1855f06161abc24f8139038a004c6ce91b5081a22740154013838a099c798802b06524eda005c049002a18443058029001600fc02c8705005a004c3e985970f55004e02480150052002c01f802d00b21c14710860b0c22184c10f803300260f840fd81ff278245942cb8bc9004a0b7c21687a7014e4f1c41c802f00fa21dc5568250802700cc00a800b00b23884117860b0c26012401c8035002615e45e4803d0a1e0d141d6403d802a002c02c8e210c16184c308802905ca15e401293c705be0b74024803f005a08bc10f803d17ca01840e087d5068a15cc06a403d802a15e4005803f00b21c14710860b0c22184c24a83270cb6198c1ae922b03822f9201cc4c9006b012400a8029001600fc01680591c4201c2019c049002a00a4005803f005a016471081c507b600ac26485830e7e173402d402d838a093c262835b029e00ac1ea400b802a00a430586110c260124003802321ce3f6c8a58cef029e4bbc0448281098a069409091730dfe143c01690eb001602ca016c0150052182c003914b0c2202240d2812122e6184c67782810092008c26290e71fb6053c97786ff0a1e0e5405d943b032200341e69361004a00e473a4029802a182c30886130052)) (q (ReplayFast.packedGroup 2 0x18343038007038a00fc02c821504320dfc357925702f200ac8618945038614b424e4015801e0004005801b001a2134186840f0036003c000800b109a00341868413000e34a400980030e4e00641ef83bd002a0b94177853316521b0400e870928764a0c026808b009500760078001001621340068d550366) (q (ReplayFast.packedGroup 1 0x4c00a92bd015e001c006803f00b21ffc5e440078026005495e8001001e002c0e28007109a005c004833b036606fc6564015801e000c000800b002a) (ReplayFast.packedGroup 0 0xa00440008003001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30333 : (runProg 6 (evenMask 217) (s30333,get4 s30333 0) p30333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H4 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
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
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [22, 25] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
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
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h30 h32 h46 h64 h78 h91 h96 h109 h112 h114 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u114 Z2974 114) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u112 Z3296 112) 124) 128)
  have u126 := (R u128 (R u124 (R u112 Z3302 112) 124) 128)
  have u120 := (R u128 (R u124 (R u112 Z3307 112) 124) 128)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s30333 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z740,(R (R Z4845 u78 78) u120 120),Z740,Z740⟩,⟨Z1570,(R (R Z5752 u126 126) u127 127),Z1570,Z1570⟩,⟨(R u112 Z2485 112),(R Z7228 u30 30),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u1 Z176 1),(R Z3977 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u4 Z973 4),(R Z5013 u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1827 4),Z6713,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2744 117),(R Z7447 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4307 u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1135,Z5225,Z1135,Z1135⟩,⟨Z2013,(R Z6845 u30 30),Z2013,Z2013⟩,⟨(R u57 Z3015 57),(R Z7738 u30 30),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4739 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1328,(R (R Z5472 u91 91) u127 127),Z1328,Z1328⟩,⟨Z2224,Z7038,Z2224,Z2224⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3754,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z760,(R (R Z4872 u78 78) u120 120),Z760,Z760⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R Z5812 u120 120) u126 126),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u114 Z2602 114),Z7269,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨Z249,(R Z4015 u78 78),Z249,Z249⟩,⟨(R u68 Z1012 68),(R Z5065 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1863 68),Z6740,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2806,Z7476,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z431 65),(R Z4414 u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1172,(R Z5287 u109 109),Z1172,Z1172⟩,⟨Z2046,Z6906,Z2046,Z2046⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7805,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z639,(R (R Z4760 u78 78) u109 109),Z639,Z639⟩,⟨(R u32 Z1395 32),Z5532,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R Z2263 u48 48) u60 60),(R Z7072 u30 30),(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,Z3505⟩⟩,⟨⟨⟨Z88,Z3826,Z88,Z88⟩,⟨(R Z859 u113 113),(R Z4913 u109 109),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1743,Z6036,Z1743,Z1743⟩,⟨Z2659,Z7329,Z2659,Z2659⟩⟩,⟨⟨Z304,(R Z4113 u126 126),Z304,Z304⟩,⟨(R u117 Z1062 117),Z5129,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u46 Z1939 46),Z6768,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2878,(R Z7594 u30 30),Z2878,Z2878⟩⟩,⟨⟨Z493,(R Z4557 u109 109),Z493,Z493⟩,⟨(R u32 Z1200 32),(R Z5355 u109 109),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2119 121),Z6929,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3337⟩,⟨⟨(R u46 Z670 46),(R Z4787 u78 78),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1476,(R (R Z5582 u120 120) u126 126),Z1476,Z1476⟩,⟨(R u124 (R u112 Z2285 112) 124),(R Z7128 u30 30),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,Z3581⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3874,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z917,(R (R Z4958 u91 91) u109 109),Z917,Z917⟩,⟨Z1793,(R Z6312 u30 30),Z1793,Z1793⟩,⟨(R u53 Z2721 53),(R Z7401 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4191,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1114,(R (R Z5170 u109 109) u126 126),Z1114,Z1114⟩,⟨Z1981,Z6790,Z1981,Z1981⟩,⟨(R u121 Z2935 121),Z7657,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4644 u109 109) u126 126),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u121 Z1279 121),(R Z5408 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6983,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3386⟩,⟨⟨Z719,(R (R (R Z4811 u78 78) u91 91) u126 126),Z719,Z719⟩,⟨Z1553,(R (R Z5703 u120 120) u126 126),Z1553,Z1553⟩,⟨Z2412,Z7179,Z2412,Z2412⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3722,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z745,(R Z4850 u78 78),Z745,Z745⟩,⟨Z1593,(R (R Z5764 u109 109) u120 120),Z1593,Z1593⟩,⟨(R u112 Z2489 112),Z7239,(R u112 Z2489 112),(R u112 Z2489 112)⟩⟩,⟨⟨(R u65 Z206 65),(R Z3984 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u4 Z982 4),(R Z5025 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1834 4),Z6719,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2751 117),Z7453,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z387,(R Z4321 u91 91),Z387,Z387⟩,⟨Z1153,(R Z5250 u109 109),Z1153,Z1153⟩,⟨Z2022,Z6860,Z2022,Z2022⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7745 u30 30),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4743 u78 78) u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1338 u122 122),(R (R Z5479 u91 91) u126 126),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2230,Z7048,Z2230,Z2230⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z770 32),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u65 Z1689 65),(R (R Z5830 u109 109) u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7290,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩⟩,⟨⟨Z264,(R Z4029 u78 78),Z264,Z264⟩,⟨Z1018,(R Z5084 u120 120),Z1018,Z1018⟩,⟨(R u53 Z1879 53),Z6745,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2810 53),(R Z7522 u30 30),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z461,(R Z4484 u109 109),Z461,Z461⟩,⟨Z1177,(R Z5303 u120 120),Z1177,Z1177⟩,⟨Z2060,Z6911,Z2060,Z2060⟩,⟨(R (R Z3180 u30 30) u64 64),Z7825,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4767 u78 78) u127 127),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R Z1418 u60 60),Z5542,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R (R Z2267 u48 48) u60 60),Z7076,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3830,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z887 u50 50),(R Z4935 u126 126),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u114 Z1750 114),Z6092,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R Z2665 u113 113),(R Z7343 u30 30),(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨Z317,(R Z4130 u91 91),Z317,Z317⟩,⟨(R u117 Z1069 117),(R Z5137 u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1954,Z6774,Z1954,Z1954⟩,⟨(R Z2884 u64 64),Z7634,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z514,(R Z4586 u127 127),Z514,Z514⟩,⟨(R Z1229 u96 96),(R Z5369 u120 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2136,(R Z6936 u30 30),Z2136,Z2136⟩,Z3352⟩,⟨⟨Z707,(R (R Z4791 u78 78) u109 109),Z707,Z707⟩,⟨Z1485,(R Z5664 u109 109),Z1485,Z1485⟩,⟨Z2321,(R Z7134 u30 30),Z2321,Z2321⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3879,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z940,Z4969,Z940,Z940⟩,⟨Z1802,Z6340,Z1802,Z1802⟩,⟨(R u53 Z2726 53),Z7414,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4224 u109 109),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1118,(R (R Z5188 u120 120) u126 126),Z1118,Z1118⟩,⟨Z1992,Z6815,Z1992,Z1992⟩,⟨(R u121 Z2941 121),(R Z7688 u30 30),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4695 u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1302,(R Z5421 u91 91),Z1302,Z1302⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z6992 u30 30),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3417⟩,⟨⟨Z723,(R Z4816 u78 78),Z723,Z723⟩,⟨(R u32 Z1557 32),(R Z5716 u127 127),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2416,Z7186,Z2416,Z2416⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3729,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z749,(R (R Z4858 u78 78) u127 127),Z749,Z749⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5784 u120 120) u126 126),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u128 (R u112 Z2499 112) 128),(R Z7250 u30 30),(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z3992 u78 78) u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u4 Z989 4),(R (R Z5032 u109 109) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1848 68),Z6728,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2756 53),Z7458,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4361 u91 91) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1158,(R Z5266 u126 126),Z1158,Z1158⟩,⟨Z2026,Z6885,Z2026,Z2026⟩,⟨(R u124 Z3087 124),(R Z7760 u30 30),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z602,(R (R Z4750 u78 78) u127 127),Z602,Z602⟩,⟨Z1349,(R (R (R Z5486 u91 91) u109 109) u126 126),Z1349,Z1349⟩,⟨Z2235,Z7057,Z2235,Z2235⟩,Z3489⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3794,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u112 Z793 112),(R (R Z4896 u78 78) u126 126),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R u65 Z1703 65),(R (R (R Z5837 u109 109) u126 126) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,Z7296,Z2634,Z2634⟩⟩,⟨⟨Z277,(R (R Z4041 u78 78) u126 126),Z277,Z277⟩,⟨(R u53 Z1032 53),(R (R Z5100 u91 91) u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1907 117),(R Z6754 u30 30),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2820 53),Z7567,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z470,(R Z4509 u127 127),Z470,Z470⟩,⟨Z1181,(R Z5318 u91 91),Z1181,Z1181⟩,⟨(R u112 Z2071 112),Z6917,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3235 u64 64)⟩,⟨⟨Z654,(R Z4774 u78 78),Z654,Z654⟩,⟨Z1447,(R Z5551 u109 109),Z1447,Z1447⟩,⟨(R u112 Z2273 112),Z7107,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3539⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3837,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z895,Z4942,Z895,Z895⟩,⟨Z1765,(R Z6196 u30 30),Z1765,Z1765⟩,⟨(R (R Z2690 u50 50) u60 60),(R Z7359 u30 30),(R (R Z2690 u50 50) u60 60),(R (R Z2690 u50 50) u60 60)⟩⟩,⟨⟨Z327,Z4150,Z327,Z327⟩,⟨(R Z1098 u30 30),(R Z5149 u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1966,Z6781,Z1966,Z1966⟩,⟨(R u57 Z2917 57),(R Z7644 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z520,(R Z4613 u126 126),Z520,Z520⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5382 u109 109),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u46 Z2149 46),Z6941,(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3359⟩,⟨⟨Z711,(R (R Z4799 u78 78) u91 91),Z711,Z711⟩,⟨Z1497,(R Z5676 u120 120),Z1497,Z1497⟩,⟨(R u46 Z2356 46),Z7140,(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3883,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z950,(R Z4994 u109 109),Z950,Z950⟩,⟨Z1813,(R Z6455 u30 30),Z1813,Z1813⟩,⟨(R u53 Z2734 53),Z7425,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4251 u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1123,(R Z5208 u91 91),Z1123,Z1123⟩,⟨Z2002,Z6822,Z2002,Z2002⟩,⟨(R u57 Z2953 57),Z7712,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4716 u120 120) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1313 u30 30),(R Z5445 u91 91),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2198,Z7003,Z2198,Z2198⟩,Z3424⟩,⟨⟨Z732,(R (R Z4822 u78 78) u120 120),Z732,Z732⟩,⟨(R u32 Z1561 32),(R Z5724 u127 127),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2420,Z7193,Z2420,Z2420⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3737,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z755,(R (R Z4864 u78 78) u120 120),Z755,Z755⟩,⟨(R u32 Z1614 32),(R (R Z5794 u109 109) u126 126),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7259,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z225,(R Z4008 u78 78),Z225,Z225⟩,⟨(R u68 Z1004 68),(R (R Z5052 u120 120) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1857 68),Z6736,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2763 53),Z7468,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4367 u91 91) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1164,(R Z5277 u109 109),Z1164,Z1164⟩,⟨Z2030,Z6901,Z2030,Z2030⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7779,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨Z618,(R Z4756 u78 78),Z618,Z618⟩,⟨Z1364,(R (R (R Z5508 u91 91) u126 126) u127 127),Z1364,Z1364⟩,⟨Z2239,Z7065,Z2239,Z2239⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3801,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u65 Z845 65),(R (R (R Z4903 u78 78) u126 126) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1734,(R (R (R Z5871 u120 120) u126 126) u127 127),Z1734,Z1734⟩,⟨Z2647,Z7301,Z2647,Z2647⟩⟩,⟨⟨Z290,Z4067,Z290,Z290⟩,⟨(R u117 Z1053 117),(R Z5111 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u46 Z1926 46),Z6761,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u117 Z2845 117),Z7579,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4540 u120 120),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u32 Z1187 32),(R Z5332 u109 109),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u57 Z2089 57),Z6923,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3325⟩,⟨⟨(R u46 Z661 46),(R (R Z4782 u78 78) u126 126),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R Z1471 u30 30),(R (R Z5562 u109 109) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u124 Z2278 124),(R Z7118 u30 30),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3570⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3861,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u114 Z903 114),(R Z4951 u127 127),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1787,(R Z6256 u30 30),Z1787,Z1787⟩,⟨(R u124 Z2700 124),Z7389,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z332,(R Z4175 u120 120),Z332,Z332⟩,⟨Z1104,(R Z5163 u126 126),Z1104,Z1104⟩,⟨(R Z1974 u110 110),Z6785,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2922 57),(R Z7649 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4633 u109 109) u120 120),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u57 Z1248 57),(R Z5392 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2164,Z6973,Z2164,Z2164⟩,Z3380⟩,⟨⟨Z715,(R (R Z4804 u78 78) u91 91),Z715,Z715⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R Z5683 u109 109) u120 120),(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨(R u46 Z2366 46),Z7173,(R u46 Z2366 46),(R u46 Z2366 46)⟩,Z3617⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z3959 u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z967 u91 91),(R Z5004 u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1817,Z6481,Z1817,Z1817⟩,⟨(R u117 Z2739 117),Z7435,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4284 u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1127,(R Z5217 u91 91),Z1127,Z1127⟩,⟨Z2008,Z6836,Z2008,Z2008⟩,⟨(R u57 Z3011 57),(R Z7733 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4732 u126 126) u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1317,(R (R Z5456 u91 91) u109 109),Z1317,Z1317⟩,⟨Z2215,Z7019,Z2215,Z2215⟩,Z3430⟩,⟨⟨Z736,(R Z4839 u78 78),Z736,Z736⟩,⟨Z1565,(R Z5743 u120 120),Z1565,Z1565⟩,⟨(R u112 Z2434 112),Z7199,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3696,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z742,(R (R Z4847 u78 78) u126 126),Z742,Z742⟩,⟨Z1571,(R Z5753 u109 109),Z1571,Z1571⟩,⟨(R u128 (R u112 Z2486 112) 128),Z7229,(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩⟩,⟨⟨(R u1 Z180 1),(R Z3979 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u4 Z976 4),(R Z5019 u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1828 4),Z6715,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2745 117),(R Z7448 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4308 u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1137,(R Z5231 u120 120),Z1137,Z1137⟩,⟨Z2016,(R Z6846 u30 30),Z2016,Z2016⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7739 u30 30),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4740 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1331,(R (R Z5473 u91 91) u109 109),Z1331,Z1331⟩,⟨Z2225,Z7042,Z2225,Z2225⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z761 32),(R (R Z4874 u78 78) u126 126),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z5813 u120 120) u127 127),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u114 Z2605 114),Z7275,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨Z250,(R Z4016 u78 78),Z250,Z250⟩,⟨(R u68 Z1013 68),(R Z5071 u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1864 68),Z6741,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2807 53),Z7480,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z436,(R Z4419 u127 127),Z436,Z436⟩,⟨Z1174,(R (R Z5288 u109 109) u120 120),Z1174,Z1174⟩,⟨(R Z2052 u48 48),(R Z6907 u30 30),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7809,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4763 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 Z1399 32),(R Z5534 u109 109),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2264 u48 48),Z7073,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3506⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3827,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z864,(R Z4919 u126 126),Z864,Z864⟩,⟨(R u114 Z1744 114),Z6040,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R Z2660 u113 113),(R Z7333 u30 30),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨Z306,(R Z4115 u126 126),Z306,Z306⟩,⟨(R u117 Z1064 117),(R Z5130 u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u46 Z1942 46),(R Z6769 u30 30),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R Z2880 u64 64),Z7602,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z503,(R Z4560 u109 109),Z503,Z503⟩,⟨(R u32 Z1202 32),(R Z5361 u126 126),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2123 121),Z6930,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3339⟩,⟨⟨(R Z673 u30 30),(R Z4788 u78 78),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1479,(R (R Z5586 u126 126) u127 127),Z1479,Z1479⟩,⟨(R u124 (R u112 Z2287 112) 124),(R Z7129 u30 30),(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,Z3582⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3875,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z926,(R Z4961 u91 91),Z926,Z926⟩,⟨Z1796,Z6316,Z1796,Z1796⟩,⟨(R u53 Z2722 53),Z7402,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4195 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1115,(R (R Z5171 u109 109) u127 127),Z1115,Z1115⟩,⟨Z1982,Z6791,Z1982,Z1982⟩,⟨(R u121 Z2937 121),Z7661,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z546,(R (R Z4645 u109 109) u127 127),Z546,Z546⟩,⟨(R u121 Z1280 121),(R Z5410 u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6985,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3412⟩,⟨⟨Z720,(R (R (R Z4812 u78 78) u91 91) u127 127),Z720,Z720⟩,⟨(R u32 Z1554 32),(R (R Z5707 u126 126) u127 127),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2413,Z7181,Z2413,Z2413⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3725,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z746,(R (R Z4851 u78 78) u109 109),Z746,Z746⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5766 u109 109) u126 126),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u128 (R u112 Z2490 112) 128),Z7243,(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩⟩,⟨⟨(R u65 Z207 65),(R Z3985 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u4 Z984 4),(R Z5027 u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1836 4),(R Z6721 u30 30),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7454,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4330 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1154,(R Z5254 u120 120),Z1154,Z1154⟩,⟨Z2023,Z6871,Z2023,Z2023⟩,⟨(R u128 (R u124 Z3084 124) 128),(R Z7749 u30 30),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4746 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1339 u122 122),(R (R Z5480 u91 91) u127 127),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2232,Z7050,Z2232,Z2232⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3786,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z772 32),(R (R (R Z4881 u78 78) u109 109) u126 126),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u65 Z1694 65),(R (R Z5831 u109 109) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),Z7293,(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩⟩,⟨⟨Z270,(R (R Z4033 u78 78) u120 120),Z270,Z270⟩,⟨Z1023,(R Z5086 u126 126),Z1023,Z1023⟩,⟨(R u53 Z1885 53),Z6746,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2817 53),(R Z7528 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z462,(R Z4498 u120 120),Z462,Z462⟩,⟨Z1178,(R Z5305 u126 126),Z1178,Z1178⟩,⟨(R u112 Z2061 112),Z6912,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3232 u64 64),Z7834,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4768 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u124 Z1435 124),(R Z5543 u109 109),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2268 u48 48) u60 60),Z7077,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,Z3534⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3832,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z888 u50 50),(R Z4937 u91 91),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u114 Z1752 114),Z6108,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2666,Z7350,Z2666,Z2666⟩⟩,⟨⟨Z321,Z4141,Z321,Z321⟩,⟨Z1076,(R Z5140 u109 109),Z1076,Z1076⟩,⟨Z1957,Z6776,Z1957,Z1957⟩,⟨(R Z2885 u64 64),Z7640,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z515,(R Z4589 u109 109),Z515,Z515⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5371 u126 126),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u46 Z2143 46),Z6937,(R u46 Z2143 46),(R u46 Z2143 46)⟩,Z3353⟩,⟨⟨Z708,(R (R Z4795 u78 78) u120 120),Z708,Z708⟩,⟨Z1487,(R Z5670 u126 126),Z1487,Z1487⟩,⟨(R u46 Z2353 46),(R Z7135 u30 30),(R u46 Z2353 46),(R u46 Z2353 46)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3880,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z941,(R Z4977 u126 126),Z941,Z941⟩,⟨Z1803,Z6368,Z1803,Z1803⟩,⟨(R u53 Z2728 53),Z7420,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4239 u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1119,(R (R Z5192 u126 126) u127 127),Z1119,Z1119⟩,⟨Z1995,(R Z6819 u30 30),Z1995,Z1995⟩,⟨(R u121 Z2944 121),(R Z7691 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4701 u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1310 u30 30),(R (R Z5423 u91 91) u109 109),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2189,(R Z6995 u30 30),Z2189,Z2189⟩,Z3418⟩,⟨⟨Z724,(R Z4817 u78 78),Z724,Z724⟩,⟨(R u32 Z1558 32),(R Z5717 u109 109),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2417,Z7190,Z2417,Z2417⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3732,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z751,(R Z4859 u78 78),Z751,Z751⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R Z5788 u126 126) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨(R u128 (R u112 Z2500 112) 128),(R Z7251 u30 30),(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩⟩,⟨⟨(R u65 Z214 65),(R Z3996 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u4 Z990 4),(R (R Z5034 u109 109) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1851 68),Z6731,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2757 53),Z7459,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4362 u91 91) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1160,(R Z5269 u109 109),Z1160,Z1160⟩,⟨Z2027,Z6886,Z2027,Z2027⟩,⟨(R u124 Z3088 124),(R Z7766 u30 30),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z603,(R Z4752 u78 78),Z603,Z603⟩,⟨Z1355,(R (R (R Z5487 u91 91) u109 109) u127 127),Z1355,Z1355⟩,⟨Z2236,(R Z7058 u30 30),Z2236,Z2236⟩,Z3491⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3795,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R Z4897 u78 78) u127 127),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R Z1706 u113 113),(R (R Z5864 u120 120) u126 126),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2635,(R Z7297 u30 30),Z2635,Z2635⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4043 u78 78) u126 126),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u53 Z1033 53),Z5103,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 Z1909 117),Z6755,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2821 53),(R Z7568 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z476,(R Z4521 u109 109),Z476,Z476⟩,⟨Z1182,(R (R Z5319 u91 91) u109 109),Z1182,Z1182⟩,⟨(R Z2079 u120 120),Z6920,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3237⟩,⟨⟨(R u46 Z656 46),(R Z4775 u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1464,(R Z5555 u120 120),Z1464,Z1464⟩,⟨(R u124 (R u112 Z2274 112) 124),(R Z7108 u30 30),(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3840,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u114 Z897 114),Z4943,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1770,Z6200,Z1770,Z1770⟩,⟨(R (R Z2692 u50 50) u60 60),Z7365,(R (R Z2692 u50 50) u60 60),(R (R Z2692 u50 50) u60 60)⟩⟩,⟨⟨Z328,(R Z4160 u109 109),Z328,Z328⟩,⟨Z1099,(R Z5156 u127 127),Z1099,Z1099⟩,⟨Z1969,Z6782,Z1969,Z1969⟩,⟨(R u57 Z2918 57),(R Z7645 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z523,(R Z4616 u126 126),Z523,Z523⟩,⟨Z1235,(R Z5386 u120 120),Z1235,Z1235⟩,⟨Z2151,Z6943,Z2151,Z2151⟩,Z3373⟩,⟨⟨Z712,(R (R Z4801 u78 78) u91 91),Z712,Z712⟩,⟨Z1498,(R Z5678 u126 126),Z1498,Z1498⟩,⟨(R u46 Z2357 46),Z7142,(R u46 Z2357 46),(R u46 Z2357 46)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3884,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z956,(R Z5000 u126 126),Z956,Z956⟩,⟨Z1814,(R Z6456 u30 30),Z1814,Z1814⟩,⟨(R u53 Z2735 53),Z7428,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4255 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1124,(R Z5212 u91 91),Z1124,Z1124⟩,⟨Z2003,Z6823,Z2003,Z2003⟩,⟨(R u57 Z2956 57),Z7715,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4719 u120 120) u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1314 u30 30),(R (R Z5446 u91 91) u109 109),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2207,Z7004,Z2207,Z2207⟩,Z3425⟩,⟨⟨Z733,(R (R Z4824 u78 78) u126 126),Z733,Z733⟩,⟨(R u32 Z1562 32),(R (R Z5728 u109 109) u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2421,Z7195,Z2421,Z2421⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z756,(R (R Z4866 u78 78) u126 126),Z756,Z756⟩,⟨(R u32 Z1623 32),(R (R Z5795 u109 109) u127 127),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7260,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z228,(R Z4009 u78 78),Z228,Z228⟩,⟨(R u68 Z1006 68),(R (R Z5053 u120 120) u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1859 68),Z6737,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7469,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4391 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1165,(R Z5281 u120 120),Z1165,Z1165⟩,⟨Z2033,Z6902,Z2033,Z2033⟩,⟨(R u124 Z3098 124),Z7784,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z619,(R Z4757 u78 78),Z619,Z619⟩,⟨Z1366,Z5523,Z1366,Z1366⟩,⟨Z2240,Z7066,Z2240,Z2240⟩,Z3500⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3803,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u65 Z849 65),Z4907,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1735 u50 50),Z5968,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2648,Z7302,Z2648,Z2648⟩⟩,⟨⟨Z301,(R Z4091 u109 109),Z301,Z301⟩,⟨(R u117 Z1056 117),(R Z5113 u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1928,Z6764,Z1928,Z1928⟩,⟨(R u117 Z2848 117),Z7585,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z490,(R Z4545 u126 126),Z490,Z490⟩,⟨(R u32 Z1190 32),(R Z5336 u120 120),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u57 Z2095 57),Z6925,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3331⟩,⟨⟨Z663,(R (R Z4783 u78 78) u127 127),Z663,Z663⟩,⟨Z1473,(R (R Z5564 u109 109) u126 126),Z1473,Z1473⟩,⟨(R u124 (R u112 Z2280 112) 124),Z7119,(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,Z3572⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3866,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u114 Z905 114),(R Z4952 u91 91),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨Z1788,Z6260,Z1788,Z1788⟩,⟨(R u124 Z2701 124),Z7395,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z333,(R Z4181 u126 126),Z333,Z333⟩,⟨Z1108,(R Z5164 u127 127),Z1108,Z1108⟩,⟨(R Z1975 u110 110),Z6786,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2927 57),(R Z7650 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z541,(R (R Z4634 u109 109) u120 120),Z541,Z541⟩,⟨(R u121 Z1268 121),(R (R Z5393 u109 109) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2166,Z6976,Z2166,Z2166⟩,Z3382⟩,⟨⟨Z716,(R (R (R Z4805 u78 78) u91 91) u109 109),Z716,Z716⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R Z5685 u109 109) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,⟨(R u46 Z2367 46),Z7176,(R u46 Z2367 46),(R u46 Z2367 46)⟩,Z3619⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z3973 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z968 u91 91),(R Z5010 u126 126),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1818,Z6484,Z1818,Z1818⟩,⟨(R u117 Z2740 117),Z7439,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4298 u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1128,(R (R Z5218 u91 91) u120 120),Z1128,Z1128⟩,⟨Z2009,(R Z6839 u30 30),Z2009,Z2009⟩,⟨(R u57 Z3012 57),(R Z7734 u30 30),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4733 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1320,(R (R Z5462 u91 91) u126 126),Z1320,Z1320⟩,⟨Z2217,Z7024,Z2217,Z2217⟩,Z3445⟩,⟨⟨Z737,(R Z4840 u78 78),Z737,Z737⟩,⟨Z1566,(R Z5746 u127 127),Z1566,Z1566⟩,⟨(R u112 Z2436 112),Z7200,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3710,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z743,(R (R Z4848 u78 78) u127 127),Z743,Z743⟩,⟨Z1572,(R Z5759 u126 126),Z1572,Z1572⟩,⟨(R u112 Z2487 112),Z7235,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u1 Z186 1),(R Z3980 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u4 Z978 4),(R Z5020 u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1831 4),Z6716,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2749 117),(R Z7450 u30 30),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4311 u127 127),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1150,(R Z5233 u126 126),Z1150,Z1150⟩,⟨Z2018,Z6851,Z2018,Z2018⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7741 u30 30),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4741 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1336 u122 122),(R Z5476 u91 91),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2226,(R Z7043 u30 30),Z2226,Z2226⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3757,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z764 32),(R (R Z4875 u78 78) u127 127),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z5816 u126 126) u127 127),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),Z7280,(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩⟩,⟨⟨Z251,(R (R Z4017 u78 78) u109 109),Z251,Z251⟩,⟨(R u68 Z1015 68),Z5076,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1871,Z6742,Z1871,Z1871⟩,⟨(R u53 Z2808 53),Z7486,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z440,(R Z4481 u109 109),Z440,Z440⟩,⟨Z1175,(R (R Z5290 u109 109) u126 126),Z1175,Z1175⟩,⟨(R Z2056 u48 48),Z6908,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7821,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4764 u78 78) u120 120),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 Z1400 32),(R Z5538 u120 120),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R Z2265 u48 48) u60 60),Z7074,(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3828,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z875,(R Z4920 u127 127),Z875,Z875⟩,⟨(R u114 Z1746 114),Z6044,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R Z2661 u113 113),Z7334,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨Z315,(R Z4116 u126 126),Z315,Z315⟩,⟨(R u117 Z1065 117),(R Z5134 u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1947,Z6770,Z1947,Z1947⟩,⟨(R Z2881 u64 64),Z7615,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z505,(R Z4574 u120 120),Z505,Z505⟩,⟨Z1209,Z5363,Z1209,Z1209⟩,⟨(R u121 Z2125 121),Z6934,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3341⟩,⟨⟨Z705,(R Z4789 u78 78),Z705,Z705⟩,⟨Z1481,(R Z5655 u109 109),Z1481,Z1481⟩,⟨(R u46 Z2299 46),(R Z7131 u30 30),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3876,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z935,(R (R Z4964 u91 91) u126 126),Z935,Z935⟩,⟨Z1797,Z6324,Z1797,Z1797⟩,⟨(R u53 Z2724 53),Z7403,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4199,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1116,(R Z5183 u120 120),Z1116,Z1116⟩,⟨Z1984,Z6806,Z1984,Z1984⟩,⟨(R u121 Z2938 121),Z7670,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4647 u109 109) u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1282 u91 91),(R (R Z5413 u120 120) u126 126),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2186 u122 122),Z6986,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3413⟩,⟨⟨Z721,(R Z4814 u78 78),Z721,Z721⟩,⟨(R u32 Z1555 32),(R Z5709 u109 109),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2414,Z7182,Z2414,Z2414⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3726,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z747,(R (R Z4855 u78 78) u120 120),Z747,Z747⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R Z5767 u109 109) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨(R u128 (R u112 Z2497 112) 128),Z7245,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩⟩,⟨⟨(R u65 Z208 65),(R Z3988 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u4 Z986 4),(R Z5028 u127 127),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1837 4),Z6722,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2753,Z7455,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4338 u91 91) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1155,(R Z5256 u126 126),Z1155,Z1155⟩,⟨Z2024,Z6875,Z2024,Z2024⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z7751 u30 30),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z595,(R (R Z4747 u78 78) u120 120),Z595,Z595⟩,⟨(R Z1340 u122 122),(R (R Z5483 u91 91) u109 109),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2233,Z7053,Z2233,Z2233⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3787,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z780 u48 48),(R (R (R Z4882 u78 78) u109 109) u127 127),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u65 Z1698 65),(R (R (R Z5833 u109 109) u120 120) u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z7294,Z2613,Z2613⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4035 u78 78) u120 120),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u53 Z1027 53),(R Z5090 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1900 117),Z6748,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2818 53),Z7536,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z464,(R Z4499 u120 120),Z464,Z464⟩,⟨Z1179,(R (R Z5308 u120 120) u126 126),Z1179,Z1179⟩,⟨(R u112 Z2065 112),Z6914,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3233 u64 64),Z7840,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4769 u78 78) u91 91),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u124 Z1436 124),(R Z5549 u126 126),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u112 Z2269 112),Z7079,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3536⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3833,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z890 u50 50),Z4938,(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u114 Z1755 114),Z6172,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2672,(R Z7353 u30 30),Z2672,Z2672⟩⟩,⟨⟨Z322,Z4142,Z322,Z322⟩,⟨Z1088,(R Z5144 u120 120),Z1088,Z1088⟩,⟨Z1962,Z6779,Z1962,Z1962⟩,⟨(R u57 Z2914 57),Z7641,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z517,(R Z4592 u109 109),Z517,Z517⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5374 u109 109),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u46 Z2147 46),Z6939,(R u46 Z2147 46),(R u46 Z2147 46)⟩,Z3355⟩,⟨⟨Z709,(R (R Z4797 u78 78) u126 126),Z709,Z709⟩,⟨Z1495,(R Z5671 u127 127),Z1495,Z1495⟩,⟨(R u46 Z2354 46),Z7137,(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3881,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z942,(R Z4978 u127 127),Z942,Z942⟩,⟨Z1805,Z6440,Z1805,Z1805⟩,⟨(R u53 Z2729 53),Z7423,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4245 u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1121,(R Z5200 u109 109),Z1121,Z1121⟩,⟨Z1998,Z6820,Z1998,Z1998⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u122 122),(R Z7694 u30 30),(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4713 u120 120) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1311 u30 30),(R (R Z5429 u91 91) u126 126),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2194,(R Z6998 u30 30),Z2194,Z2194⟩,Z3420⟩,⟨⟨Z725,(R (R Z4818 u78 78) u109 109),Z725,Z725⟩,⟨(R u32 Z1559 32),(R Z5721 u120 120),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2418,Z7191,Z2418,Z2418⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z753,(R (R Z4860 u78 78) u109 109),Z753,Z753⟩,⟨(R u32 Z1611 32),(R Z5791 u109 109),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u112 (R Z2502 u110 110) 112),(R Z7252 u30 30),(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4001 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u68 Z999 68),(R (R Z5035 u109 109) u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1853 68),Z6732,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2761 53),Z7462,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4363 u91 91) u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1161,(R Z5275 u126 126),Z1161,Z1161⟩,⟨Z2028,Z6892,Z2028,Z2028⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7771,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z609,(R (R Z4753 u78 78) u91 91),Z609,Z609⟩,⟨Z1358,(R (R Z5501 u91 91) u126 126),Z1358,Z1358⟩,⟨Z2237,Z7059,Z2237,Z2237⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3797,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u1 Z814 1),(R (R (R Z4899 u78 78) u120 120) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R (R Z5865 u120 120) u127 127),Z1712,Z1712⟩,⟨Z2639,Z7298,Z2639,Z2639⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4044 u78 78) u126 126),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u53 Z1038 53),Z5105,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1913 117),Z6758,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2822 53),Z7575,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z482,(R Z4524 u109 109),Z482,Z482⟩,⟨(R u32 Z1184 32),(R (R Z5325 u91 91) u126 126),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2083,Z6921,Z2083,Z2083⟩,Z3319⟩,⟨⟨Z657,(R (R Z4776 u78 78) u109 109),Z657,Z657⟩,⟨(R Z1469 u30 30),(R Z5557 u126 126),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u112 Z2275 112),Z7109,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3841,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u114 Z899 114),(R Z4944 u109 109),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1777,Z6224,Z1777,Z1777⟩,⟨(R u124 (R u114 Z2694 114) 124),Z7367,(R u124 (R u114 Z2694 114) 124),(R u124 (R u114 Z2694 114) 124)⟩⟩,⟨⟨Z329,Z4171,Z329,Z329⟩,⟨(R Z1100 u30 30),(R Z5157 u109 109),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1971 u110 110),(R Z6783 u30 30),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2920 57),(R Z7646 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z526,(R Z4617 u127 127),Z526,Z526⟩,⟨(R u57 Z1239 57),(R Z5388 u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2154 46),Z6944,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3375⟩,⟨⟨Z713,(R (R Z4802 u78 78) u91 91),Z713,Z713⟩,⟨Z1499,(R Z5679 u127 127),Z1499,Z1499⟩,⟨(R u46 Z2358 46),Z7160,(R u46 Z2358 46),(R u46 Z2358 46)⟩,Z3614⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3885,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z964 u91 91),(R Z5001 u127 127),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1815,Z6457,Z1815,Z1815⟩,⟨(R u53 Z2736 53),Z7431,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4259,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1125,(R Z5213 u91 91),Z1125,Z1125⟩,⟨Z2004,Z6826,Z2004,Z2004⟩,⟨Z2999,Z7720,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4729 u126 126) u127 127),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1315,(R (R Z5452 u91 91) u126 126),Z1315,Z1315⟩,⟨Z2210,Z7006,Z2210,Z2210⟩,Z3427⟩,⟨⟨Z734,(R (R Z4825 u78 78) u127 127),Z734,Z734⟩,⟨(R u32 Z1563 32),(R (R Z5730 u109 109) u126 126),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R Z2423 u48 48),Z7196,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z757,(R (R Z4867 u78 78) u127 127),Z757,Z757⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5807 u120 120),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u114 Z2598 114),Z7262,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨Z242,(R Z4012 u78 78),Z242,Z242⟩,⟨(R u68 Z1008 68),(R (R Z5056 u126 126) u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1860 68),(R Z6738 u30 30),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7471,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4407 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1167,(R Z5283 u126 126),Z1167,Z1167⟩,⟨Z2036,Z6904,Z2036,Z2036⟩,⟨(R u124 (R Z3102 u122 122) 124),Z7788,(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨Z621,(R Z4758 u78 78),Z621,Z621⟩,⟨Z1367,(R Z5524 u109 109),Z1367,Z1367⟩,⟨Z2241,Z7070,Z2241,Z2241⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3806,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u65 Z851 65),Z4909,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1736 u50 50),Z5972,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2649,Z7304,Z2649,Z2649⟩⟩,⟨⟨Z302,(R Z4092 u109 109),Z302,Z302⟩,⟨(R u117 Z1058 117),Z5127,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u46 Z1935 46),Z6766,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R (R Z2857 u120 120) u127 127),Z7586,(R (R Z2857 u120 120) u127 127),(R (R Z2857 u120 120) u127 127)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4548 u126 126),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u32 Z1191 32),(R Z5339 u127 127),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 Z2112 121),Z6926,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3333⟩,⟨⟨(R u46 Z665 46),(R (R Z4784 u78 78) u91 91),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1474,(R (R Z5565 u109 109) u127 127),Z1474,Z1474⟩,⟨(R u112 Z2281 112),Z7123,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3575⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3868,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u114 Z908 114),(R Z4956 u91 91),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1789,Z6272,Z1789,Z1789⟩,⟨(R u124 (R u114 Z2706 114) 124),Z7399,(R u124 (R u114 Z2706 114) 124),(R u124 (R u114 Z2706 114) 124)⟩⟩,⟨⟨Z334,(R Z4182 u126 126),Z334,Z334⟩,⟨Z1110,(R Z5167 u109 109),Z1110,Z1110⟩,⟨(R Z1976 u110 110),Z6787,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2928 57),Z7654,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4636 u109 109) u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u121 Z1270 121),(R (R Z5395 u109 109) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2171,Z6979,Z2171,Z2171⟩,Z3384⟩,⟨⟨Z717,(R (R Z4808 u78 78) u91 91),Z717,Z717⟩,⟨(R (R Z1551 u78 78) u126 126),(R (R Z5686 u109 109) u127 127),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R u46 Z2368 46),Z7177,(R u46 Z2368 46),(R u46 Z2368 46)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z3975 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z969 u91 91),(R Z5011 u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1822 4),(R Z6536 u30 30),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2741 117),Z7441,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4305 u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1129,(R (R Z5220 u91 91) u126 126),Z1129,Z1129⟩,⟨Z2010,(R Z6842 u30 30),Z2010,Z2010⟩,⟨(R u57 Z3013 57),(R Z7735 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4735 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1325,(R (R Z5465 u91 91) u109 109),Z1325,Z1325⟩,⟨Z2220,Z7028,Z2220,Z2220⟩,Z3451⟩,⟨⟨Z738,(R (R Z4841 u78 78) u109 109),Z738,Z738⟩,⟨Z1568,(R (R Z5748 u120 120) u126 126),Z1568,Z1568⟩,⟨Z2445,Z7212,Z2445,Z2445⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3719,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z744,(R Z4849 u78 78),Z744,Z744⟩,⟨Z1573,(R Z5763 u109 109),Z1573,Z1573⟩,⟨(R u128 (R u112 Z2488 112) 128),(R Z7238 u30 30),(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩⟩,⟨⟨(R u65 Z202 65),(R Z3982 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u4 Z980 4),(R Z5021 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1833 4),Z6718,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2750 117),(R Z7451 u30 30),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z384,(R Z4315 u91 91),Z384,Z384⟩,⟨Z1151,(R Z5234 u127 127),Z1151,Z1151⟩,⟨Z2021,Z6853,Z2021,Z2021⟩,⟨(R u121 Z3039 121),(R Z7743 u30 30),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4742 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1337 u122 122),(R (R Z5477 u91 91) u120 120),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2228,Z7044,Z2228,Z2228⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z766 32),(R (R Z4878 u78 78) u109 109),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u1 Z1663 1),(R (R Z5828 u109 109) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),Z7284,(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩⟩,⟨⟨Z254,(R (R Z4020 u78 78) u109 109),Z254,Z254⟩,⟨(R u68 Z1016 68),(R Z5080 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1874 53),Z6743,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2809 53),(R Z7502 u30 30),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z459,(R Z4483 u109 109),Z459,Z459⟩,⟨Z1176,(R (R Z5291 u109 109) u127 127),Z1176,Z1176⟩,⟨(R u112 Z2058 112),Z6910,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7824,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4766 u78 78) u126 126),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 Z1405 32),(R Z5540 u126 126),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2266 u60 60),Z7075,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3528⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3829,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z885,(R Z4922 u91 91),Z885,Z885⟩,⟨Z1749,Z6068,Z1749,Z1749⟩,⟨(R Z2663 u113 113),Z7340,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨Z316,Z4126,Z316,Z316⟩,⟨(R u117 Z1067 117),(R Z5136 u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1951,Z6773,Z1951,Z1951⟩,⟨(R Z2883 u64 64),(R Z7633 u30 30),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z512,(R Z4581 u126 126),Z512,Z512⟩,⟨Z1211,(R Z5365 u109 109),Z1211,Z1211⟩,⟨(R Z2131 u109 109),Z6935,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3351⟩,⟨⟨Z706,(R Z4790 u78 78),Z706,Z706⟩,⟨Z1484,(R Z5661 u126 126),Z1484,Z1484⟩,⟨Z2310,(R Z7132 u30 30),Z2310,Z2310⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3877,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z938,(R (R Z4965 u91 91) u127 127),Z938,Z938⟩,⟨Z1799,Z6328,Z1799,Z1799⟩,⟨(R u53 Z2725 53),(R Z7413 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4212,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1117,(R Z5185 u126 126),Z1117,Z1117⟩,⟨Z1986,Z6809,Z1986,Z1986⟩,⟨(R u121 Z2940 121),Z7675,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4648 u109 109) u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1288,(R (R Z5417 u126 126) u127 127),Z1288,Z1288⟩,⟨(R (R Z2187 u110 110) u122 122),Z6989,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3415⟩,⟨⟨Z722,(R Z4815 u78 78),Z722,Z722⟩,⟨(R u32 Z1556 32),(R Z5715 u126 126),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2415,Z7185,Z2415,Z2415⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3727,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z748,(R (R Z4857 u78 78) u126 126),Z748,Z748⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),(R Z5782 u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨(R u112 Z2498 112),(R Z7248 u30 30),(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z3991 u78 78) u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u4 Z987 4),(R Z5031 u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1838 4),Z6725,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2755 53),Z7456,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4355 u91 91) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1157,(R Z5260 u109 109),Z1157,Z1157⟩,⟨Z2025,Z6884,Z2025,Z2025⟩,⟨(R u124 Z3086 124),(R Z7756 u30 30),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z599,(R (R Z4749 u78 78) u126 126),Z599,Z599⟩,⟨Z1347,(R (R (R Z5484 u91 91) u109 109) u120 120),Z1347,Z1347⟩,⟨Z2234,Z7056,Z2234,Z2234⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3789,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u112 Z791 112),(R (R Z4894 u78 78) u120 120),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u65 Z1700 65),(R (R (R Z5834 u109 109) u120 120) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,Z7295,Z2623,Z2623⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4036 u78 78) u120 120),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u53 Z1030 53),(R (R Z5094 u91 91) u109 109),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1903 117),Z6749,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2819 53),Z7558,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z466,(R Z4505 u126 126),Z466,Z466⟩,⟨Z1180,(R (R Z5312 u126 126) u127 127),Z1180,Z1180⟩,⟨(R u112 Z2067 112),Z6915,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3234 u64 64),Z7846,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z653,(R Z4772 u78 78),Z653,Z653⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5550 u127 127),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u124 Z2271 124),Z7080,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3538⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3835,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z891,Z4940,Z891,Z891⟩,⟨Z1760,Z6176,Z1760,Z1760⟩,⟨Z2673,(R Z7356 u30 30),Z2673,Z2673⟩⟩,⟨⟨Z323,Z4143,Z323,Z323⟩,⟨(R Z1097 u30 30),(R Z5146 u126 126),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1963,Z6780,Z1963,Z1963⟩,⟨(R u57 Z2916 57),(R Z7643 u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z518,(R Z4607 u120 120),Z518,Z518⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5380 u126 126),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u46 Z2148 46),Z6940,(R u46 Z2148 46),(R u46 Z2148 46)⟩,Z3357⟩,⟨⟨Z710,(R (R Z4798 u78 78) u127 127),Z710,Z710⟩,⟨Z1496,(R Z5672 u109 109),Z1496,Z1496⟩,⟨(R u46 Z2355 46),Z7139,(R u46 Z2355 46),(R u46 Z2355 46)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3882,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z947,Z4993,Z947,Z947⟩,⟨Z1808,(R Z6453 u30 30),Z1808,Z1808⟩,⟨(R u53 Z2732 53),(R Z7424 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4247 u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1122,(R Z5206 u126 126),Z1122,Z1122⟩,⟨Z2001,Z6821,Z2001,Z2001⟩,⟨(R u57 Z2952 57),Z7702,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4714 u120 120) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1312,(R (R Z5430 u91 91) u127 127),Z1312,Z1312⟩,⟨Z2196,Z7002,Z2196,Z2196⟩,Z3422⟩,⟨⟨Z728,(R Z4821 u78 78),Z728,Z728⟩,⟨(R u32 Z1560 32),(R Z5723 u126 126),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2419,(R Z7192 u30 30),Z2419,Z2419⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3735,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z754,(R Z4863 u78 78),Z754,Z754⟩,⟨(R u32 Z1612 32),(R (R Z5792 u109 109) u120 120),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7254 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4007 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u68 Z1002 68),(R Z5049 u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1854 68),Z6733,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2762 53),Z7463,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4364 u91 91) u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1163,(R Z5276 u127 127),Z1163,Z1163⟩,⟨Z2029,Z6898,Z2029,Z2029⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7776,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z615,(R Z4754 u78 78),Z615,Z615⟩,⟨Z1363,(R (R (R Z5504 u91 91) u120 120) u126 126),Z1363,Z1363⟩,⟨Z2238,Z7062,Z2238,Z2238⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3799,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u65 Z840 65),(R (R (R Z4900 u78 78) u120 120) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1723,(R (R Z5868 u126 126) u127 127),Z1723,Z1723⟩,⟨Z2645,Z7300,Z2645,Z2645⟩⟩,⟨⟨Z281,(R (R Z4048 u78 78) u127 127),Z281,Z281⟩,⟨(R u53 Z1043 53),(R Z5107 u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1924,Z6759,Z1924,Z1924⟩,⟨(R u117 Z2844 117),Z7576,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4539 u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1186,Z5330,Z1186,Z1186⟩,⟨(R u57 Z2086 57),(R Z6922 u30 30),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3321⟩,⟨⟨(R u46 Z659 46),(R (R Z4780 u78 78) u120 120),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1470 u30 30),(R Z5561 u109 109),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u124 Z2276 124),Z7115,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3568⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3854,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z901,(R Z4950 u126 126),Z901,Z901⟩,⟨Z1782,Z6236,Z1782,Z1782⟩,⟨(R u114 Z2696 114),Z7385,(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨Z330,(R Z4174 u120 120),Z330,Z330⟩,⟨(R Z1102 u30 30),(R Z5161 u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1972 u110 110),Z6784,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2921 57),(R Z7647 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z532,(R Z4629 u109 109),Z532,Z532⟩,⟨(R u57 Z1242 57),(R Z5389 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2160,(R Z6972 u30 30),Z2160,Z2160⟩,Z3376⟩,⟨⟨Z714,(R (R Z4803 u78 78) u91 91),Z714,Z714⟩,⟨Z1531,(R Z5682 u109 109),Z1531,Z1531⟩,⟨(R u46 Z2365 46),Z7164,(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3886,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z966,Z5003,Z966,Z966⟩,⟨Z1816,Z6459,Z1816,Z1816⟩,⟨(R u117 Z2737 117),(R Z7434 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4281 u109 109),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1126,(R (R Z5214 u91 91) u109 109),Z1126,Z1126⟩,⟨Z2007,(R Z6829 u30 30),Z2007,Z2007⟩,⟨(R u57 Z3010 57),Z7724,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4731 u126 126) u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1316,(R Z5455 u91 91),Z1316,Z1316⟩,⟨Z2212,Z7007,Z2212,Z2212⟩,Z3428⟩,⟨⟨Z735,(R Z4838 u78 78),Z735,Z735⟩,⟨Z1564,(R (R Z5731 u109 109) u127 127),Z1564,Z1564⟩,⟨(R u112 Z2432 112),Z7197,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z758,(R (R Z4868 u78 78) u109 109),Z758,Z758⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5809 u126 126),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u114 Z2599 114),Z7263,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨Z248,(R Z4013 u78 78),Z248,Z248⟩,⟨(R u68 Z1010 68),Z5061,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1862 68),Z6739,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2789 117),Z7474,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4413 u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1169,(R Z5284 u127 127),Z1169,Z1169⟩,⟨Z2040,Z6905,Z2040,Z2040⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7794,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z637,(R Z4759 u78 78),Z637,Z637⟩,⟨Z1394,(R Z5530 u126 126),Z1394,Z1394⟩,⟨Z2242,Z7071,Z2242,Z2242⟩,Z3503⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3823,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u65 Z854 65),Z4912,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1738 u50 50),Z5981,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2658,Z7305,Z2658,Z2658⟩⟩,⟨⟨Z303,(R Z4107 u120 120),Z303,Z303⟩,⟨(R u117 Z1059 117),Z5128,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1937,Z6767,Z1937,Z1937⟩,⟨Z2871,(R Z7588 u30 30),Z2871,Z2871⟩⟩,⟨⟨(R Z492 u78 78),(R Z4549 u127 127),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u32 Z1197 32),Z5354,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 Z2117 121),Z6927,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3335⟩,⟨⟨(R u46 Z667 46),(R Z4785 u78 78),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1475,(R Z5579 u126 126),Z1475,Z1475⟩,⟨(R u124 Z2284 124),Z7125,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3577⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3873,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z911,(R Z4957 u91 91),Z911,Z911⟩,⟨Z1790,Z6284,Z1790,Z1790⟩,⟨(R u124 (R u114 Z2707 114) 124),Z7400,(R u124 (R u114 Z2707 114) 124),(R u124 (R u114 Z2707 114) 124)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4187 u127 127),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1113,(R (R Z5168 u109 109) u120 120),Z1113,Z1113⟩,⟨Z1977,Z6788,Z1977,Z1977⟩,⟨(R u57 Z2929 57),Z7655,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4641 u109 109) u126 126),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u121 Z1271 121),(R (R Z5396 u109 109) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2177,(R Z6982 u30 30),Z2177,Z2177⟩,Z3385⟩,⟨⟨Z718,(R (R (R Z4809 u78 78) u91 91) u120 120),Z718,Z718⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),(R Z5700 u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩,⟨Z2401,(R Z7178 u30 30),Z2401,Z2401⟩,Z3632⟩⟩,⟨⟨⟨Z175,(R Z3976 u78 78),Z175,Z175⟩,⟨Z970,Z5012,Z970,Z970⟩,⟨(R u4 Z1825 4),Z6592,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2743 117),(R Z7444 u30 30),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4306 u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1134,(R (R Z5221 u91 91) u127 127),Z1134,Z1134⟩,⟨Z2012,(R Z6843 u30 30),Z2012,Z2012⟩,⟨(R u57 Z3014 57),(R Z7736 u30 30),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4736 u78 78) u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1326,(R (R Z5471 u91 91) u126 126),Z1326,Z1326⟩,⟨Z2223,Z7037,Z2223,Z2223⟩,Z3462⟩,⟨⟨Z739,(R Z4844 u78 78),Z739,Z739⟩,⟨Z1569,(R (R Z5749 u120 120) u127 127),Z1569,Z1569⟩,⟨(R (R Z2453 u109 109) u127 127),Z7224,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3690⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30333 ok30333)
