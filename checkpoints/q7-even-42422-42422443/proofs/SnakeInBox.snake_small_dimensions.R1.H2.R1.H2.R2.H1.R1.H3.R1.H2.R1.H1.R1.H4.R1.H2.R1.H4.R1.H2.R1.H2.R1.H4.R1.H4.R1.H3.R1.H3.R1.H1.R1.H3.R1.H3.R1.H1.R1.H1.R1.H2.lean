import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s40964 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178821) (lf 8191147080333092323342) (lf 155653)) (node (lf 11879653543) (lf 9060614234) (lf 11879653543) (lf 11879653543)) (node (lf 13893197963) (lf 138546787516446) (lf 13893197963) (lf 13893197963)) (node (lf 62129454227497) (lf 117655261102166) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1646745) (lf 3441009) (lf 7674674279463350894614) (lf 1646745)) (node (lf 91277957943850287122169870) (lf 94564040146972) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843434573) (lf 1026915280557473836) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718383) (lf 1022413881831981068) (lf 17114718383) (lf 17114718383))) (node (node (lf 1543675923) (lf 94567060045854) (lf 936857584882286662) (lf 1543675923)) (node (lf 16577257623) (lf 117654187327516) (lf 16577257623) (lf 16577257623)) (node (lf 135804116066455) (lf 9150503893848021368884) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315186392) (lf 1044959919260631078) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 52228882915351) (lf 1026919680013271092) (lf 7674701315354766327856) (lf 52228882915351)) (node (lf 4765294659) (lf 98962489376798) (lf 4765294659) (lf 4765294659)) (node (lf 69825364353055) (lf 136347495825472) (lf 69825364353055) (lf 69825364353055)) (node (lf 3178765) (lf 972865489838211084) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1138823) (lf 3440975) (lf 1153040261392826382) (lf 1138823)) (node (lf 11745452195) (lf 125353251962980) (lf 11745452195) (lf 11745452195)) (node (lf 114912724082829) (lf 9371729710346070769708) (lf 114912724082829) (lf 114912724082829)) (node (lf 892971) (lf 126450683084890) (lf 892971) (lf 892971))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 140748227035162) (lf 7453250302387237781643)) (node (lf 8781442908838841073806) (lf 1035923578652311580) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912656949392) (lf 918829986595995694) (lf 114912656949392) (lf 114912656949392)) (node (lf 974899) (lf 1022418280415428628) (lf 974899) (lf 974899))) (node (node (lf 12147925139) (lf 8926396446) (lf 140752253616220) (lf 12147925139)) (node (lf 16711622809) (lf 7516979228) (lf 16711622809) (lf 16711622809)) (node (lf 16711885015) (lf 8486529193584326639668) (lf 16711885015) (lf 16711885015)) (node (lf 141304224653501) (lf 1022420481854636088) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10805772432) (lf 136348368306240) (lf 8191327243009885143088) (lf 10805772432)) (node (lf 15369609413) (lf 139646432968734) (lf 15369609413) (lf 15369609413)) (node (lf 1585320401457315920) (lf 8486466156383682871372) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227927) (lf 8191147079233580695564) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1220741) (lf 3473755) (lf 999887088139354132) (lf 1220741)) (node (lf 90673421238059478307602444) (lf 138546787516421) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898132620) (lf 1135001672419377196) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 1117018059967332448) (lf 1941613) (lf 1941613))) (node (node (lf 918828891648401540) (lf 9059942428) (lf 972874287273410608) (lf 918828891648401540)) (node (lf 91882494582086001678942224) (lf 1144013269854748700) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14832836805) (lf 927837187193028654) (lf 14832836805) (lf 14832836805)) (node (lf 8523800679) (lf 124805308432410) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825410069) (lf 94567060471852) (lf 7674692301558441803812) (lf 3825410069)) (node (lf 68723839311925) (lf 1135043453861691420) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332555816989) (lf 112157702848576) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304358887647) (lf 990906273875329104) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 99517413531813) (lf 1135019265209892940) (lf 1153043563148984382) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 1117005965339246622) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1062977070778040516) (lf 8486529206778466173004) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3162407) (lf 1153043559793541132) (lf 3162407) (lf 3162407)))) (node (node (node (lf 204817) (lf 3457381) (lf 7674737328758622568468) (lf 204817)) (node (lf 6936768500368374268044) (lf 113254932398108) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405666967751) (lf 963864884297777196) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906480301) (lf 1135032458745348196) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473615) (lf 8926265372) (lf 990895282852692028) (lf 3288473615)) (node (lf 93091568025198314593222676) (lf 1026932871938015260) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511405016791359471638) (lf 9298194936729743179822) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 66527500640313) (lf 1022413883442593828) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10404098780955983101962) (lf 963865986695086126) (lf 8191210143922015158310) (lf 10404098780955983101962)) (node (lf 69823350956063) (lf 1144008871808172062) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690034719) (lf 136347495645248) (lf 53332690034719) (lf 53332690034719)) (node (lf 17249059064) (lf 140753059471464) (lf 17249059064) (lf 17249059064))) (node (node (lf 127005338427555) (lf 117656670437462) (lf 1153043563685855302) (lf 127005338427555)) (node (lf 15638012103) (lf 139646433181726) (lf 15638012103) (lf 15638012103)) (node (lf 135805324288199) (lf 113257214591054) (lf 135805324288199) (lf 135805324288199)) (node (lf 3309873) (lf 990879888481943566) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548871) (lf 3342661) (lf 1153022669206519822) (lf 548871)) (node (lf 12416524453) (lf 139647037456474) (lf 12416524453) (lf 12416524453)) (node (lf 51132727140421) (lf 1144052852273938462) (lf 51132727140421) (lf 51132727140421)) (node (lf 136904835916005) (lf 117655261151318) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1006739467) (lf 3539313) (lf 8191291199919214952470) (lf 1006739467)) (node (lf 131403519221927) (lf 94565516541980) (lf 131403519221927) (lf 131403519221927)) (node (lf 53331750395921) (lf 1035922479812231212) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577312605488510992464) (lf 1022435872064864268) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403094675) (lf 98965106622494) (lf 140750777221190) (lf 10403094675)) (node (lf 135252279607446) (lf 1117010363385823260) (lf 135252279607446) (lf 135252279607446)) (node (lf 9076770979996205891734) (lf 9150512901047276126260) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153058409375531192) (lf 1022420481317765168) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 34636696838159) (lf 1116991671687872519) (lf 8560145030894435418160) (lf 34636696838159)) (node (lf 14161600707) (lf 1135006070465789982) (lf 14161600707) (lf 14161600707)) (node (lf 14967029966) (lf 1144052852273938496) (lf 14967029966) (lf 14967029966)) (node (lf 3326221) (lf 140748226920460) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204363) (lf 3211601) (lf 1153049057485979662) (lf 1204363)) (node (lf 1400971) (lf 1135032459349426276) (lf 1400971) (lf 1400971)) (node (lf 130306155323589) (lf 810742498443296812) (lf 130306155323589) (lf 130306155323589)) (node (lf 109412288176133264657432618) (lf 139646433230938) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 81000833945388945089052676) (lf 3506557) (lf 828752502127525924) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 1144009971319816220) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 95663954591790) (lf 6107586579) (lf 6107586579)) (node (lf 1859795) (lf 140752723279892) (lf 1859795) (lf 1859795))) (node (node (lf 47830836387863) (lf 139646903238686) (lf 7674593222366639472676) (lf 47830836387863)) (node (lf 12819341483) (lf 1035953265466703900) (lf 12819341483) (lf 12819341483)) (node (lf 16711884953) (lf 1035926877858742324) (lf 16711884953) (lf 16711884953)) (node (lf 140754468831420) (lf 1044959920737026108) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 11208532131) (lf 139646903238720) (lf 7010609525898806263864) (lf 11208532131)) (node (lf 56630687948871) (lf 112156629106718) (lf 56630687948871) (lf 56630687948871)) (node (lf 843875) (lf 9371909871923351961676) (lf 843875) (lf 843875)) (node (lf 3375389) (lf 7010609501709550452748) (lf 3375389) (lf 3375389)))) (node (node (node (lf 122887) (lf 3277149) (lf 7674584206371291693076) (lf 122887)) (node (lf 103915460059301) (lf 139646903238768) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232238784583) (lf 918828888023990316) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584194605) (lf 1117019159478976608) (lf 7584194605) (lf 7584194605))) (node (node (lf 81604190059559036492267526) (lf 94567060045852) (lf 140749300826160) (lf 81604190059559036492267526)) (node (lf 97318457409704) (lf 6040322076) (lf 97318457409704) (lf 97318457409704)) (node (lf 120960776290500) (lf 9298086850338686091310) (lf 120960776290500) (lf 120960776290500)) (node (lf 16712130791) (lf 124806919094328) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805780631) (lf 94567060602924) (lf 7674737337554715590692) (lf 10805780631)) (node (lf 33538661785629) (lf 810742494416699422) (lf 33538661785629) (lf 33538661785629)) (node (lf 68725987057741) (lf 113255738097728) (lf 68725987057741) (lf 68725987057741)) (node (lf 140204310257855) (lf 140751447810128) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8412526037914533249156) (lf 113258623926350) (lf 8191291225207982391364) (lf 8412526037914533249156)) (node (lf 5436416071) (lf 117654187327518) (lf 5436416071) (lf 5436416071)) (node (lf 1062975421309026468) (lf 9150621000632472748108) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3309863) (lf 1153002877996924942) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1187975) (lf 3424615) (lf 720660612841160726) (lf 1187975)) (node (lf 8707709974640019669132) (lf 125351036698652) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405666967695) (lf 94564443177004) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211023) (lf 1117019159479058534) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436219409) (lf 126452897726492) (lf 936853186835775550) (lf 5436219409)) (node (lf 103915996881045) (lf 1135019264605519900) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110881991) (lf 1144009971320356910) (lf 122610110881991) (lf 122610110881991)) (node (lf 13872496543862660726840) (lf 1022424878559035428) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 51129237069845) (lf 1026916381478387758) (lf 1153043561538371622) (lf 51129237069845)) (node (lf 17114325167) (lf 963865983540641822) (lf 17114325167) (lf 17114325167)) (node (lf 69825498701903) (lf 126450683084864) (lf 69825498701903) (lf 69825498701903)) (node (lf 3318163) (lf 6051198665889813790732) (lf 3318163) (lf 3318163))) (node (node (lf 1384489) (lf 1035945571099918422) (lf 1153040265822011472) (lf 1384489)) (node (lf 14564335817) (lf 136347495694366) (lf 14564335817) (lf 14564335817)) (node (lf 9076870068535266394310) (lf 113257214640206) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178809) (lf 6493992582353198022670) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 286739) (lf 3293511) (lf 1153025967741452302) (lf 286739)) (node (lf 15637881001) (lf 8926396512) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939109294114947140) (lf 7600842279266732589100) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117020816129425608) (lf 9150611998930776129622) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10403029131) (lf 3424633) (lf 792721505682587674) (lf 10403029131)) (node (lf 96218744414351) (lf 810743593928343580) (lf 96218744414351) (lf 96218744414351)) (node (lf 101553901283135817486237712) (lf 1144008871808729132) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488242360368) (lf 1022399588314824718) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14161240211) (lf 112159246352414) (lf 1044949473497514064) (lf 14161240211)) (node (lf 66524816023605) (lf 125351037190172) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332287348809) (lf 9150548929844295155764) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072701) (lf 1022431476434206768) (lf 2072701) (lf 2072701))) (node (node (lf 10551960965571011592206) (lf 113258623778880) (lf 8560172052492199690288) (lf 10551960965571011592206)) (node (lf 11953832472922519257092) (lf 117653516058654) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 139652943757518) (lf 8412643151291691417676) (lf 139652943757518) (lf 139652943757518)) (node (lf 3260687) (lf 8191093036038052151308) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597587) (lf 3424599) (lf 792721505279934484) (lf 1597587)) (node (lf 33538393350181) (lf 126452763590758) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306155323533) (lf 918828887084367916) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941675) (lf 1144039658134208602) (lf 1941675) (lf 1941675))) (node (node (lf 95117487743115) (lf 3408255) (lf 792724804620124198) (lf 95117487743115)) (node (lf 62126769446959) (lf 963869282075574300) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430134467) (lf 1135002771931004974) (lf 14430134467) (lf 14430134467)) (node (lf 8121131061) (lf 1022413882503069718) (lf 8121131061) (lf 8121131061))) (node (node (lf 10256777027746147745798) (lf 810742499852582956) (lf 7674638258362913259556) (lf 10256777027746147745798)) (node (lf 12752224426) (lf 1144039658134208540) (lf 12752224426) (lf 12752224426)) (node (lf 104576584825608357357961290) (lf 1135006070466281524) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 69826975096895) (lf 140752723673156) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 55528894341157) (lf 963882479369502796) (lf 7969930291925018607676) (lf 55528894341157)) (node (lf 98531217821735768226848774) (lf 1135019264605519902) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859747) (lf 1135019264605634636) (lf 1859747) (lf 1859747)) (node (lf 3359007) (lf 7674701295563557027852) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1171591) (lf 3408225) (lf 6936768486617095995412) (lf 1171591)) (node (lf 97318390243469) (lf 1144050653720461432) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465414) (lf 918828889500385324) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389501005) (lf 139646433362016) (lf 8389501005) (lf 8389501005))) (node (node (lf 113811198697611) (lf 98965106622492) (lf 972878685319921720) (lf 113811198697611)) (node (lf 97318323159184) (lf 7516717084) (lf 97318323159184) (lf 97318323159184)) (node (lf 120960776175764) (lf 95665028546606) (lf 120960776175764) (lf 120960776175764)) (node (lf 17114783959) (lf 124807858618438) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416393365) (lf 810743599364210734) (lf 6789194543922755797030) (lf 12416393365)) (node (lf 12685058221) (lf 963864884028997662) (lf 12685058221) (lf 12685058221)) (node (lf 12839366271999406604316) (lf 117653784674368) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 1153061708849987774) (lf 1022439175700070488) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 56628003282983) (lf 113258624057422) (lf 1153042464039993412) (lf 56628003282983)) (node (lf 5973286981) (lf 1135024762163740702) (lf 5973286981) (lf 5973286981)) (node (lf 65427854647335) (lf 963883575995449422) (lf 65427854647335) (lf 65427854647335)) (node (lf 3440941) (lf 1153003977508569102) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1187973) (lf 3342697) (lf 936836693490270230) (lf 1187973)) (node (lf 34637904994347) (lf 138546786844700) (lf 34637904994347) (lf 34637904994347)) (node (lf 8781650092566125297862) (lf 1116987273641672748) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449927727) (lf 9372063008604333998182) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026940559) (lf 136347495137285) (lf 1044939577892864062) (lf 14026940559)) (node (lf 103366241058964) (lf 113256140750876) (lf 103366241058964) (lf 103366241058964)) (node (lf 119311441649815) (lf 98963563216948) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956299961) (lf 1022438072698765348) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 33537050976269) (lf 1116988374025961518) (lf 8560118009296671146032) (lf 33537050976269)) (node (lf 35738356228145) (lf 95665028186142) (lf 35738356228145) (lf 35738356228145)) (node (lf 69825364451415) (lf 139646433230912) (lf 69825364451415) (lf 69825364451415)) (node (lf 3547567) (lf 720660612170072076) (lf 3547567) (lf 3547567))) (node (node (lf 7046766631) (lf 1144031962157006934) (lf 8191345279398627213400) (lf 7046766631)) (node (lf 5302231115) (lf 125351842578462) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 1026933972255146062) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 7305658328797149446158) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 1153029266276384782) (lf 1138821)) (node (lf 11745468587) (lf 138547525812320) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939107644646129676) (lf 8412499018511429255212) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1117020816129196200) (lf 1117010363386036310) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 11476787339) (lf 3539321) (lf 936836693758705690) (lf 11476787339)) (node (lf 131403384938639) (lf 963865983540641820) (lf 131403384938639) (lf 131403384938639)) (node (lf 941365585509941392) (lf 810743596881182766) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 958547) (lf 1044959917650018318) (lf 958547) (lf 958547))) (node (node (lf 10182728842672787832836) (lf 8926265374) (lf 1044953871544025176) (lf 10182728842672787832836)) (node (lf 94300641436780481642561560) (lf 138546787336220) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 12691792317210438467608) (lf 1026919677798645812) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 14020088513050675216444) (lf 1022439173015715888) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10805772432) (lf 8926265408) (lf 8117504237917893689392) (lf 10805772432)) (node (lf 13758931139) (lf 126450682822686) (lf 13758931139) (lf 13758931139)) (node (lf 53332555800657) (lf 9371873843126332932172) (lf 53332555800657) (lf 53332555800657)) (node (lf 3277077) (lf 7010555458514021908492) (lf 3277077) (lf 3277077)))) (node (node (node (lf 172037) (lf 3342681) (lf 882793497827508244) (lf 172037)) (node (lf 90671650296583557193433100) (lf 1144040758115811430) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306960629901) (lf 94564442964012) (lf 130306960629901) (lf 130306960629901)) (node (lf 1859787) (lf 139646433362010) (lf 1859787) (lf 1859787))) (node (node (lf 774698310208405636) (lf 3539327) (lf 828759099197292592) (lf 774698310208405636)) (node (lf 62125695672337) (lf 1035926877187244060) (lf 62125695672337) (lf 62125695672337)) (node (lf 14564352149) (lf 918829987938271278) (lf 14564352149) (lf 14564352149)) (node (lf 2023543) (lf 1022435872735952918) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 918828891043889196) (lf 1153018272636338212) (lf 1253401)) (node (lf 12752076954) (lf 1144040757645852700) (lf 12752076954) (lf 12752076954)) (node (lf 104576584825607806998102042) (lf 927853678659469376) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544365527102) (lf 1022439174492110918) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88255274414894044227608580) (lf 112159246516300) (lf 1153035866567475262) (lf 88255274414894044227608580)) (node (lf 127008023044291) (lf 113256140750878) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076773038304280612) (lf 112157703012428) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195173) (lf 7674737324360576057356) (lf 3195173) (lf 3195173)))) (node (node (node (lf 139271) (lf 3514795) (lf 7674674278363839266836) (lf 139271)) (node (lf 130304007577741) (lf 95660598870044) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858300615) (lf 927836087278747692) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906676941) (lf 1035953266137808996) (lf 15906676941) (lf 15906676941))) (node (node (lf 927837190414786694) (lf 113258757996572) (lf 140749837697080) (lf 927837190414786694)) (node (lf 31339638464533) (lf 927853678659469340) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 1116988373153349678) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023639) (lf 124809469231198) (lf 2023639) (lf 2023639))) (node (node (lf 14564139161) (lf 927837185984806917) (lf 1153018272770555942) (lf 14564139161)) (node (lf 138551150149804) (lf 1035922479140667422) (lf 138551150149804) (lf 138551150149804)) (node (lf 1826911) (lf 6443188288) (lf 1826911) (lf 1826911)) (node (lf 141304291885304) (lf 1044959922884509788) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 10847144907794660253702) (lf 1135020364721520718) (lf 1153035867104346182) (lf 10847144907794660253702)) (node (lf 7047159881) (lf 126450683035678) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563297027211302) (lf 963883577471844430) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3359023) (lf 828750301896310798) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1253521) (lf 3539307) (lf 140748227002390) (lf 1253521)) (node (lf 34637904994319) (lf 94562295316508) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092566125265038) (lf 1116987273641721900) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718439) (lf 1022398488668962828) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879587985) (lf 138547525812252) (lf 990899680899203140) (lf 11879587985)) (node (lf 12416508055) (lf 1117005965339246620) (lf 12416508055) (lf 12416508055)) (node (lf 118211661586583) (lf 7600977391653600460852) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956185305) (lf 1022424878693253158) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10478164998020038606868) (lf 98964972503092) (lf 8117414165925346115632) (lf 10478164998020038606868)) (node (lf 1441187619047702576) (lf 98960341893150) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 69825364451359) (lf 1144039658134208576) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227913) (lf 846764700271607820) (lf 3227913) (lf 3227913))) (node (node (lf 3825606697) (lf 126452763508826) (lf 1153049062854688862) (lf 3825606697)) (node (lf 13893214411) (lf 1117019159478976542) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642343) (lf 1117005965339525198) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473729) (lf 1153012773601722382) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 548869) (lf 3195205) (lf 8560081961807954444302) (lf 548869)) (node (lf 12416524455) (lf 136348368306266) (lf 12416524455) (lf 12416524455)) (node (lf 927853687049044106) (lf 139646433361950) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 108807751456828358694338600) (lf 1117010363385856086) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1646761) (lf 3457393) (lf 7674737329858134196246) (lf 1646761)) (node (lf 97318524510351) (lf 94564442800156) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192783) (lf 9150611975841031946284) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040714415) (lf 1022418279878557708) (lf 16040714415) (lf 16040714415))) (node (node (lf 1812111379) (lf 95666437472286) (lf 972886381901316166) (lf 1812111379)) (node (lf 104465954029718) (lf 1026938369496236060) (lf 104465954029718) (lf 104465954029718)) (node (lf 9076798002144061571270) (lf 9371864822732938641460) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153058410315186360) (lf 140752723427366) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 34636696870927) (lf 1026919677798285319) (lf 7969849220534656024624) (lf 34636696870927)) (node (lf 13356277955) (lf 1035926877187244062) (lf 13356277955) (lf 13356277955)) (node (lf 105785658228184424664121374) (lf 138546787516480) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195149) (lf 990879888347725836) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204359) (lf 3457359) (lf 8191345238716696985614) (lf 1204359)) (node (lf 1433771) (lf 125351842578439) (lf 1433771) (lf 1433771)) (node (lf 112713566560397) (lf 810742495222071340) (lf 112713566560397) (lf 112713566560397)) (node (lf 909387) (lf 7516979290) (lf 909387) (lf 909387))) (node (node (lf 1155085) (lf 3416479) (lf 1153018271965249562) (lf 1155085)) (node (lf 8781505959783715651726) (lf 95665028186140) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728595) (lf 927837185984954414) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 1022420479438716948) (lf 811091) (lf 811091))) (node (node (lf 12147957909) (lf 9060614174) (lf 1044957170078908510) (lf 12147957909)) (node (lf 136901614280873) (lf 136347495694364) (lf 136901614280873) (lf 136901614280873)) (node (lf 14564384921) (lf 1026919678603984948) (lf 14564384921) (lf 14564384921)) (node (lf 141304224522429) (lf 936849884207251512) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10805772432) (lf 136347495432199) (lf 8191345257408394657840) (lf 10805772432)) (node (lf 8412634141899923931268) (lf 927853678659469342) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401323098192) (lf 963882477960216652) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3277079) (lf 8560081960708442816524) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1351813) (lf 3490139) (lf 1044923084413141012) (lf 1351813)) (node (lf 97318390292645) (lf 138547391594608) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854107422429315212) (lf 1144008871808335916) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194661) (lf 1135032458745249888) (lf 7584194661) (lf 7584194661))) (node (node (lf 1171471) (lf 94560953008133) (lf 990888685782925360) (lf 1171471)) (node (lf 91882494649641645356941328) (lf 112155286831132) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 14832836757) (lf 8412643134799017001006) (lf 14832836757) (lf 14832836757)) (node (lf 8523800663) (lf 124805576917028) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972893717) (lf 1026915281966759980) (lf 8191201135623248773156) (lf 5972893717)) (node (lf 35738221912093) (lf 1144050653250650140) (lf 35738221912093) (lf 35738221912093)) (node (lf 68725718605901) (lf 1117004865827602496) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304358887615) (lf 1022438075651555408) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 125906229502117) (lf 1144026464464650316) (lf 7674737355146901635140) (lf 125906229502117)) (node (lf 8486466157489772093574) (lf 1135020364117164062) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1062977070778040484) (lf 9150611993433217990732) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3211559) (lf 1153049057351761932) (lf 3211559) (lf 3211559)))) (node (node (node (lf 335889) (lf 3539301) (lf 8191291198819703324692) (lf 335889)) (node (lf 8707709976289488486564) (lf 117653515780124) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858267791) (lf 963864884700430380) (lf 114912858267791) (lf 114912858267791)) (node (lf 1957999) (lf 1144039658134306916) (lf 1957999) (lf 1957999))) (node (node (lf 5435957263) (lf 9060483100) (lf 999902482107449404) (lf 5435957263)) (node (lf 103916265447589) (lf 1035940071326973980) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038389123694614) (lf 9371981913024715604014) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13872496543863466164312) (lf 1022418281489170468) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10403070090) (lf 95666437832750) (lf 1153025969352065062) (lf 10403070090)) (node (lf 69823216607263) (lf 810743593928343582) (lf 69823216607263) (lf 69823216607263)) (node (lf 53332690001999) (lf 138546787336256) (lf 53332690001999) (lf 53332690001999)) (node (lf 17249042680) (lf 720654015100207116) (lf 17249042680) (lf 17249042680))) (node (node (lf 15503515811) (lf 117656804655190) (lf 8117540284307098763344) (lf 15503515811)) (node (lf 14027399365) (lf 125351037239326) (lf 14027399365) (lf 14027399365)) (node (lf 128108608413863) (lf 1135020364117262414) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424565) (lf 999887087736700942) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 7674701296663068655630) (lf 155659)) (node (lf 15637749925) (lf 125353251864672) (lf 15637749925) (lf 15637749925)) (node (lf 44535388872717) (lf 6641611587432091074604) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608659657) (lf 1117010363385905238) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1812045835) (lf 3252619) (lf 1153042460952985622) (lf 1812045835)) (node (lf 105015240155279) (lf 1116987273641295900) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192777) (lf 9371981911925203976236) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992432) (lf 1022438071088152588) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161191059) (lf 8926003230) (lf 972891879459455056) (lf 14161191059)) (node (lf 135252682260630) (lf 1135024762163740700) (lf 135252682260630) (lf 135252682260630)) (node (lf 9076798002144061472918) (lf 9371873829932193398836) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1024123) (lf 1022424879364341808) (lf 1024123) (lf 1024123))) (node (node (lf 52228882882575) (lf 1135006071070359604) (lf 1153025970023153712) (lf 52228882882575)) (node (lf 14161633475) (lf 1144013269854748702) (lf 14161633475) (lf 14161633475)) (node (lf 17047478486) (lf 7896134317226884448332) (lf 17047478486) (lf 17047478486)) (node (lf 3162383) (lf 6493992581253686394892) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335435) (lf 3244369) (lf 720658413683654676) (lf 1335435)) (node (lf 1417261) (lf 1144039658604183652) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 9150395803058917769260) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958125) (lf 125351842578522) (lf 1958125) (lf 1958125))) (node (node (lf 81000834017446539126980612) (lf 3539325) (lf 846766900637040676) (lf 81000834017446539126980612)) (node (lf 35737416622125) (lf 98960341893148) (lf 35737416622125) (lf 35737416622125)) (node (lf 1761491) (lf 1026916379263500334) (lf 1761491) (lf 1761491)) (node (lf 16510632146) (lf 124805308399638) (lf 16510632146) (lf 16510632146))) (node (node (lf 47830836371475) (lf 139647037456414) (lf 6789194542823244169252) (lf 47830836371475)) (node (lf 12819341467) (lf 125351842578460) (lf 12819341467) (lf 12819341467)) (node (lf 1117012018962432152) (lf 9150620987438333214772) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 140754468700348) (lf 936853182742134846) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 11476967587) (lf 139646432968711) (lf 7674692312553558081592) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 1035940071326973982) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876195) (lf 112156629221452) (lf 1876195) (lf 1876195)) (node (lf 3391773) (lf 8117414146134136815628) (lf 3391773) (lf 3391773)))) (node (node (node (lf 188423) (lf 3277151) (lf 8117306064141126238228) (lf 188423)) (node (lf 95119232770189) (lf 139646433361927) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523106831) (lf 918828888426643500) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389501029) (lf 1144040757645852768) (lf 8389501029) (lf 8389501029))) (node (node (lf 81605370651179753903570950) (lf 95666437472284) (lf 846777895753318456) (lf 81605370651179753903570950)) (node (lf 797232803100295312) (lf 6442975260) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 120960776290452) (lf 963865983809404974) (lf 120960776290452) (lf 120960776290452)) (node (lf 16712130775) (lf 124807187529788) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416393367) (lf 1116987274514333740) (lf 8191291207615796346916) (lf 12416393367)) (node (lf 68723570810925) (lf 94562295316510) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555702301) (lf 113256140750912) (lf 53332555702301) (lf 53332555702301)) (node (lf 140203773386943) (lf 140752723771472) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8412526040113556504708) (lf 113258758144078) (lf 8560226106682844512324) (lf 8412526040113556504708)) (node (lf 5973286983) (lf 1026938369496236062) (lf 5973286983) (lf 5973286983)) (node (lf 1892455) (lf 9371981929517390020684) (lf 1892455) (lf 1892455)) (node (lf 3326247) (lf 720658413281001486) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1253511) (lf 3457383) (lf 792721505414152214) (lf 1253511)) (node (lf 8707709976289488437388) (lf 126450682544156) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609439694991) (lf 1026915279752085548) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584210991) (lf 1135033558256975974) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956877) (lf 7516422149) (lf 972881983854805054) (lf 9731956877)) (node (lf 103366442524836) (lf 1144026463994478620) (lf 103366442524836) (lf 103366442524836)) (node (lf 135804653084887) (lf 98962086821940) (lf 135804653084887) (lf 135804653084887)) (node (lf 13872496542763149099064) (lf 1022425978070679588) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 33537051025421) (lf 1035923580733145134) (lf 6936804530807277813808) (lf 33537051025421)) (node (lf 17114325167) (lf 95663551791134) (lf 17114325167) (lf 17114325167)) (node (lf 53332689936415) (lf 7516979264) (lf 53332689936415) (lf 53332689936415)) (node (lf 3326211) (lf 7231790286609372577804) (lf 3326211) (lf 3326211))) (node (node (lf 2751782949) (lf 117656670568534) (lf 8191345275000580702288) (lf 2751782949)) (node (lf 15638077641) (lf 138546787385374) (lf 15638077641) (lf 15638077641)) (node (lf 9076870068535266394278) (lf 1117005965339394126) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277113) (lf 7674584203072756809742) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 548883) (lf 3342663) (lf 7305793436785970806798) (lf 548883)) (node (lf 3154485291) (lf 9060614240) (lf 3154485291) (lf 3154485291)) (node (lf 100344237589254090412032012) (lf 7895990184446622285868) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117020816129425576) (lf 9371972927815693402198) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11476770955) (lf 3449251) (lf 846764701211131930) (lf 11476770955)) (node (lf 105015105904783) (lf 95661806960668) (lf 105015105904783) (lf 105015105904783)) (node (lf 101553901350691461164236816) (lf 810743594733699118) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312604388730732592) (lf 124805308334094) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 945840594210685075) (lf 113258757996574) (lf 140751448309840) (lf 945840594210685075)) (node (lf 11511056563710483300376) (lf 126450683035676) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 66526963769431) (lf 98962489688116) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727329366109) (lf 936845487771353136) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10551960982613777399830) (lf 117656670355520) (lf 1153029268558086192) (lf 10551960982613777399830)) (node (lf 97926681079912863791333380) (lf 6040322078) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690051161) (lf 927853680941187148) (lf 53332690051161) (lf 53332690051161)) (node (lf 3178773) (lf 1153011673955860492) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597603) (lf 3490135) (lf 828750302298963988) (lf 1597603)) (node (lf 26941055082509) (lf 126451354222599) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629957) (lf 927836086473326636) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958115) (lf 126451354222682) (lf 1958115) (lf 1958115))) (node (node (lf 112709673787531) (lf 3441023) (lf 936839992696242214) (lf 112709673787531)) (node (lf 35737416605737) (lf 98962086723612) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 1144009971319963694) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 1022420479572934678) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429659287) (lf 94566925991980) (lf 8117360116132747804708) (lf 14429659287)) (node (lf 12752224410) (lf 126451354222620) (lf 12752224410) (lf 12752224410)) (node (lf 104576584825608357357961242) (lf 1144013269855240244) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14093884496544902529118) (lf 1022431477910601798) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88253503491431971867082756) (lf 112159112249420) (lf 1153035866433257532) (lf 88253503491431971867082756)) (node (lf 127007486189767) (lf 1144026463994478622) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876069) (lf 1144026463994593356) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 8117423153333391573004) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1237127) (lf 3440993) (lf 7010555462912068419604) (lf 1237127)) (node (lf 130304007577765) (lf 1144050653250650119) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364581849158054887438) (lf 9150503889449974857772) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8389500973) (lf 1135043453861691488) (lf 8389500973) (lf 8389500973))) (node (node (lf 783705509597364358) (lf 8926003228) (lf 990893083829436472) (lf 783705509597364358)) (node (lf 1482805) (lf 136347495432220) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1116988373153300526) (lf 1761367) (lf 1761367)) (node (lf 2089207) (lf 124808529707088) (lf 2089207) (lf 2089207))) (node (node (lf 14563877013) (lf 95666437619758) (lf 8117360117232259432486) (lf 14563877013)) (node (lf 16980091061) (lf 94564040146974) (lf 16980091061) (lf 16980091061)) (node (lf 12839492374438441746460) (lf 117654187327552) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 1153061708313116862) (lf 1044959922616074328) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 10846892702916925472774) (lf 113258758275150) (lf 1153043563551637572) (lf 10846892702916925472774)) (node (lf 7047028805) (lf 1144031961552699422) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798918) (lf 963883576398102606) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457325) (lf 720660612304289806) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1253509) (lf 3359083) (lf 990879889018814486) (lf 1253509)) (node (lf 26941189349391) (lf 139646432690204) (lf 26941189349391) (lf 26941189349391)) (node (lf 8191291231262545068174) (lf 1144008871808548908) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523735119) (lf 1135043453861691504) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715085) (lf 136348368306204) (lf 140750240350270) (lf 10805715085)) (node (lf 12819308711) (lf 1026933971449659420) (lf 12819308711) (lf 12819308711)) (node (lf 135804250415255) (lf 1116991671687970868) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775456473) (lf 1044959919126413348) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 51129237020685) (lf 1116988373152940039) (lf 1153022671488221232) (lf 51129237020685)) (node (lf 35738222010417) (lf 1116988373152940062) (lf 35738222010417) (lf 35738222010417)) (node (lf 52232909938719) (lf 1035953265466703936) (lf 52232909938719) (lf 52232909938719)) (node (lf 3383707) (lf 8191048000041778364428) (lf 3383707) (lf 3383707))) (node (node (lf 3288670245) (lf 8926265434) (lf 1153042465382170712) (lf 3288670245)) (node (lf 6107537483) (lf 1117018059967332382) (lf 6107537483) (lf 6107537483)) (node (lf 62129454243941) (lf 9371972923417646891086) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375425) (lf 7674593210272011567118) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 1153030365788028942) (lf 1204357)) (node (lf 11611234467) (lf 139646903238752) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939109294114897932) (lf 783720900679024684) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1117020815994978472) (lf 1135024762163953750) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 13624270987) (lf 3187075) (lf 990879889287249946) (lf 13624270987)) (node (lf 131404458745999) (lf 95663551791132) (lf 131404458745999) (lf 131404458745999)) (node (lf 941365585509941392) (lf 8412526041208705155118) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1007735) (lf 140752723230734) (lf 1007735) (lf 1007735))) (node (node (lf 10182836929063844724740) (lf 9060483102) (lf 140751985180760) (lf 10182836929063844724740)) (node (lf 12416622761) (lf 139646433181724) (lf 12416622761) (lf 12416622761)) (node (lf 12691900403601495359512) (lf 98963563479092) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14020088513050138345532) (lf 1044959919931719728) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10805772432) (lf 125353251864640) (lf 8191291214212866113584) (lf 10805772432)) (node (lf 125907840311491) (lf 7516717086) (lf 125907840311491) (lf 125907840311491)) (node (lf 12986944728738600517712) (lf 963882476483821644) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293461) (lf 7231916387398939181068) (lf 3293461) (lf 3293461)))) (node (node (node (lf 303109) (lf 3359067) (lf 936836693356052500) (lf 303109)) (node (lf 90673421238059478307651620) (lf 1144040758250029158) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132676) (lf 1026915279751872556) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859755) (lf 1144050653250650202) (lf 1859755) (lf 1859755))) (node (node (lf 918813498284261508) (lf 9060614149) (lf 846773497706807344) (lf 918813498284261508)) (node (lf 62126769446953) (lf 98963563118620) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832787653) (lf 918829989012013102) (lf 14832787653) (lf 14832787653)) (node (lf 8523817079) (lf 1022438071759241238) (lf 8523817079) (lf 8523817079))) (node (node (lf 1677910037) (lf 927836090164428844) (lf 7674674287159932289060) (lf 1677910037)) (node (lf 1548349) (lf 136347495825436) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 963882476215304256) (lf 1810525) (lf 1810525)) (node (lf 115457101795695841518534718) (lf 1044959921408114758) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 99517413499043) (lf 1026932874152804428) (lf 8191327250706466537534) (lf 99517413499043)) (node (lf 127008023109831) (lf 1026933971449659422) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678076771388835266596) (lf 1117004865827766348) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227941) (lf 8191291194421656813580) (lf 3227941) (lf 3227941)))) (node (node (node (lf 204807) (lf 3375461) (lf 7674692292762348781588) (lf 204807)) (node (lf 103915460010125) (lf 98959536406556) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609573945547) (lf 8412643133699505373228) (lf 122609573945547) (lf 122609573945547)) (node (lf 15906676909) (lf 9298194966416557129828) (lf 15906676909) (lf 15906676909))) (node (node (lf 927837190347636870) (lf 117656670355484) (lf 855787294031331388) (lf 927837190347636870)) (node (lf 33538661720085) (lf 963882476215304220) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232641372183) (lf 1135002771931267118) (lf 52232641372183) (lf 52232641372183)) (node (lf 2039929) (lf 127558583844968) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 927837189676056622) (lf 8560118003799113007142) (lf 1269787)) (node (lf 1564735) (lf 94565516541982) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 125351037190208) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304291885304) (lf 140752723869788) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 11745435815) (lf 1135020364855738446) (lf 8191327255104513048646) (lf 11745435815)) (node (lf 13490512069) (lf 7516930078) (lf 13490512069) (lf 13490512069)) (node (lf 135805726957799) (lf 9298122896727891165262) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457327) (lf 846764700405825550) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1384593) (lf 3285391) (lf 7674584207470803320854) (lf 1384593)) (node (lf 25841409253391) (lf 918828887084204060) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092016033906830) (lf 1135001672419639340) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 124805308317708) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027071633) (lf 139646903238684) (lf 999906880153960516) (lf 14027071633)) (node (lf 16577405079) (lf 1135020364117164060) (lf 16577405079) (lf 16577405079)) (node (lf 135804653068487) (lf 7896125296833490157620) (lf 135804653068487) (lf 135804653068487)) (node (lf 141303956185273) (lf 1022425978204897318) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10478164998020038606860) (lf 918833288956182580) (lf 8191201142220318539824) (lf 10478164998020038606860)) (node (lf 1441187619047669808) (lf 918833285130780702) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 69825364418639) (lf 126451354222656) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260681) (lf 855771899526365196) (lf 3260681) (lf 3260681))) (node (node (lf 7046832169) (lf 7516930053) (lf 7046832169) (lf 7046832169)) (node (lf 13758980291) (lf 1135033558256893982) (lf 13758980291) (lf 13758980291)) (node (lf 66527500754985) (lf 1135020364117442638) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506497) (lf 7010555459613533536270) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90119) (lf 3227973) (lf 1153018271159943182) (lf 90119)) (node (lf 15637749927) (lf 136347495645191) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 1135043453861691422) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487591464) (lf 1144031961552732246) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 7379454317793767374980) (lf 3482023) (lf 8191246163922941165590) (lf 7379454317793767374980)) (node (lf 105015240155303) (lf 1026915279751708700) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750412305) (lf 9298185928430976794668) (lf 53331750412305) (lf 53331750412305)) (node (lf 1144045712428351662) (lf 1022420478901846028) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1812127763) (lf 95666571690014) (lf 999907979665588294) (lf 1812127763)) (node (lf 135252682408102) (lf 1035945568885194780) (lf 135252682408102) (lf 135252682408102)) (node (lf 8191327264458147414166) (lf 927840485727911988) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410315055288) (lf 1022418282294476848) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 52228882915343) (lf 98964972896308) (lf 8117423173124600873008) (lf 52228882915343)) (node (lf 13624713411) (lf 98963563118622) (lf 13624713411) (lf 13624713411)) (node (lf 140202699579599) (lf 139646433361984) (lf 140202699579599) (lf 140202699579599)) (node (lf 3244301) (lf 999887087602483212) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335431) (lf 3490127) (lf 1153042460416114702) (lf 1335431)) (node (lf 11745452171) (lf 1117018060839911524) (lf 11745452171) (lf 11745452171)) (node (lf 121509793849485) (lf 810742496966901804) (lf 121509793849485) (lf 121509793849485)) (node (lf 909355) (lf 136347495694426) (lf 909355) (lf 909355))) (node (node (lf 42334217805837) (lf 3441021) (lf 1153029267081691162) (lf 42334217805837)) (node (lf 8781505959783715618958) (lf 1116988373152940060) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107619411) (lf 963865983540789294) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 936830092997951508) (lf 2023651) (lf 2023651))) (node (node (lf 810731505810817156) (lf 138547391594526) (lf 140752387833950) (lf 810731505810817156)) (node (lf 136901614280857) (lf 138546787385372) (lf 136901614280857) (lf 136901614280857)) (node (lf 136903762043033) (lf 9150611980239078457396) (lf 136903762043033) (lf 136903762043033)) (node (lf 139104127525053) (lf 140752723574840) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1335331) (lf 138547391594560) (lf 8560280138883256778800) (lf 1335331)) (node (lf 1630279) (lf 963882476215304222) (lf 1630279) (lf 1630279)) (node (lf 1859683) (lf 9150548943038434689100) (lf 1859683) (lf 1859683)) (node (lf 3326231) (lf 1153018271025725452) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1613957) (lf 3539291) (lf 140748226986004) (lf 1613957)) (node (lf 103915728511147) (lf 138546787516423) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854109071898083468) (lf 7600977387255553949740) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389533805) (lf 1144039658134208608) (lf 8389533805) (lf 8389533805))) (node (node (lf 43433863553039) (lf 94566925828124) (lf 999895885037682736) (lf 43433863553039)) (node (lf 97318524526737) (lf 113254932676636) (lf 97318524526737) (lf 97318524526737)) (node (lf 14564237461) (lf 927837188266770478) (lf 14564237461) (lf 14564237461)) (node (lf 7986798679) (lf 124805711134758) (lf 7986798679) (lf 7986798679))) (node (node (lf 5973155865) (lf 94566926385196) (lf 1153024869706203172) (lf 5973155865)) (node (lf 68723839311917) (lf 1144052852273938460) (lf 68723839311917) (lf 68723839311917)) (node (lf 51133398229021) (lf 1135019264605519936) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304358756543) (lf 1022439175163199568) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6641602578041397330052) (lf 963883579015348302) (lf 8191246189211708604484) (lf 6641602578041397330052)) (node (lf 1646665) (lf 1144027563506122782) (lf 1646665) (lf 1646665)) (node (lf 8707908163813707907236) (lf 9371972922318135263308) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227943) (lf 720657313769357326) (lf 3227943) (lf 3227943)))) (node (node (node (lf 598033) (lf 3359079) (lf 1153043560330412052) (lf 598033)) (node (lf 8707655931444491223180) (lf 6040043548) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131406606508239) (lf 8412679162496524402732) (lf 131406606508239) (lf 131406606508239)) (node (lf 7584211047) (lf 9298276031209849946212) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288473613) (lf 125353251864604) (lf 1044938478381236284) (lf 3288473613)) (node (lf 103916265447573) (lf 112157702848540) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110882003) (lf 1116988373153480750) (lf 122610110882003) (lf 122610110882003)) (node (lf 13872496543863466164280) (lf 1022420480512458788) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15944730714125) (lf 95666437881902) (lf 7674728331454972461094) (lf 15944730714125)) (node (lf 1564847) (lf 95661806960670) (lf 1564847) (lf 1564847)) (node (lf 69825498701911) (lf 139646433181760) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195139) (lf 7674485122781442850828) (lf 3195139) (lf 3195139))) (node (node (lf 15503581351) (lf 1026938371710943318) (lf 8191327260602071187536) (lf 15503581351)) (node (lf 14564270277) (lf 126450683084830) (lf 14564270277) (lf 14564270277)) (node (lf 131407143297191) (lf 1144027563506221134) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473717) (lf 1044923084010487822) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286731) (lf 3227975) (lf 8117423154432903200782) (lf 286731)) (node (lf 12416589993) (lf 126452763508832) (lf 12416589993) (lf 12416589993)) (node (lf 51132727140365) (lf 783720897457799212) (lf 51132727140365) (lf 51132727140365)) (node (lf 136904835899593) (lf 1144031961552781398) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1812062219) (lf 3375481) (lf 1153043560464629782) (lf 1812062219)) (node (lf 131404458762415) (lf 1135001672419213340) (lf 131404458762415) (lf 131404458762415)) (node (lf 62128917192721) (lf 1116987273641852972) (lf 62128917192721) (lf 62128917192721)) (node (lf 111225344864161882050265136) (lf 1044959917515800588) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10403111059) (lf 9060220958) (lf 990906277968969808) (lf 10403111059)) (node (lf 1515577) (lf 1144031961552699420) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 963869282746941492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040507) (lf 1022425978875985968) (lf 1040507) (lf 1040507))) (node (node (lf 52231030431767) (lf 1144013270325116980) (lf 7674728336952530599984) (lf 52231030431767)) (node (lf 8338874188302428700867) (lf 112155286831134) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17047478478) (lf 927853679464792140) (lf 17047478478) (lf 17047478478)) (node (lf 3211535) (lf 6936714439023520940044) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597579) (lf 3342673) (lf 720660612706942996) (lf 1597579)) (node (lf 26941055131661) (lf 1144039658738401380) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306960662733) (lf 9297969755648862617644) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941731) (lf 1117018059967332442) (lf 1941731) (lf 1941731))) (node (node (lf 81000834017453136196747268) (lf 3359103) (lf 999889287967916068) (lf 81000834017453136196747268)) (node (lf 62125695688749) (lf 918833285130780700) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728707) (lf 95665028333614) (lf 1728707) (lf 1728707)) (node (lf 8389599349) (lf 1022407285433204758) (lf 8389599349) (lf 8389599349))) (node (node (lf 10256524826167014998022) (lf 783720902088310828) (lf 6936768495413189017636) (lf 10256524826167014998022)) (node (lf 12684976283) (lf 1117018059967332380) (lf 12684976283) (lf 12684976283)) (node (lf 52233044189211) (lf 9371981916323250487348) (lf 52233044189211) (lf 52233044189211)) (node (lf 139104060407996) (lf 1022425980218163268) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 1017906985415508131) (lf 927853682350473292) (lf 7674728341350577111096) (lf 1017906985415508131)) (node (lf 98531217785703672605851654) (lf 112157702848542) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892579) (lf 1026932871938129996) (lf 1892579) (lf 1892579)) (node (lf 3490077) (lf 8191201122429109239820) (lf 3490077) (lf 3490077)))) (node (node (node (lf 319495) (lf 3318163) (lf 8191093040436098662420) (lf 319495)) (node (lf 103915460059277) (lf 139647037456496) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232238784527) (lf 8412634126500250615852) (lf 52232238784527) (lf 52232238784527)) (node (lf 7315693645) (lf 136347495825504) (lf 7315693645) (lf 7315693645))) (node (node (lf 81605370723237347941498886) (lf 95666571690012) (lf 855785095008075832) (lf 81605370723237347941498886)) (node (lf 97318457409680) (lf 125351036977180) (lf 97318457409680) (lf 97318457409680)) (node (lf 118761350267028) (lf 963865985285799982) (lf 118761350267028) (lf 118761350267028)) (node (lf 2040055) (lf 124807321747518) (lf 2040055) (lf 2040055))) (node (node (lf 14563877015) (lf 1135001673023848492) (lf 1153035864822644772) (lf 14563877015)) (node (lf 68723570810909) (lf 918828887084204062) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725987057693) (lf 113257214492736) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153061708850118878) (lf 140751448006736) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 8412526040113757855876) (lf 1026933973664432206) (lf 1153035866970128452) (lf 8412526040113757855876)) (node (lf 7047028807) (lf 1035945568885194782) (lf 7047028807) (lf 7047028807)) (node (lf 57731273252903) (lf 1117004865827897420) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375405) (lf 7010438366023221690382) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1384583) (lf 3506535) (lf 828750302433181718) (lf 1384583)) (node (lf 1433647) (lf 7516438556) (lf 1433647) (lf 1433647)) (node (lf 122609439662223) (lf 1035922479141044268) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523735143) (lf 1144040757645934694) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715087) (lf 8926396444) (lf 990896382364319806) (lf 10805715087)) (node (lf 103366442524820) (lf 963883575726948380) (lf 103366442524820) (lf 103366442524820)) (node (lf 122610110881943) (lf 98962489475124) (lf 122610110881943) (lf 122610110881943)) (node (lf 141303956300009) (lf 936838889090973732) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 51129237069837) (lf 95666438012974) (lf 7674674293757002055728) (lf 51129237069837)) (node (lf 35738356260921) (lf 95663954444318) (lf 35738356260921) (lf 35738356260921)) (node (lf 69825498701855) (lf 136347495694400) (lf 69825498701855) (lf 69825498701855)) (node (lf 3416479) (lf 7674512144379207122956) (lf 3416479) (lf 3416479))) (node (node (lf 3288670247) (lf 1117010364258517078) (lf 1153042464845299792) (lf 3288670247)) (node (lf 15638143177) (lf 139646433230878) (lf 15638143177) (lf 15638143177)) (node (lf 9076843046387410583718) (lf 1135020364117311566) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309881) (lf 8191093037137563779086) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 548899) (lf 3375437) (lf 7674728318260832927758) (lf 548899)) (node (lf 3020251171) (lf 136348368306272) (lf 3020251171) (lf 3020251171)) (node (lf 100344827885064449117683724) (lf 783720899202629676) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1049465172316979368) (lf 9150621006130030886998) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13624254603) (lf 3473785) (lf 855771900465889306) (lf 13624254603)) (node (lf 105015105872015) (lf 918829986595848220) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858316945) (lf 7527082325669036064814) (lf 114912858316945) (lf 114912858316945)) (node (lf 974965) (lf 936826794463068174) (lf 974965) (lf 974965))) (node (node (lf 1220629) (lf 117656804573214) (lf 990910676015480920) (lf 1220629)) (node (lf 11511308765289616048152) (lf 7516930076) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332287348761) (lf 98963563429940) (lf 53332287348761) (lf 53332287348761)) (node (lf 14020088513050675347548) (lf 1022435874480783408) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10551960982613777399822) (lf 8926216256) (lf 1153030368069730352) (lf 10551960982613777399822)) (node (lf 11953940559313576148996) (lf 6442975262) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 53332690051153) (lf 9150512914241415659596) (lf 53332690051153) (lf 53332690051153)) (node (lf 3195157) (lf 7674593209172499939340) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3227993) (lf 846764700808478740) (lf 7158066364012550996100)) (node (lf 33538393350157) (lf 1117019160351539302) (lf 33538393350157) (lf 33538393350157)) (node (lf 121509793800333) (lf 963864884029161516) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958091) (lf 136347495825498) (lf 1958091) (lf 1958091))) (node (node (lf 112711552835723) (lf 3473791) (lf 999890387479543846) (lf 112711552835723)) (node (lf 35737416605713) (lf 98962489376796) (lf 35737416605713) (lf 35737416605713)) (node (lf 14832836819) (lf 7600977388355065577518) (lf 14832836819) (lf 14832836819)) (node (lf 8389566517) (lf 1022425977131155478) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429642899) (lf 94567060209708) (lf 8191147092427720228900) (lf 14429642899)) (node (lf 104466222497946) (lf 1117019159478976540) (lf 104466222497946) (lf 104466222497946)) (node (lf 104576584825608357357895706) (lf 9298276004821570879540) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14093884496544902529086) (lf 1022435875957178438) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88255274378863047984037892) (lf 112159246467148) (lf 8117540273311982485564) (lf 88255274378863047984037892)) (node (lf 118211393151171) (lf 963883575726948382) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731139018789) (lf 1026932871938179148) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522847) (lf 8191237151226128269324) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1368199) (lf 3473761) (lf 7674638249566820237332) (lf 1368199)) (node (lf 103915728511117) (lf 1144052852743716988) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465358) (lf 9298077842039919706156) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315497005) (lf 1144050653250650208) (lf 7315497005) (lf 7315497005))) (node (node (lf 927820697673220230) (lf 9060220956) (lf 999900283084193848) (lf 927820697673220230)) (node (lf 33538930286629) (lf 138546787123228) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232775721031) (lf 1135002771931217966) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781975) (lf 124809066578008) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416458905) (lf 95666571837486) (lf 8191147093527231856678) (lf 12416458905)) (node (lf 16980091053) (lf 94564442800158) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 117655261069376) (lf 16980353229) (lf 16980353229)) (node (lf 1148553160883421374) (lf 140752723837016) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 88859811084653856798556166) (lf 1117005966212005966) (lf 8117504250012521594950) (lf 88859811084653856798556166)) (node (lf 5973352521) (lf 6443188254) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563847118798886) (lf 8412679181188222074958) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506477) (lf 747685508603494414) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1384581) (lf 3391851) (lf 999887088273571862) (lf 1384581)) (node (lf 34637904994343) (lf 783720896249823260) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781587041621250719886) (lf 1026915279752134700) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735087) (lf 1144050653250650224) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879456909) (lf 136347495137287) (lf 891820489096872004) (lf 11879456909)) (node (lf 12819308695) (lf 1035941170838618140) (lf 12819308695) (lf 12819308695)) (node (lf 122609976631495) (lf 1135006070465888308) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775456441) (lf 140752723410980) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 51131384569877) (lf 1135002772535476270) (lf 7010609521500759752752) (lf 51131384569877)) (node (lf 11806208975238779568176) (lf 1135002771930857502) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 69825364451407) (lf 125351842578496) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178761) (lf 792721504743063564) (lf 3178761) (lf 3178761))) (node (node (lf 3825541157) (lf 9060483162) (lf 1153043564893814872) (lf 3825541157)) (node (lf 6107553867) (lf 1135032458745249822) (lf 6107553867) (lf 6107553867)) (node (lf 66527500755045) (lf 1035941171509903438) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408193) (lf 8117315068041846112270) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 1153035863346249742) (lf 1335429)) (node (lf 1417387) (lf 139647037456480) (lf 1417387) (lf 1417387)) (node (lf 114912724082885) (lf 9150368781461153497132) (lf 114912724082885) (lf 114912724082885)) (node (lf 909421) (lf 1144031961552912470) (lf 909421) (lf 909421))) (node (node (lf 11476885643) (lf 3219847) (lf 999887088542007322) (lf 11476885643)) (node (lf 7010555477762724118670) (lf 95663954444316) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912791199888) (lf 810743597954924590) (lf 114912791199888) (lf 114912791199888)) (node (lf 974947) (lf 124805308383252) (lf 974947) (lf 974947))) (node (node (lf 10182836931263069331460) (lf 125353251864606) (lf 999920074293493852) (lf 10182836931263069331460)) (node (lf 16711622837) (lf 125351037239324) (lf 16711622837) (lf 16711622837)) (node (lf 12691900407449987383320) (lf 1116991671688233012) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 114852565098911132447113276) (lf 140749300326448) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1319064) (lf 8926396480) (lf 8560226095687728234544) (lf 1319064)) (node (lf 13758963909) (lf 136347495432222) (lf 13758963909) (lf 13758963909)) (node (lf 1585320401457348696) (lf 963882476886474828) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162391) (lf 7674638245168773726220) (lf 3162391) (lf 3162391)))) (node (node (node (lf 565253) (lf 3391835) (lf 972865490375082004) (lf 565253)) (node (lf 90673421238059478307651596) (lf 136348368306288) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8117504253868195217548) (lf 94565516705836) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1663147) (lf 1035953265466703968) (lf 1663147) (lf 1663147))) (node (node (lf 7527046280383705464964) (lf 2013495301) (lf 855780696961564720) (lf 7527046280383705464964)) (node (lf 62126769446929) (lf 1116991671687872540) (lf 62126769446929) (lf 62126769446929)) (node (lf 14832787605) (lf 7896134300734210031662) (lf 14832787605) (lf 14832787605)) (node (lf 8121147495) (lf 1022439171270885398) (lf 8121147495) (lf 8121147495))) (node (node (lf 3825410071) (lf 963864887183458348) (lf 8117396144929766834212) (lf 3825410071)) (node (lf 35738221977645) (lf 138546787516444) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332555817037) (lf 112156226453568) (lf 53332555817037) (lf 53332555817037)) (node (lf 141304358953183) (lf 140752723689542) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 125905692565667) (lf 112159112429644) (lf 1153040264614051902) (lf 125905692565667)) (node (lf 7896134315035445444742) (lf 1035941170838618142) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307766132901) (lf 1135019264605683788) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260709) (lf 1153035863212032012) (lf 3260709) (lf 3260709)))) (node (node (node (lf 335879) (lf 3391845) (lf 7674728321559367811092) (lf 335879)) (node (lf 130304812884133) (lf 4295213084) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858300559) (lf 927836088755142700) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980484301) (lf 9371981942711529554020) (lf 16980484301) (lf 16980484301))) (node (node (lf 1187857) (lf 8926216220) (lf 936852087324147772) (lf 1187857)) (node (lf 64324987297813) (lf 112156226453532) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151174) (lf 1144009971320225838) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528306077785) (lf 17181728928) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 50029859676187) (lf 927837185984806919) (lf 1153022670817132582) (lf 50029859676187)) (node (lf 35738356146207) (lf 1116987273641295902) (lf 35738356146207) (lf 35738356146207)) (node (lf 53332690034767) (lf 126450683035712) (lf 53332690034767) (lf 53332690034767)) (node (lf 141304291885304) (lf 1044959923018727518) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 15503532199) (lf 1144027564110495822) (lf 8191345269503022563398) (lf 15503532199)) (node (lf 14027399367) (lf 136347495645214) (lf 14027399367) (lf 14027399367)) (node (lf 131407277777095) (lf 9371909873022863589454) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522863) (lf 855771899660582926) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1646737) (lf 3375473) (lf 8191093041535610290198) (lf 1646737)) (node (lf 34637770711055) (lf 927836086473162780) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 1144008871808598060) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 1022407284762116108) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027202705) (lf 139647037456412) (lf 1044942876427747396) (lf 14027202705)) (node (lf 12819161239) (lf 1144027563506122780) (lf 12819161239) (lf 12819161239)) (node (lf 122609976533143) (lf 918833286473154612) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303956054201) (lf 936839988602601510) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 17044242358287) (lf 963869285229969460) (lf 8560136023695180660784) (lf 17044242358287)) (node (lf 1441187618913452080) (lf 927840484519739422) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 52232641437727) (lf 1117019159478976576) (lf 52232641437727) (lf 52232641437727)) (node (lf 3293449) (lf 882793497290637324) (lf 3293449) (lf 3293449))) (node (node (lf 7046897705) (lf 8926396506) (lf 7046897705) (lf 7046897705)) (node (lf 13758980235) (lf 1144040757645852702) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642341) (lf 1144027563506401358) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522881) (lf 7674638246268285353998) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155655) (lf 3293509) (lf 7674674275065304383502) (lf 155655)) (node (lf 11879653541) (lf 139646903238746) (lf 11879653541) (lf 11879653541)) (node (lf 42336231399437) (lf 1144050653250650142) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751488355205353373736) (lf 1035945568885276758) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1138699) (lf 3506545) (lf 8117504223624242528278) (lf 1138699)) (node (lf 97318524477583) (lf 1035922479140667420) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192781) (lf 9371972904725949218860) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 1022431474018287628) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10134659219) (lf 98964972404766) (lf 1044943975939375174) (lf 10134659219)) (node (lf 135252682408086) (lf 117655261069340) (lf 135252682408086) (lf 135252682408086)) (node (lf 9076798002144061571222) (lf 927840486801653812) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1121531562716496056) (lf 846773493613166640) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 52231030431771) (lf 1116991672560844852) (lf 8191210149419573297200) (lf 52231030431771)) (node (lf 13624729795) (lf 1116991671687872542) (lf 13624729795) (lf 13624729795)) (node (lf 139652943757518) (lf 1144050653250650176) (lf 139652943757518) (lf 139652943757518)) (node (lf 3260685) (lf 1044923083876270092) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597575) (lf 3178833) (lf 1153043559927758862) (lf 1597575)) (node (lf 1400995) (lf 1117018059967332359) (lf 1400995) (lf 1400995)) (node (lf 121510062301381) (lf 810742497369554988) (lf 121510062301381) (lf 121510062301381)) (node (lf 614443) (lf 138546787385434) (lf 614443) (lf 614443))) (node (node (lf 80999653353768227677749252) (lf 3473789) (lf 792723705108496420) (lf 80999653353768227677749252)) (node (lf 8781505959233624260750) (lf 1135002771930857500) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107586627) (lf 95663551938606) (lf 6107586627) (lf 6107586627)) (node (lf 2023635) (lf 1044959918052671508) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 138547525812254) (lf 140753058922600) (lf 1237015)) (node (lf 1116994424494424216) (lf 139646433230876) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 16711885001) (lf 9371972909123995729972) (lf 16711885001) (lf 16711885001)) (node (lf 140754468831452) (lf 1022438074309378108) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 2617548835) (lf 139646432968709) (lf 1153049059767681072) (lf 2617548835)) (node (lf 47834058006599) (lf 112156226453534) (lf 47834058006599) (lf 47834058006599)) (node (lf 827491) (lf 9298122895628379537484) (lf 827491) (lf 827491)) (node (lf 3277083) (lf 7674674273965792755724) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1105927) (lf 3195229) (lf 7231862348601457147924) (lf 1105927)) (node (lf 97318390292621) (lf 139646433361925) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 7896125292435443646508) (lf 1695823) (lf 1695823)) (node (lf 7584194637) (lf 126451354222688) (lf 7584194637) (lf 7584194637))) (node (node (lf 43433863667727) (lf 94560953008135) (lf 1044931881311469616) (lf 43433863667727)) (node (lf 797232803100295312) (lf 117653516058652) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14832672917) (lf 9150512897748741242926) (lf 14832672917) (lf 14832672917)) (node (lf 17114800375) (lf 124806382223408) (lf 17114800375) (lf 17114800375))) (node (node (lf 10268893333) (lf 94565516541959) (lf 7674728330355460833316) (lf 10268893333)) (node (lf 68723839311901) (lf 783720896249823262) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718605853) (lf 1144026463994478656) (lf 68725718605853) (lf 68725718605853)) (node (lf 140204310388959) (lf 1044959922079203408) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 8412490009117514285188) (lf 113258758094926) (lf 7969930296323065118788) (lf 8412490009117514285188)) (node (lf 4899528773) (lf 117653784674334) (lf 4899528773) (lf 4899528773)) (node (lf 1044961022799544484) (lf 1035940071998275660) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3260711) (lf 7674512145478718750734) (lf 3260711) (lf 3260711)))) (node (node (node (lf 79791760605869320014184452) (lf 3408231) (lf 1153049057888632852) (lf 79791760605869320014184452)) (node (lf 8707709976289488486540) (lf 6442696732) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122609573945487) (lf 963864885774172204) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523751535) (lf 9372063007504822370404) (lf 8523751535) (lf 8523751535))) (node (node (lf 5435957261) (lf 125353386082332) (lf 140750106132540) (lf 5435957261)) (node (lf 101716973625493) (lf 1117004865827602460) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 1135002771931398190) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496543863466033208) (lf 1022421580024102948) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 33537051025429) (lf 95666572099630) (lf 8191291208715307974694) (lf 33537051025429)) (node (lf 2089151) (lf 927837185984806942) (lf 2089151) (lf 2089151)) (node (lf 53332690001951) (lf 125351037239360) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260675) (lf 720657313635139596) (lf 3260675) (lf 3260675))) (node (node (lf 8486285992611741450374) (lf 1035945570965700694) (lf 8560262142076933308496) (lf 8486285992611741450374)) (node (lf 15638012101) (lf 7516979230) (lf 15638012101) (lf 15638012101)) (node (lf 135805189808295) (lf 1035941170838765646) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522869) (lf 140748226936846) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548875) (lf 3260743) (lf 8191210130727875624974) (lf 548875)) (node (lf 15637815465) (lf 126452897726560) (lf 15637815465) (lf 15637815465)) (node (lf 51132458639373) (lf 7527055302971760164908) (lf 51132458639373) (lf 51132458639373)) (node (lf 136904835899561) (lf 8486529212276024311894) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9597722763) (lf 3408249) (lf 1153049058022850582) (lf 9597722763)) (node (lf 131403519221903) (lf 1144008871808172060) (lf 131403519221903) (lf 131403519221903)) (node (lf 101553310987325458780586000) (lf 1135001672419770412) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13577312605488510795824) (lf 140752723214348) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161207443) (lf 112159112134686) (lf 999913477223727184) (lf 14161207443)) (node (lf 35737953542185) (lf 6443188252) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777753) (lf 963869283820683316) (lf 1777753) (lf 1777753)) (node (lf 1007707) (lf 936845486160740400) (lf 1007707) (lf 1007707))) (node (node (lf 52231030431759) (lf 112159112134720) (lf 8117450194722365145136) (lf 52231030431759)) (node (lf 1613893) (lf 113254932676638) (lf 1613893) (lf 1613893)) (node (lf 139652943757518) (lf 927853679867445324) (lf 139652943757518) (lf 139652943757518)) (node (lf 3244303) (lf 7674584201973245181964) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335443) (lf 3359063) (lf 738678309751390228) (lf 1335443)) (node (lf 33538124898317) (lf 126451354222597) (lf 33538124898317) (lf 33538124898317)) (node (lf 121510062301325) (lf 9371756731943835041836) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941707) (lf 1135032458745249882) (lf 1941707) (lf 1941707))) (node (node (lf 81000834017453136398098436) (lf 3383707) (lf 140748495519780) (lf 81000834017453136398098436)) (node (lf 62125695688745) (lf 927840484519739420) (lf 62125695688745) (lf 62125695688745)) (node (lf 1728659) (lf 1116988373153087534) (lf 1728659) (lf 1728659)) (node (lf 8121131109) (lf 1022408384944848918) (lf 8121131109) (lf 8121131109))) (node (node (lf 84023517438318590189256710) (lf 783720902222528556) (lf 7231916400593078714404) (lf 84023517438318590189256710)) (node (lf 12819194011) (lf 1135032458745249820) (lf 12819194011) (lf 12819194011)) (node (lf 51133398212635) (lf 1116991671688364084) (lf 51133398212635) (lf 51133398212635)) (node (lf 2089087) (lf 1022438074846249028) (lf 2089087) (lf 2089087))) (node (node (lf 1351717) (lf 927853682484691020) (lf 1153043562746331192) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 1117004865827602462) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859779) (lf 112157702963276) (lf 1859779) (lf 1859779)) (node (lf 3522845) (lf 1153024868095590412) (lf 3522845) (lf 3522845)))) (node (node (node (lf 581639) (lf 3375457) (lf 1153012774004375572) (lf 581639)) (node (lf 103915728511141) (lf 1135043454465704056) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232104501263) (lf 8486421102795223040044) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315693613) (lf 138546787516512) (lf 7315693613) (lf 7315693613))) (node (node (lf 113809185431691) (lf 98964972404764) (lf 936849888300892216) (lf 113809185431691)) (node (lf 97318457376912) (lf 126450682822684) (lf 97318457376912) (lf 97318457376912)) (node (lf 120960373522580) (lf 95663954804782) (lf 120960373522580) (lf 120960373522580)) (node (lf 17114783975) (lf 124807724400708) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805780629) (lf 1144008872278605868) (lf 8191345250811324891172) (lf 10805780629)) (node (lf 68723570745373) (lf 927836086473162782) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725718491165) (lf 1144027563506122816) (lf 68725718491165) (lf 68725718491165)) (node (lf 1153061708850118846) (lf 1022438076188426328) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1368103) (lf 1035941173053407310) (lf 8560262135479863541828) (lf 1368103)) (node (lf 5436416069) (lf 117655261069342) (lf 5436416069) (lf 5436416069)) (node (lf 61029808136231) (lf 1144026463994773580) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391789) (lf 8191029986742780477454) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1646727) (lf 3309929) (lf 855771900197453846) (lf 1646727)) (node (lf 26941189349415) (lf 136347495153692) (lf 26941189349415) (lf 26941189349415)) (node (lf 131406606491791) (lf 94565516918828) (lf 131406606491791) (lf 131406606491791)) (node (lf 7449927759) (lf 9298276032309361573990) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456911) (lf 9060614172) (lf 999903581619077182) (lf 11879456911)) (node (lf 101167217803412) (lf 113255738097692) (lf 101167217803412) (lf 101167217803412)) (node (lf 135804250415303) (lf 1026919677798383668) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956299993) (lf 1022435873675477028) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 51131384569883) (lf 95666572230702) (lf 8117396151526836600880) (lf 51131384569883)) (node (lf 35738356260913) (lf 1035923578652311582) (lf 35738356260913) (lf 35738356260913)) (node (lf 52232909938767) (lf 138546787385408) (lf 52232909938767) (lf 52232909938767)) (node (lf 3514795) (lf 720658413146783756) (lf 3514795) (lf 3514795))) (node (node (lf 3825541159) (lf 1144031962022789206) (lf 1153043564356943952) (lf 3825541159)) (node (lf 1663051) (lf 1035953265466703902) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 1144027563506270286) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326265) (lf 1153011674090078222) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 8191237152325639897102) (lf 77978150488493595035746308)) (node (lf 3020251147) (lf 136348502524000) (lf 3020251147) (lf 3020251147)) (node (lf 100344827939109294114947084) (lf 783720899605282860) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150634525732254580904) (lf 9298194958719975735382) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10403045515) (lf 3506553) (lf 882793498230161434) (lf 10403045515)) (node (lf 131404458746023) (lf 927837185984806940) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912791199944) (lf 810743596478529582) (lf 114912791199944) (lf 114912791199944)) (node (lf 958563) (lf 1022439170734014478) (lf 958563) (lf 958563))) (node (node (lf 83417800140907063963435012) (lf 9060433950) (lf 999917875270238296) (lf 83417800140907063963435012)) (node (lf 11511308769138242289688) (lf 136347495645212) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 66526963769417) (lf 1116991671688183860) (lf 66526963769417) (lf 66526963769417)) (node (lf 14020088513050675347516) (lf 1022438073504071728) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10551960982613777367054) (lf 6442975237) (lf 7969930285327948841008) (lf 10551960982613777367054)) (node (lf 11953940561512800755716) (lf 125351036977182) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 53332690018385) (lf 9298086866831360507980) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227925) (lf 6936768482219049484300) (lf 3227925) (lf 3227925)))) (node (node (node (lf 106501) (lf 3277145) (lf 855771900063236116) (lf 106501)) (node (lf 33538124849165) (lf 1135033558995271782) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886822541) (lf 94564040310828) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958059) (lf 138546787516506) (lf 1958059) (lf 1958059))) (node (node (lf 112711552868493) (lf 3506559) (lf 140748629737510) (lf 112711552868493)) (node (lf 62126769446957) (lf 1026919677798285340) (lf 62126769446957) (lf 62126769446957)) (node (lf 14564352197) (lf 7896125293534955274286) (lf 14564352197) (lf 14564352197)) (node (lf 7852564533) (lf 1022431474689376278) (lf 7852564533) (lf 7852564533))) (node (node (lf 963853893275631750) (lf 918828890909671468) (lf 8560081973902582349860) (lf 963853893275631750)) (node (lf 12617859226) (lf 1135033558256893980) (lf 12617859226) (lf 12617859226)) (node (lf 104576584816600607743361050) (lf 9372062981116543303732) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14093884496544902398014) (lf 1022438074980466758) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88255274414891845003001860) (lf 112159112298572) (lf 8191291221909447508030) (lf 88255274414891845003001860)) (node (lf 127007486173379) (lf 113255738097694) (lf 127007486173379) (lf 127007486173379)) (node (lf 107598678076773038304280644) (lf 1035940071327137868) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178789) (lf 1153029266142167052) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1630343) (lf 3490145) (lf 1153018271562596372) (lf 1630343)) (node (lf 130304812916909) (lf 94560953024540) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644899552838074382) (lf 9371864818334892130348) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484325) (lf 1144052852273938528) (lf 16980484325) (lf 16980484325))) (node (node (lf 7600842263877932630150) (lf 112159246352412) (lf 1044936279357980728) (lf 7600842263877932630150)) (node (lf 33538930286613) (lf 139646432968732) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232775720983) (lf 95665028595758) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023655) (lf 124809335013468) (lf 2023655) (lf 2023655))) (node (node (lf 14563942553) (lf 918829990421299246) (lf 8560081975002093977638) (lf 14563942553)) (node (lf 139100905971885) (lf 1026915279751708702) (lf 139100905971885) (lf 139100905971885)) (node (lf 16913244364) (lf 1144031961552699456) (lf 16913244364) (lf 16913244364)) (node (lf 141304359002361) (lf 1022439175968505948) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 10847144904496058220550) (lf 1117005966346223694) (lf 8191291226307494019142) (lf 10847144904496058220550)) (node (lf 7047094345) (lf 125351037190174) (lf 7047094345) (lf 7047094345)) (node (lf 108202919607636519910162470) (lf 8486466157483194499150) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3522861) (lf 792721504877281294) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1646725) (lf 3457387) (lf 1044923084547358742) (lf 1646725)) (node (lf 26941189316623) (lf 810742494416699420) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125297806) (lf 94565516967980) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449731119) (lf 1144052852273938544) (lf 7449731119) (lf 7449731119))) (node (node (lf 14026940557) (lf 136348502523932) (lf 936856485370658884) (lf 14026940557)) (node (lf 16577454265) (lf 113257214492700) (lf 16577454265) (lf 16577454265)) (node (lf 122609976631447) (lf 1144013269854847028) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775325369) (lf 1022413883576811558) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 51131384569869) (lf 1144009971790233646) (lf 7231970450385677025328) (lf 51131384569869)) (node (lf 1441187619047702584) (lf 1144009971319816222) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 52232909873183) (lf 1117018059967332416) (lf 52232909873183) (lf 52232909873183)) (node (lf 3211529) (lf 828750301762093068) (lf 3211529) (lf 3211529))) (node (node (lf 7046766629) (lf 125353251864666) (lf 1153043565162250332) (lf 7046766629)) (node (lf 6107521091) (lf 126451354222622) (lf 6107521091) (lf 6107521091)) (node (lf 57731273498665) (lf 9371981930616901648462) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440961) (lf 8191102044336818536462) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597573) (lf 3408207) (lf 8191327224318187470862) (lf 1597573)) (node (lf 11611234443) (lf 1035953267681312868) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301387) (lf 9297942734051098345516) (lf 121510062301387) (lf 121510062301387)) (node (lf 893003) (lf 125351037239386) (lf 893003) (lf 893003))) (node (node (lf 13624369291) (lf 3375485) (lf 1044923084815794202) (lf 13624369291)) (node (lf 8781505959783715651750) (lf 1026916379263352860) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912791167120) (lf 9150395804158429397038) (lf 114912791167120) (lf 114912791167120)) (node (lf 974931) (lf 1022407285298987028) (lf 974931) (lf 974931))) (node (node (lf 10268876947) (lf 126452897726494) (lf 1044956070567280732) (lf 10268876947)) (node (lf 16711622825) (lf 126450683084828) (lf 16711622825) (lf 16711622825)) (node (lf 14564384969) (lf 1144013269855109172) (lf 14564384969) (lf 14564384969)) (node (lf 141304224653533) (lf 140752723509296) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1319056) (lf 9060614208) (lf 1153035865627951152) (lf 1319056)) (node (lf 125907840344261) (lf 138546787123230) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457348688) (lf 8412679180088710447180) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211543) (lf 8117360102938608271372) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1155205) (lf 3440987) (lf 990879888884596756) (lf 1155205)) (node (lf 90673421238057828838834188) (lf 136348502524016) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707800064226900869260) (lf 1116987273641459756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1071986468854513834) (lf 125351842578528) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 918828891447050372) (lf 2013495303) (lf 936845490254381104) (lf 918828891447050372)) (node (lf 91880723694654925561987088) (lf 1135006070465789980) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14161584277) (lf 927837186790375470) (lf 14161584277) (lf 14161584277)) (node (lf 8121147479) (lf 1044959918186889238) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972893719) (lf 94566926254124) (lf 8560118002699601379364) (lf 5972893719)) (node (lf 35738221977629) (lf 139646433361948) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725987057755) (lf 112156629106752) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304358953151) (lf 1022435876628267088) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 125906229436579) (lf 1117004866700378188) (lf 8191345265104976052286) (lf 125906229436579)) (node (lf 8486430125394151096454) (lf 113257214492702) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108474179749) (lf 1144026463994642508) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309861) (lf 1153042460281896972) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598023) (lf 3424613) (lf 1153029266679037972) (lf 598023)) (node (lf 130304812884109) (lf 112155286552604) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609573945543) (lf 9371873825534146887724) (lf 122609573945543) (lf 122609573945543)) (node (lf 16980484269) (lf 1117018059967430756) (lf 16980484269) (lf 16980484269))) (node (node (lf 1140973581) (lf 9060433948) (lf 972880884343177276) (lf 1140973581)) (node (lf 93091568025198314593337380) (lf 112156629106716) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151126) (lf 1035923579323858990) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528305946681) (lf 1022408385884373028) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 50029859659795) (lf 927837189810274350) (lf 8117423167627042734118) (lf 50029859659795)) (node (lf 69823350956079) (lf 1135001672419213342) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825498701915) (lf 7516930112) (lf 69825498701915) (lf 69825498701915)) (node (lf 17249059068) (lf 140752387334238) (lf 17249059068) (lf 17249059068))) (node (node (lf 11745419427) (lf 117656670388310) (lf 1153042464174211142) (lf 11745419427)) (node (lf 14564270279) (lf 138546787336222) (lf 14564270279) (lf 14564270279)) (node (lf 131407277777063) (lf 113256140849230) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211569) (lf 936836692953399310) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1384601) (lf 3408241) (lf 7010510428015306260502) (lf 1384601)) (node (lf 91277957943850287122169894) (lf 963864884028997660) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750412365) (lf 8486529189186280128556) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718415) (lf 792710506875322380) (lf 17114718415) (lf 17114718415))) (node (node (lf 1204243) (lf 94560953024519) (lf 140750643003460) (lf 1204243)) (node (lf 16577454231) (lf 117653784674332) (lf 16577454231) (lf 16577454231)) (node (lf 135804653068439) (lf 918833287546896436) (lf 135804653068439) (lf 135804653068439)) (node (lf 136904835801273) (lf 1022431475763118118) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 34636696870935) (lf 98964972765236) (lf 1153024870511509552) (lf 34636696870935)) (node (lf 1597507) (lf 963869282075574302) (lf 1597507) (lf 1597507)) (node (lf 69825364418591) (lf 1144040757645852736) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326217) (lf 936836692819181580) (lf 3326217) (lf 3326217))) (node (node (lf 11342766245) (lf 7516930055) (lf 11342766245) (lf 11342766245)) (node (lf 13893198019) (lf 136347495825438) (lf 13893198019) (lf 13893198019)) (node (lf 62129454227529) (lf 117654187360342) (lf 62129454227529) (lf 62129454227529)) (node (lf 3547567) (lf 8117360104038119899150) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p40964 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b4e1b5874ea5a308140ff85c2a59f16b42d881e6a433486439948738ee621cc31448438ede210a966c6510a864b2e2ba870d25961c5444f8773107622b451852cb8aea0fd4339870d0d2a1a64399849d0a614b26451883c87f70ff41fd8034893b127441e52c78062058a962c6ab0717027c1c5811100694b0e1aa865f04c54b062f985d4a57f4a7445952bd8d3e1cca95dc5af0b6200d295cc6c30af61cca40cc88510314ade324848107e2029420b52b58d164ace45088a310fd4ac6905887c8fb3192494d868b0fb222bc43e52af8cc24972956c3f30e1a4aae458876d107a22b43b9889f0a861c5434c8530a553199c953c70d0e694a9615b868ea547196431f52a18b56195c2e1529f8eb643ca941c22305451f7694188ac8ee31dc43ee52958e1a084c94a529d912621a2931c35524c54a6e10982ad04fd21d643a8628a5330ea42ec529781ea0b3a94ac35f05561cec940827ea52718a4420888510ed4a4638785470a621a6438c528f8c42189c347827308a94a36319862b0b851cce3868732a5171b64319928989561aaa943c531082e20ec4578814a50b20ec941c8af113d1f6e44287daa5031f6c44288b4a4ff0c5c03387eb0ef721ec3bd527d8d56043c183527b87060efa93cc04303fe06a40e4527781f2068a05cc03f04aa02e2085c10b0d5549d636c8136833f1b5c0cf526f87ba118424d44e589ca13ac3555103a4de440c1e4910aa4e749cc85c81fd218d49ce0fc81fb21ad4466938911907ae442a938c3d907aa4442937c3cb07aa4402936c04102a20212935c1a9038d49a602b838707f20ef2933c45b093149962d585af0745498e10081ff04c543d687a83c9078e43da87ad101079e43d2930c6590c29497e76883c91da543f692f9107078e43f292fc3cd07a643d292ec21d0c7d496e33d925987f218fa92bc1fb03ee429a92ac05504060212929c109024949460848151024913ee27d84f50d55493e1ee845f093d493602b83e10109492e89386872225492612a82d0a48f43143a290c8a48b04440b152438b5a1b3c355524184b648b291fd22d017648f63308262a46303cc0cc522f87d61bec30c522d807e02e23dcc89d0f7148ae0aa81a0a45308741348263066e024407a80baa44f195c394521b87d6021290bd2050b354826457884e893b1db44584497892e01f424e520788fe167a36fc6df17ed396615592068b8316ac2e04dc78f42222c3c74cdf8db21aaa518c70d0ce60fd4399869f0a6128be0ae921a8ffb22e41bc87698ee21ff236fce6d242e39647358b330dbe1cb4914922a8dbf39b490b856d0e1a1b7c41e876d116248bc39c86751b8e489a36fc53b16661b7c7348e6d242e3964735856d0e1a28bc5198cdf09461a7c9048a310e5235ec0ce83611d961cdc45687730fe6213c1bb83790b3e16740a281f901d20f54033877d0ed221bc30290e524431bb435552098a763964735856d0e1a35ec1a18c89043a0cdc0ad922c99bf2ccc73692170ada1c3466f8d7b068648846445205a416213a66fc19d242e39b46bd836121b615b46e388ad0ee61fcc66f4dc78e1a48149184cdfa1b635ec29d8e6d0e1a0de41b28cdf055648246444a31966628c432e865f0e3e371c64490e7014a3ebc07980c0a4572ccc396865d1b8e06742a590e0a453197c64483431af5488629d9209843a0cdc0ad85331c6539662b6870d245e48a472c889f0ee622b439c867524613966386922b2412322491087190e361ad435986410ca234a472c8dc72477070c91cc5ab0742172291bc6b50ca648da914c70d0662088c10e8cdf191219d439c88ad0ee6227c914523786961c5a914d22b2411485e73692291cda1c3490b87730fe6227c91b8e6b24560cec38c871b0d6a194c6948351191148de1aa8b331af6067464492070556337c1b290f30e4643b42a08e32a42f22b441d8e6d0ada1c3439b87390d3e188c33a8cdf04460d9419c815b242d48d6391875ea42f14e471946df9cda485c36f922f86b60d8c913ccdf2407088c19846dfa42e39b435d856d0e1a1cdc901863106621b7c7195203a42e489c7358e6d0ada1c34396853b245e480c71952338cbe1ca290bd2271cd639b435d86db1af61d840ce8361242e43cc918c36519bd48be458876d107a48b62aa8dc7243638ca913d2272457153459952279cda1aec2b6870d244e227c3b988ad0e6e48a61b08d7aa44f1ab4736870d24421c62912c3e70c31488659983471af5487e386883b107a1dcc3b6889f11621c5430e8732a43b17c437246df8db648746e3921f06ca337c736856d0d761c341ad873711621db441e88ad0ee6227c42787f31af61d842ce86df244239ac911c65d0aaa1c9a910c6ad24121c54644861f043a14d40ad83368dbf1aec386833b242e0ddc73586df0e31487e2a08b32a43b39b42b6853d1cda1c3435d835b0e6e22c43b6883d07e6480c29a521b87e614d290cc629116221d64518874a42f1c3419d835506a632246948311241d485635686510e2d484e28986bf24231ac418886e6a41f0aac33a835f06ea1cd4906c7f3241722bc45652098ca61c6c1a78b32a40f0d0c1bc52058cea1ce41af8d7aa40705745995201868647fe052817a833f16b433e81e50bdd06760ce8079033d47f63698754a3f7158c1f883a908a1184e03c807f05a1184630880830c25) (ReplayFast.packedGroup 6 0x169c2dd53d980a24f6295ec05125794c5e3409316a4eb014c93a40b981ea02e2968c5ab25a149ee02b927aa587087496152b98ce64ae2935c1ff24d549460209250a4a70104929522f842248ba9f5c0912481079e02a81e68783015c1e043bf80ae0efa1dec05707790f0e02b83c2838f010c0e340bf807e02fa05dc03f017506b62d881ac871b16bc1c641258082049206bc05101ad036e02880da8bdf16b42f7413780a604da06cc05101b1034e02880d281ab014406a40bd807e02f2060c03f0181170e2d585c28b8f16ac2e345ed8b5a17b22f5c5ad0bd517a62d685e8838b010c0e241cd808607320e4c0430391072e02181ca874701141d152378e1648da2e2c5ab0b8917262d585c8a7bb01449ee53bd80864ef2967c055259d499602292649f2708d41188f92a7d3034c04c93e7813618fa9f2d3e527ce32c41568c40a7cf0ac415b8c1ea7cb360c67382ab191d4f8e1e085af07121aaa9f0c6ab02264f7a259c63b0452089c35584b1896212cc01a53df8c7618e405092baa7bb03c422e93d8a7b71a9438053d9813603529ebc22306ca0a8a9eac64f036208ea9e9c0570a094f4633886c10e754f3e2d8863b039209929e2c3f108fe11528b1d01104ee458a9e0c321278104ce09993c4a79b1b2c290870499c319d43368ce0a6cf00b42009366a79712ac26653c982ae068a9e3c4bb0d554f162928504a7874d94017810d03ce0c2a9e0c31f01094efe856904105b243529dec06d004a07229ddcf7b206e05cc87653b9a13641cc0be8fe0a76f00840118162a76b482c42d53338b46228699988a0a7671acc32587178e161c5a9d8c21d04c94ebe36392d290c30d8443047d3910a1f4a9d6c1651d814eae020804305e14ea6848903102ca3dd29d3d20d06ed1c663858718a74b41140b28f88a747091431f53a180e2068a9cfd0451f120594850539d894a15c42994823910a208a9cdc5710e654e667bc816521254e5e455876906e94b76221898e90c31c2c96e87168fa306c43e847e585be218444287e48fa31adc2d3864f0556084c19e85b90476217c44987d090d30aac43453958082010c9c9c31d05dd4e462da8f60a71f07ac7805371a6e2019a9c6c06726e202ba9c5c07100ea0b1a434c21304fd20ee41d88af109e166a410c869112620829c4c5210a054e1e4428860a70b14fc2af92d48f17012444d878b01954e0e02480cb06c603329c0c66d0ba51de6445877900cd4d569aa8066a6bb019c9ae81b2a6ff49e4184537d8d66192c2d382ef05da06bc19d85b90e2e4dee42f889311494de614281e68f3b226c3ce537790d62102965c53f25954dd6225937389b227123cac89d0f294dc63c18776a6df04040974ddda6de156c2ae855f1bb94dbe9b78def0ade38329b7c5710aea374a9b6cddf0af637fa9b5ce050ac637929b4c5650ad237429b3c3c108f54d960298055061530b619f8343185920d64458834a6c7226c3c54783913a1e0a9b0c05300aa0c229afc5290e094d763dc8776a6b703ec0d1477b80ce1dec41b5355a6aa1de29acc0f924554d5e41a9355911620aa3ddc88b0f754d4e0788084a6a348341ba534f82b202129a6c5210a0d137e09e814509bd4d2e1858305021a052c09b53498a9a167a9a3c0fb0342020424f53458ca60d1438d52d38d024b4a9a1c6cf0cf21d3a9a0c367066120c64498830904b2164412486b910a21aa99fc2ab05014cf634582a9053d4cee252855b0a614ce607e84a1266f020c1685335833a3b72999c8a310a14cc644f881d915e207294cc5a925314cbe360866d0e654af607780d49a130ea42e94a2f90ae4af239cc73915791db62f9868a8e732e1c67983611a5e1ce432f8c2b06864cba39ccd090e1a33cc69786670e7222c43b6883d145e4cc43964a2f8a7628bc68b533199e60cec1aa8c2b170e0d84697932f8e1a199c15b87fd0e714cb6309932b841a0c9a994c4fd06154c9e39693258c620cda991c2ab06f14c861fc843aa63f0f9c0424a2f8aaa34045178abca63b1dec033531b841618623f6c84d0fd94c6625284dea62f0da43a953158cce4c12989c7730e654c46333873290ef21dc314530f8da21d32986c70b0d861cda948c76d114122b6240868e8ee7151c38788ad11621dcc3b6889f107a4a4430f871aa5571c3c1f9865125554c2e111863ea6130e8421d53058e1e215c98292bca60f088c1b48330a60b20ec39987730d2a227c38a5303861a0df2980c8af10754af638785350a66188c95e47399a121ce41b08b86a5ff1c8c89252fd8e1a1ce297dc07d0102066a97cc4870b3d4bde1dd819ea5eb19cc39c52f39a3a2af42a08d16a5e3067489252ef8e16194c1a282ab0e364bb61bc92eb9142228c3fa5209a412207242bc70b115a22c43b9876d113e20f4975476f8ede215a975c5350a66187c34c8714a5d3067488e52e7821a058a972c83b0ee64b86427859ea5ab194c96a8732859b12b4257803485930b3403d82c89a1334249708d370ab234461b391fc9a134b9468892e11a6e19fc684856f1a2d4b9668b8b8725c234dc36885590aee342433f92e386ce1d52970cd170abe347296fc83b0ee6142e43e868e8a0b142c353850487ff10041ff8034a5bb1f7439ac70d0d8219b439a52db841e185a2ecc5a90bb14b662d6867b07761b542f752d787f24aba96ac7dd0e35)) (q (ReplayFast.packedGroup 6 0x30f2a6dc3670da60ccc198815b0c7614cc25186aa85bf06c416f54678e321c5419d8653066218ec10e822704522514a3354d98e321c5419d86530662087461e54d786ce1b4c3a786370cfe0ce49699415195a35340ce80c71fcd53563258653190152be34083690ea933fe67f847f1a0d364ea5785350b0a364aa69c4b306615346879832b2141533e1a390e68ee31dc431454cd8e2a1f7439b54cb89660cdaa30c67b28c152ce35a8653296553263288db8a98f1b1c3a854c5811e00d2a61c6530e29530636485eea8671ad4a1954bf82ba2cf220cc38f083152f635a94bba43e28baa5cc1c30b8552de29d8b15074252ac2e481c31a2952d61eb9354a9670d2c38e535789224d5c28d53458cee4d12a58c5f10bd552be29a853307e612946d14d9387ea0fcc6c954ad83861722a55c34d29531ad438c4281818e19dc14054a7818e19dc9e254a58d5a4ffaa51c63d04cd528625285851c35527e1fc8588a93b01eca4dc07f033552662f885c29a6318c41984c8f9a620d341a48c8e9a6334c41a78c28a92f01f41d152c58a82447292ec7430e7e4b1492e549580fa0682a49c399099152463b78896a91f01e4250425d84ba18faa46c7950ee9522e0e194898cb61722a43c3530e595216341863ea90748142ce5355a6aa1242a40c3610e6d51fe42188b70e6d51f635d86ad28b151ee32586b30e2951e61b08533108a210c98087b5116e213c0ca932f25fa167c06186df0cc611f41dd8474a8ef026406d5475843a0cc2a39c33928e3089ca37c229059951b6049922ca8d70ce4a34c63b044e08a4a33c2cd0d5551960dd8262a8c7151429a5461877611c2a2fc60927f5517636786790e99516e32983450e2d516690f85310c3e188c38a87dd0e65515e289859ca8ab1ffc415545390a2213c948920b0e2a18743995451a41614c43118732a3ff14f40ae91fea89f17c41d285e8a89b210c299544b8a1e1b8aa24c7dd0e2d511e33e85e8a88b03c4151544387060ef29f6c54927fe11fc9f688a8a88319e436783df07da17a2a1fc6790d9e17bc2f482050c3550f61c7943b89561322a1cd1132212112c7f35437821a49d2a1ad2c90a6150ce1a6871c8fe30e443f88066a863195c393542f9a121b8c417888ca85b446c88484d920f10e7e32c839f0b8150ae18682eaa853195c2e05427812e034aa12c5270e09508e948888ea843084430a541f8d5e17d4372486d8422186222bc3f5094a219c43692c9104a20cc29c845702fa138aa0ec7770f92074aa0dc4dd106220faa0cc1510249505ea078534a82b025c06d541382160492a08d12722361b8486c540fa50a1c723cec1310f3a1daa292c6cb0a4a1c12984c6592611503632e8726a817025c06a54098d02501e363874ca80b14f41f9887aa8071a0498754018a7a4f429ffc54927fb194438a53fb8cb20e842e053f9a50a1c6244ec47f11394fde328854327d24a1438a53f581e203629f9c65d0e514fc633f930ea7df13a429553ed8ede166a9f4c4a50a864f461f98530a79f081c0e6539d841e18529c6c3f50a614e160ae938187e614d2161c7770fc20b0a9bec5130dc54de61078618a6df1b1c9b3c67f0e994d2e07780d8a68b084c43744738c6a11ca99dc38307814b5601b938ca55b1c2c9be528f8cee4a3a943c70f250d4a6e38592d4a52b01449f452678b564f3a931c02126cd49263859384a47f4d949a547d9855a1f62907c03f247d47ee386920e9a131b146844a318cea4a52457c6452559228e2ba8a30913b19bc8fd489b883e499a449c70d27a12246025936e911716a49c0488580aa4de2441c70d273921ee387933a90f31c2c9a248778cd64a6a438c65f24c52196048924490bb03d492445d78b52175a2dbc5a70b6d045e01c81168ba716a42e941b5807606d20dbc03b036d06ce01d81b2872700f41c94391807a0e421cac03d072902ae01b80aa815b00dc05640a7806e029a054c037015102be01b80ae8263012c098412f809604ba096c04b0259046e01c811a8193012406440cd80920332065c0490195075602681d483af01340eb41d3809a074a08ec03902390e5e01e8396837300ec0dc41d9809a076208cc03902310eb602783ac875f013c1d743ab809e0eaa1d8c04f07611cde38687368bab16a42ea47cf91461f3a3d5c8a30f55205e451881690b3228c42e482f915e2192407c8af105d1ec645787b08ecf21ec3b347c790f61f1a3dec87b0f791e1e43d87868f2321ec3c8480d90f6203a402c88b10091f1644587c48f43222c3d0479791161e5a3ffc88b10191f9e3ff87e68faf1ffc3eb47b58ffe1ed23d7c7ff0f5d20ce42c88329037216440d47b390b21eca3d6c8590f5921be442887690bf2214441484d912622423f1c8930fc52026449885e8fe31fc440448478fe221c241cc7f1107120b63f8882c90271fc44094803909a21ba3f0c84d0fc11f2642687c88f7f21343df4765913a1d923e0c89d108d1dfe44e88028efb226c3e0462990f218a2033c77f00cd1dde3be80668eeb1ddc033476b8eea019a00bc76b002d1d9e3b380168ecb1d9400b52c18cca16a4960483d9162228c41e8538a5eb1c3497a47158e161c5238ec70b0e391c6e385871aa42b1c2c90a473b8e1a1cea29ac70f0a6914e638785388a631c3c29845338e1e14ca29bc70f0a6d16e62d385b88b77) (q (ReplayFast.packedGroup 6 0x547612881c6aa373a9c16d8ef2aa2f0d145555511869a0d0453c550ba40a167a719c6cd1c6553d61d284e2a9e70d3ca6cc6530e3538ce19b8dcf8c761aaa6c9c7dd0e3528063ee871890e303cc060479f8cf6078c2f7430f8f2a1e7a13dc27b140227f4187853b162a364c719871f0e46162c2c686d929a6532c2598d5f0ec20d6c1b2815b1b9e334445888b711721eac3d98769032639640938c6f10e2345419f837902f652de15480a304cd21c618e830905d621c496781a90d560e2c0f394798cf618faa35c09102c54e1604b8162a6af03ac0604e339b2609ec58a830f1c72357c0ce83611b9e43cc45c876906ca334472c950718dd364e13d830f1c66364c44f920b1b9d4c960be8fdc93ff0d4c9928728861f536418749fb88fe368a187d3570b1219fc13d8e011c4638cc71b8a0113fa14ec58a8d93068e22a4455876f0ed21674a2b850f1c6a1b1c9c2874528d609ec71b8e23033a364c45587690a763804454876f28ae38d42ce85150b3e0f543d6889f0f6216242ab83f9080a2c541a3844713f627fc4fe815b247e542c0bc817b06ba028c0738cd10922480c0ed830ea70b1b1c3a7870506b60c341bb535784f616146f086d109a6388c7198e37140227ec4ff89fd0a76067458a8d930aae0d1c45388a9115612ac9c387ad0ede1da42ce859f0a1e0f5424293570e8a1d8c36d86ab096616ac19c8e2b02b6192c3598179022a050c266851b071e20dc2dd85b703ee4c729abc5851bc21b449698edd19a20d7406390f31cb23f9c3a58c6f01b60ff49574e3384f6357a6e7ce390b1616341b0932f25fa38cc33a83bb033e33426c9ce37162a0d1c29d855710f21c6c9d98c6f0c8252dc7154a4b8d5a1c62523c36729ee53ea520c36706651ed63c387988ce301e416745d786ca1226111833884f7545c2c684470b16134c52093850a76364c3b087230db61b2c2aa827b29ea53cc34f83610e6e22dc3d9876f0912175a326d31d2a21175e29a819503260fcc6dc859f0b3a0f54071813f26ad09eea8b858b1b261d843658a410e4609ec244c15b02ba23bc47694ca84f74c044278843116e21143da884110d6545c2c59385148216346c987230ec21b6c36584ab0aaa0674269870f0a76546c355859f0b3a16b42d585a50c7618e43198ecb08fa0f5436f833128f20d6c1b28a4714962cfc6e78e63032a064c674833f07e6122432680c3027e19c469984750a3621bc18e83a5106e09ec764931d03fa175aa8dca1114263944a69836125fa0d9433a8cd69b270674a8b858b0db2364a3d4d3010f51546635d8736a8f30d8439b869f28f1545e52094d986ce1b4ca6c872306620ccc31d82292a2b49143554a45860e0c2c1018a44aa2721542cf5511906e146aa83c65f06aa1ca2a72c6c30e6d52fe0f2830aa9430d84a8354678ca21c6a9e1c10d026d29169e181e70056058a520d467148a2904a5f853b0a665284a724a45948a519e2c586d928cd536e34f86230a61519e3af819d1b273b749444a45a70a14ec1b38a4502b6057419c821d04462a245518cc586ba4bba522ca41270a14ec6c985350a66101430f83f50d32129438a88a90f5a1dbca6d8a4506760d7466287630db654442c28e09160e16742cf817928ce05eaa88caf71bd24d240bc817b0b3a519e1ea814301ce4d5a662d4e729f619fc6624a458a76290429984a306ce1b4c0ce8ecd0d5529069c2853b2a061d8c980884f28ce393c2ce859f07aa29045228a430db61d7c3a287410e7a21143b487b50f5e06742ab8b3d080a0574a85835d19ce088c9018339067605e40bd81150286028c07395110b12386c91f844707f2076c248830f9056209c3cb877926c6544c08d82d3061e0d641be8661255e0aa49335513801604ac0668190aa23143c5208a4509a612ac28d86ab2486133441b85ab1cd60e7498e8e612a1f07a42fb86151db5542e76681930d56049c25583070b120c3418e83f906ee4abc647550986ba084c14054678a764e144219503115221e43af87450e821cf4980884f108a1ebc9b294670d6a1acca8493c70d5612ac2c4855707f24abc5448c7702ba4d2423e950aaa1b0c74176550b8a76155c1fc92af151232041a3817b0cb2028c21f55098b5618ec6408d2306a20cc2a83c8b711524bf439b861d2a0b1a5438a5503a9b2162c25586d9033a3b7435555018b1253fe33f94fb8da60d9c3a754f78c6e0ce2a34c35319e14e16a7d9385108622dca348d850b1653dc2c653858a7615546a0938515a153de99794f6a9c71b34a7154fd863a4f32a7dcd8328d236142c5875f0a7612aca7d54cd8d765332a7dcad1033a3b740ae8857265e35eca7cc6d70d5553de6bd83bb033e53ac65654f58a6614c40ae83f315c953ce6e79385167d53c633d86d5077617a2a77c3ed0c3553b60d886b70b7153ae1b194e98cea4bf2a73c6d325a5539629d8d930a6a15541fa8dfaa9c70c7438254e1863a0baaa6fc21904cd537610c82a2a9af086431f54698da60d9c9b294d729b226746c1872328d20cc2a6cc3670da61d3c319867f0d5612ac2c454d78da60d9c38894d70ec61b6ca6c889f11524c043d6876f1ad61c4429d855729b62b44202833b02ba4d242ce817902f614cc29a83d50286039c25283f526ad536629d94d90d6a1acc6788d75063a16ac35584bd05da0cec1a8871b0ca6) (ReplayFast.packedGroup 6 0x567438a55b18bfa56be2dc94830dc956b664a8aa4ab5312ac29555958bfa16daa41c859111d32ae0ab935a992b32549ff86952b2a19142a4871b0d6a32aca418347194d520ea418a90ab2b199c2af88af0e65538e0d78c9b855209aa64bc7d71111183e32c843b0886170407b860f0c1a021264ac6450cce538caca833b2b521c5435986b5193632541d093fb0cb2183c2e48c970abe4c140ad9587038a56ae10e8336ab53538c2a68a912ade2a4aad3c5f30b6d567e42f868aab2b1c6c38b854d0d6a2a42a71ccab29071c443978ccb8ebe538a661c6cd063a0c1a655d48306b619143338cab1986332c2a4871b06762a6c1988347069e08746064ccb99961c6c2a68a9499970d6c19d8a9b06620d3c10e8c0e9957520c1ad86450cce32ac661c55f0a7e4c1438d815b06760cca655d59f0a42143c32286671536153438d871506760d1c34a86b32b4e332c39988b70ede166c23e8483192e32ac26284b92b2a330aad3c4c31956325aad2d2b10e65567e32286b52ade1c542a68a92a907567ca4155958b5656549fd54838a1e1484665866729064bf2ad1c76f0b39330e66183f9153e10ec1a786611831568624385490b3532ae17686ff27f632aa665c5651995567e2a6959d8a7e2a6aacdc3a1099d52e632d94b8ab331b7c7235597892e1284078847aab2b1bcc355559385b206ca37bc6ff0dee0be42f55591821e1aaaac7c08f01d648b405d954301a656361fc868312b9562e0a392750d55562633e829e8ed755ec3b554c18c5618d421f44458c2a530430d443d888a18bc21e44398872109431f5587844e0cdaac2c7bf100d560e2e681d4ab03196c2e1557b8efa074c13680d2a83b18c431e8440a32b0fac25047ff8df60c9a3d2c3ed0ffd11e640987a488e711cc23c47e18cf21d52160c7770fc20b020e8c19d03a24492802c6190ea701fc29541d183a21d4c15894e70da64d9ca0e856b283a158c5b44753833a1d4ca73957a8ea71d4c22381d128ba0f0cac0849f01fa03c48ca844f200956063a984832aff06748894753833a1d4c202848729ce55ec8899547219155ee03e8083059e4322aa3c0fd0941385603c852a8ea706740e88e150ea5526e21784a0a6df03dc24f4e15a19203d470a91130b2e446ca7382cf010601fc107820d293614aa70acedd29ce03d416482cf2ae6091c041867f2ace12823a9c19d03a25174aa380dd091a43247c4911301be3f9c3a982cf2ae6020c03f820f040208349b784630a56449c85b90d92212385488d5547833a0744abb95471f123f9cabd81850316428483c810d29ce04dc338c07f0ce155ee044957aaafb04b400881d2aaf7032c3c68783015608acabcd4e70591551e0ce8f8901de1d4c1678201040e083c0f482c90456067489390af216e551c3c280ab010e034aaa3c7bb0f8a069cabd549b8d8e1c0a3a9c68105161d4aa0eccbd0ace2d9a70ac4d50dc2173470a54038da61d42987c3e10785331e0ab949512b1257e31586350881257633094d692b3055c29545258be638520e8c19d03a2500c9f88cc70a4a0af415d82b1222644941d8924b0906122c2cb8211040a082c4ac895d2236436485b90af034e55e4a0e4525998e0744158940327e251749879113224a492c241859712b6257c88d83ed0ffe02142928618a61f331c0e882b705624c3c31a86370c56500c9f8945d00fa0aa4889924b0906121c30a8c11196a02dc21f85bf04c9331e0e882b7057a0ac4368875128064fc424b8405224a331c24f80f101ee3f9c7c4808901561e049b180c90ad6551a663d12507d60f741f491272236141438082f521b21b84669855d198d4d1e041807b093d1ffe37f861883a3500c9f881d12ae64d1a0e8d4032aee074424687fe83a3500cabb949b03a2121c3ff478b811a1e2aa4dc4830fff526c88941d1a80655dc368875103a2526c1d8d1252226165489041d1a9364494889949b059208ac269848b0b2e446cabe82cf01ea03bc7c48fe7006e012404480ab0f0a1e043ff93630196551c0c5907909e2442417a82fd0762436485b81d12af21de2abec1e9041a083c103820121b2449c85790b70076069c02695790eea1dac3dc877d2af706d42f981d6aaf305042619044a93703e4a4d82ceaaef0674864557581e64f22a9ec6452a794d1e9a390c8aae703f424f957181060b3aab7c6450d6a0d0438b556d8dae19f40f285eaaad70df4345885f0ff155a632f872caacf1084218863eaacb07d401d804b027a4c72ab1c21107da1bfc30d55618dc20c52aafc4b70d55557623180d6aab719ec36b85eaaab3040408c55578b7e186aaaac7850155554e08b800b014d0bee17d86aaaaa3040c0b2811890971e44425554f812202eaaa6c09d02c51ede0eb877d0f6d552e04480cb015255263c1878caa8f022406655458f920762aa1c08f01d60352aa0c6a5061154fe10381c8aa7b4ad438a547987fe51e2a9dc6cd060954e62a1854715bd04be3c787a1025d4c7e022931e80274c7403387a3102604c400983aaaa6f2134372547d8ae251f2665c55f199554d635f85130ab61372a99c2cd099954c69bd85b6aa5f038485f552d811a032aa95c0e31fad54a60f681d8aa4f1554220552581c61efc3bb46078eee200c303488b8d821cd495f888aa6770f6c99d55238d821cd4a0f9521909a22caa8fc1a70365)))) (q (q (ReplayFast.packedGroup 6 0x20ee54e8a910d4e128c64a8aa90dba326c553953515321afc289942f10762a5c92c859d10a620c4426960b09b9496635488cb119a14f454a94710cba496241dca931522128c36e8669090620ec29e8a952c0e1974afb86e306aa225453a885f2bbd20ee41d938ca85f1afc36e867f0cf22a5ca178aa0aa6b12ac54852e395221a9c64a92e31551326e36d8a9d15221a9c2518c9515521b7438886450a7e1c5444f9301271a2a5c33f8c9b1532549e2c2876327e1326e36e86450a7e1c5445288312c2a5824a9a4a918dba2a6cadc8a99094a2a4455386451936549ab0bd45b2566577a64dcc9515521b4c64d56158d7e14fc28996138e2a5846a1186e2993732545548a9b07ea2a5c33f8a91154e326c55295b915321afc32284a50dba2a7429f85130e2a2294418884d2a6a582e3719609874a17c42fc85e91541326e5488aa70c8a56e454c8a9b192a2aa464d8a9d094a1b742ad853f0e2a227c980853302b62902a93ca9d0ab614fc38a92850a61326e19d8c9515521b1c5488aa70c8a2a6cadc8a99094a1b7438b889f26022a742ad853f0a66056c355863b153f0d9c19c4a91992a2aa45498a91153e1b1ca838a7505920adc78f86aa953f2a4454d95b915322a742ad84a50dba2a9435f85131936489c54f85fd0dc6223c964940127e62a5264dca91192a2aa4549835514ea0b2415b8f1f2b792a4664a8aa9152656e454c8a9d0dba1d5c55286bf0a26326c1a98a9106221b9c44a87d310be549c33292431541326e64a8aa90eae2a9464d8c95155206745498a75056e0b2476395bcab732a6c64a8aa90dba1b44b0485590b0a2a7454b960b2c1e2a9c0ce95b90eae2a94b0896131937197c64d561395262a7454b848314ea0b2415b90bf2bba125ab08cc9515521b7454d96090ab22a742c28a972c1e2a9c368819d15260d5453a82c9056e3b1c35555b9992a2aa4549874f0c561ca41aa95b914e9583e24186450a7e1c54454960d8ede167ab05ca9d152e120c64a8aa90e8a1d2c549819d1dba444c24b957321920adc53a821d255e1984ab3841f04ce44841aa853f154d582664a8aa90da20d9c3aa863319bd581e2f885fd27f62a7ab02d0bf21d20dc4867542f8cd216a42fc942e905f20bc44f5603914e217c3445601833a443a9cdc6c32735325664a8a9cabff4a4438b55fd8d9a1aaaafdc3f108a157e623e85f10d1157162fe86e2a9c70b542dc4c95992a1b0455086c32bea2a6264aca930cce538c39988b12522325455388b510be1f4c40c95272bf22a5424386470d1e0aa415b8a750cbe0874133872d014614ecae28416abf3199ca718733116a1f4c42f88b12522325455395272bbb1974afb552786760d541a98a7515220adc32495df0d1e17c423e8483090e2a5c54a865d07f2577412080a32a4d57de2aa872cabeb16b4af9c4ab19bd496e2d6925aabdf079c18255af8c9e0c440d895aeabdb17ccaf5c6652bbd571e10382c68fbf1e0c3ef55bba9061b8a64dc72d153a326c54f95eb0be217041c78555152a121c32395c7103256eaaf5c72d2bda57bc32395eaabdb2a74af695baabdf1cb429d881910be57bc34486930c460aa42aa8a95082e028caf8c21d04cd57be54e95ed890e57ae2aa8a9499371cb429d8a9d0dba17f43218555152a121cadd938710be16e434481af0c46326aaddca9d10aa56ec52c4c9b9032217c20b86930146326aaf4c5610b39579e37295e5909a2202af1c2b7047557861ad8330abbf192415b868aabbb06bc0d885c3153d576e43987ccabb3082c0e655d7a8321c1236ec6dd153957563048706ab930ea495c857b116a208c22846dd8dba2a9c35686b30d6a2a9454f8a9115462a4c54d853f2bae2a54ae495d4abaf191491d93fb28be29d42f88aa110f20adc33292b4abab1b7455386b30d6a2a4454d853f154619145498a9f0d3250041f984871082210c40c88a9082221e41c7948b14e9574e29f938d2ba3210cae7c8a90e3556e6164874d856e432236ed5b915521b74315865f0cae29d454f8aa30d5e2a9436387570e9e1d342ac8a9305920adc0ce9246ab9b0c3428787048dbb56e455486dd154a1d5cae6950714e95736adc8aa915261d5c11594fb15460b2433f82b7152e120c9118497233d572e25a95bc8dbb1ac454886dd290d56f636986aa8dbb1b7439195bc9037206c44346dd8aaa2a5454d853b15462a4c36e95c98ac22962a56c2b706e91b76243864707e61ac4548869928022104980885f295a213c53a859b056e1b7434955c78a761044ae2c3f3153556fe3338647090e1a22adcd5bf11621a5455186672b7156feadf8a9aab8717c4154868aab7f4a44ae195bf154d570e64a8aa2ab7f157c34a869915262a8c3338733116a22c442f92c92b7e500454a865d0e5a0d541a98a751522192415b86b70d162a7cae0c5f127f556fe29d85310aaa0fcc54a55bd8d5a2a9c3578a9f0d622a441a99226ab7714ec2cf8561153556e639994e38abe2a6aa56d3871032217c2088417071e028ca568a9f0bfa1abc34994e30b7151beac3946f066d48ee330923aa85722d44599387109a16e437281af285556deacf88b4ab6b0e8432c85c905d2133aad9c2e909a156b61b087fd254d56760e1865b04c532563228c952b3a153438d8715068e1ab4657485990b221faa9bd5371165567632295ad0d5a) (q (ReplayFast.packedGroup 6 0x3c04134803f24513c0632f83550e5a1aa47f782e71e02588cb27d45520420fa42664f019fde0b9c1aa8f0104a2588e7658edb1d3a39ec0b896189e033c0432f83550e5218ecb1185ad2c9e3b2c76d8ed31da23b1476385cd0d0e56643a28d7b06de3b32b27c6330c7211c42d68edb1da63b447628ed91d8e1a1cb275635804201a405d4f018cbe0d54396863b2c6a3c04b2b82632cb30b9c7f756578cbe0d5439696351e02054402b863b041a0c9c17382690fde595631d8336ac6b015c31d85ad0b5e0f741e0902104d2099c021820901fa4064b1a8084aca3023c06b4f018d5216b42d78f01077e0f7c1ed84cc9e033c0431d83552c470bcc1984f0180ae197c1aa87291e021d8410686a51d963b6c74e961902e2059c73d8ec1007e03d404882cf257604341b5830a9e03197c1aa87290456594423684e91dee446476a8edb1d3a3b4c7638ec51d26050c01c80e90d0e0134b114ef79dee3c6c0f68f009def07ec0f88ef689d30f7c27456518c665942b29ced51db2165c76956519a221d82b27c4490b9a37d2b26d6191ec1592e03d8079064d59260408083064d58662d585ad2c31591e0a481988bcb01c42f2405b89aa016ab18cd811aee35f62f98d7cac335864b1896458bf217f45944d258b6a34924b9c14712e5590e32195b69fdf16ac2d88fee9c8f16ac72385f50bf238fa723c5ab0b5a38f42fe8e46ac831aa4264563f957217d455b563d8b6a3b3ab1dc555094158e605d963780520492b1ac14b2c671a9435485ad0b5e1424283845f077d3d567b08f550dc23c92b18c5ab0b5a58be59985f5165558b62d585ad0c2158ae3a28760ac5316ac2d8820b0391589e2ad9625894a14ca933c07100f603dc07e92669007200c3bb44e98b5a16bc27483c0ac4709dc1605621919e2344042561f884e0f8c1d1561d840a0c12b0dc109099d4d8635293608fdf01043f756198b5616b4b04cb2d167617cc59a556187d2385424f549b8b5616b455d8ab90be62adaa2ac3e301ee10ac25053a18b5616b4037806d0c29294e52986a50bca4e82a12c1a31db54e869d081a30dee1c1a9d0c5e527914db676b8e7b02da05cc760917b1d39409658f85f31641294e52981552741408607b949aa0330564042820d04120992808c0f7093140261ee847a9fdf08240e44fd18e5e37749b64f519d923b0c16c8e9c9d7b16ac2d686149d373ce47a884d91d79294e2f2922a9347488c56f49898d52132a3f7c1090ef7024495d46f78b5616b42f3c08100fe18522f2c07b01f203cc933450180f6068a180c3eb03bb03f424f405f8cce1aec95340078096001c7e8405d8ef6146202dc3d50b2e11241d59455091d001e027804d20363fe418085e30bca179c00387010dee1c0a003ce9b009a3fe4027901b0602179c2f180070a02016c81081dd2abe17042e3865b2c0d016e28085b3009a3fe417c9009009e406c18085e32052172c02d805f00ba1b8430188470fde0bf418b901126865872280c007009a3fe417c90091d36013c80d83010bce56442f1902924f23fbc28090210dc22624b0482d9024a3f22280c04d1ff2001c93c8fef1d36013c80d83010bce178c81486ab2abe12e480c96231f910c06003804d1ff2013c80d80531d360c0417c8501009e406c99d9009009a3fe49f1808307be0f84a1290211346289e93c9607140b196c2e049a3a05240647f785c7144d25ce0838124800f013c80d8e9b0a0201347fc804f20363a6c4b9800702960534b0d90092042178c3709028800f25cc5028007009a3fe4027901b00a60c0417c93e32012178c81486e10a5640824b9ca05000e01347fc804f2036014c17e830120224f8c0f2934312e6294c1af89a2940b001c0268ff9009e406c74d85012c41001e0268ff9009e406c1ef80072c322812003c04f20360f8481483df20420b4c0268ff9000e016c02e8fc902361e6c3f682f92ac24022502c04d1ff2587c027901b07c240a41ef902105a601347fc805b00be017474d86e106020c5447a86ab0fde12f441c8a05204a150428e4a278dc216d4513562385b216d44c1562180a60c0417c87030bc64f8ab0fc2f9201158760268ff9009e406c2f181e520521b84529835f12e5140627c85010d55586e04083c107120c04355561986020be4382560b8bc6179c3805609828e052c7e482d92011581e0d481c4ab7303d491655958dae0c1aa9ac227066151ce2e4820b0b8132d62438483196945ee0a99252a2871abcaca4fad9f5a450c119917aa85f1bc435552e381f24f2292cc4a50a7134262908700992b08240e646dd8dba2a8a554c6d525112a9e266843509952a961a9872895371b341834a758d86129453a4a998a72210c45b92b8952751243994a91894a496253ac53f28b123362d48d088dbb1b7454d483b829204da36ec83b0dba2a4464a8aa90cfe2a5c2b78a9890771b742ac92e28dbb2a7454884a3192a2aa436e883b154a233454b8669090650bc55387571526541c53a82c90c920adc8cf868f092e21fc32e92c90e4e14ec9c6542f8c8a496629f8c9b8e2a4a149c648cd90762a9454e8a9119362a9c0ce88cd153312ac54c48cd9522128c29f86dd0c8a1c5444f93010a66056c64a8aa9152619fc35488cb119a4fdc54a83f9255e29d416482b7248e51ca64dcc9515521d5c549950714ea1d36164819d0e99) (ReplayFast.packedGroup 6 0x5a62b58c3e107815abe1f6852aad5b071450281c8ad5710d405d56a981e648b2425c42b0931160e071844d0b2a14b4065884b0b055a9e36885852aa95976108808481db03b40d04e1182763844b2e56a58c5e11eab51d591026d0bfe17f86aaad430f7c1de569f811e03ac05d569d85ee1aaab4dc52d030a05b45324dc79b8e54b2494c92b12520212b4cc211064d5a5e1f4852aad2b006c0118084ad2700640108084aaa71e0caa9569180f201f4ad4568fab221fb21c2c38507455a3636586c907815a2e02783810fe15a2630982190ce15a1e17292508127024c04a863ead0b13b4b3f560783fe581ab41c44b019554b60be952cacaf00e4b2b5681870217341d6567f829a4f0ab3eca6114ca15d4539567b81d648b2b3cc4ab0a1959de01f80f3010959d622e84690c7d59c61f484a0acd70f1c1c083ab2c470e44aabc77f1015555633f8754aa4b1ab438b53f18b0a4fc296dc3572ad11886141828f0c7d090611980aa847308e43108240a4370f9caab47ed829a13b409b4313834e1f243f687bf0366074c15583128eef01341e685cd0eee075e3e481d6a23313dc08781369e4311ac9ec4f0188da0ef20dbc1eb034e06da751c2110412170a750c4ab0a421332708c30f0231000e406931d00060eaa04cc0990506035a692c0fd2435348e01e83d126393486131826901ea02ea68cc097257533be8128b1c91172c9c58e8b1f204a222a3bdd6350ef50c6631d831894a7014403482a7059d260e7518ee31e420b6c750405b8cbe0d54692863b00b6260cb11911905d9260e31d963114a50c66134953f04cd016e32f83550e52349431d96310e5a08ac765805b04c609a476180f506323b6c4c18ecf086a131caa78e9d05e23b0416d81672935260e02d8ec304560d5432f87290c7658c4692826304d203d418c8edb05521d5c39685b513060c741868ecb19de0b6c74e8f01283133be31d85ab0b5a33bc6908d2706620d6c1bd920d0e69260e76d83d31d8616d40fb803b0c7609a476596310d4a16ac1158ec905d61c1c16a84c31a46260c68c81b91d3a1ee40a0877524521234aaa43199d8600ec76586db0b5616b42d886fb273a1be437b820f249a3b2417583c507d63b541678ed105aa07d47698145009e0c641b68ecd110a0a2c7628e932a4a547a18cc31919e233b43f5848d2639016e1aa8ecb0cbe1ca469286db0e5a16ac2d6805b04a23b1c7088ecf007a4b6c76d86fb2c52082c76482d32cd618541b981f906320f141f083eb0fd63b44769804f01d24c7296dc05b04a23b1c1aa8ecb0cbe349439686a50b5616c42f893a11d921c1c1b9967325b6072474e808305ae408467896438d0e3b4aaaac42f1da5384602d82510cbe0d54692872d1c224e8618e8fee80b70d5432f8d250c76099ca9f831d00b53686354838f0999016e32f863b06aa099c1548e7b0e5234943ab96310e5a1a9431c86a90b5616b411582ed09863b5438385f1273a4e841f083e707d60f147688ecf1da610fc1c0840b01ce016c6d08eab020e4aec1c88087100a55526d0c12709b214246d08da91b3e368c3329643265d59aeb3582ed1d9205142618ed4acd70b9c37e8e9d02863b52b2ec101025935ce2fc8d729b9317cc6e4538facba4e3c7795657a63a1e6408c563f81d6023c06952db86aa16ac2d8865f039201ec03f92daac63010c01f8268abef18ec2d585b104ce098c3f7966aa5b70494780c0292bee02ea692c5ab0b5a58c4b1f92db1e02197c1aa8d250e5a58fc31d84c305da54fc13480f527923b6c2aa9670aa7f16ac2d8953eac7f16ac32f83550e5a34942618f0105da18ec2d8826704c658a40e4807b00fe57dcaa781a305da3b247658edb1d823a740b382d72c7d58c62d785ab0cbe0d543968d252c623c0431d85b1010659bcb2b8263039259ce26182ecacaf0fa41f6808300fa16ac2d892fb1db659c4a8e84c32cad59c67658ec90c7609a41758ec32a9e130c16a8ec11d3a059cb1f563187ca59b2692cf010cbe0d5439685ab0b5a16c42d78d251c2259b40419631110a16bc2d5966d07b60f9c041808100fa16b42d884c703460bb47648ed51db63b1476881c91d461b842e68d2aacdf197c1aa95f6acdb15541d1566b85da0722b18c63b06aa0cc2708c63b0b5616c41338263086a131c93282ed01060722292c5ab0b5a38642928e109a4b3c0432f83551a4a1ca288cd663029e49dc1334d258ec206742d685ab0c223b247658ed51db61b846928ec706e658c2692c5ad0b56184476d8ecf1d923b543708d252c323b2c35484cd008216c4103951d039239ec090816b1d8259b4b3582cf01fa4462b36c63b0b5a16c44428330acd718cc31d954100a64aec04b966986d20a9ab33c0f92ccb053c0d14ea3acca3a8c16a8e9eaccb0b5c16c8ee4a23316c42d681e70b563b2476a8ecf1db63b4c88c8ec5028a00f40fe86e1009a3494a8e81c91cf60b4c073931d0fd60c52692cecb1d9216ac76182eb05aa3492b31c14f246159867648ecb05ae3a72780c5ab0b5a184432f863b06aa588c780565f885e02eab1fc5ab0b5a58fc55e565d83ee07c476f535d834e4d72b2dd65b0ee9554e3ca9552acb71e5408e56578b5616b47658edb1cf63a747698ecf02e2102c5738ae195c617d4570562382aa068c07c80f304cd3c0632f83550e5a155432f83550c76))) (q (ReplayFast.packedGroup 6 0x45e68bc977f1f555ede32185fd0d1152c6240868890b3450c42c868884ff1f6c42f827f0d16073ca5857b58cf21b3c2f557b38c5e18f413457b1856e0de2bd7c043007e0982bd6c3f908815eae1a89774af530cecbba57a786ba0de2bd2c0a50caa08f2bd1d0c52122060483557a18caa21babcfc20d058d5e760b8817321c15e6e60082b116e95e6619f8b88af2f08741a88336af2b0d44a3a5793a7860c1a456c66911595e462fc868aaf1f0d0c5af433586d2088c19a516b867a0c448b5578d8cfe3442bc5ce731cc339842fa8e6a9cdf17f4737443786ce0ce431b8d108847108c21b863e89130da4244578990be1a3aad8c6432b615e1e1f98536af0b024c05d57839a42024413457818c8617f48a188590d155dfe07a80c0aefb18ac31a843aaef75dd416457798ed22262badd75b21855dde335868aaeeb0d9490152c7805a4b1abb9d09102d63dd2bb8c067105a123abadd03102d242425c5cc0706222e2a674cce92eb632421dcc057077200d2b6ac33d2da95dbe10181e6aedb1a046885293a52614dabb5c0f72db15d36935829f054e081cba657698c8617ccaf6885929d95d9e14f829d0d06502abb2c14d026d56260f29588aec7083c1684ce9856e0aac67454bf8dae52fabb0c5f91cb95d7e04f809108815d7607e82d0aeb70ac461052bd853e4af41535759ae3e0ce2babc6190b855acea3986190b814a36b0396b325195d4eba5808307ce5d4abaad2d103cd5d4e0e285c2aea30cc431b91fcac3b10f4220804507f5115e33783a908ae1762912c5c30b920f9c912886d2c395d3eaf286e2ae9b03bc168574b8b9251cc0e2530d86c215fc986574986c215e439b574786c215e497e5435a73612942b8943511615d1604880beae87577c439887ca8cb086ca325741829604dab9fc1e50dae55b418285f1061a1b92b9ec67d053e570c2f5573b8be21a2aadbc2b12b6d5ce60838136850319dc155821305015cde0d79734835b08840ef81acae5b1aecadb83732e595cd632586b30b715b8e33596e2ae67198422157318c8617f49c3885f2286102434447718af2151c0ae8a2e85030fd43b88280ae5f5c7cac3572d8bfa5caea9b805eae53084430d55b78cce190c02f85fd2b6d5c9e19e82ab2e4b084c9ea5723a9f618dc9a0533d8cfa55b40f285f126795c861f083bc8edb0ac43b6571f805600bc0b1571d8cea0ac43fe92fca82f0fcc2a19416abb70ab410995db0479579eaf3868a9f1b02941a48f8cae370d2c10982ad246e5c669ea87d711555126a2492a6a8f316b4a3c400180960002b7bc20f2ded0c4e0fa8312ad170f1cb45477783e21dda529c06d14a557de31695f6aba71574ae955af8d6e56ba22bc57708ad4f8e02b93e2a50f0fcc94356fb87b25beab78c0df2de15b9e32296e6adc71914b7156b983e25ae2b5fc0e32d7d160e0468582ad6b4b3cb5a56d78d765b5aac5c1072b15572633995c88f4b08443d2500587da4012b07c56b2c1d1f6633587d88a3b0f6428e56f582825bd2b41c0e32d0509060728240ad030f4cb4056b3840a5aca3bdc03f0ef5552e06f954aae2f053c9ad558383e2560aac9c1f52b2509ee2ac827aaa7314fca9c551186965442a0fc6bd283d529e2b594a6826303d4098571588ce4fd2b6ec3532db954ce0909532a437082c90d551f83d6547a2f2c62d0bc9499e3169266a287190c8a143198c5a0c62b89c31d2a75233633788cc8f3f1b5c3cf551d840e5472a97c0e32a5d54ae074952aa9ab1914a6a489182762242442c20111092176106885cacf7023cb3d40078092001ab28c0eb2ca11f8636787e0a8870f6ca21527b87b649ea935c04324d55c461a082b1272e55bab87c3570e515616369874ea69f127439d5329833e07949944397841a4d3a098c20704a20b42009c0f70181000e1e985b5017648b4202822b072e56149f340018026000c0008130ae1b020c03e82ceae17012c09f8778ae1317040e35707810601f416853e783e216d40dac1a70369026607780d701324f9ab82c00f01995c0e112829927cd5c06078846728155bfe3418474adfb040c0a1816902315bee0fe8805828a1de228ec1450dc21472004c03d100a1de40048390adf303d4b6c56f7aa8e48e430d56f585b20472b79c0f7085e553ab78c40f2a9550fea1f86109a4b083c69256ef813e027431f56ed81f61282b5ec0f72d795bae2908610a8470d0418893b32846507ab74c3f108215b9e15b945b2dcb4acc34756e385621a2a70ac6a70e091a762d785ad0d521a94281869b87ba0efa152c07d1c290a761528637053918a634e869b0c515b86304956cadbf195c39656dd866218c439655a78c86569a902d311240a1682b6dc0f32db3024491656d78d5a2a4a8edc21f0141407e80f91e50896476ab6ac1b1225938460808e10aab304ecaac5275a4ea446435556d3aa8a2042b68c52d15fd5b3e08886aaad9b10340b996c981125b22b65c6112473196491c56b984fa5ae2b64c0df0151005600a81b482631e8c09856c7834e074ab62d56701755b0e011801b02a60fa404256c187be0212b41c08d2d055afe0c19682ad7b10ac05d56bb833a42eab2fc0f72cbd5ae62e681d884d71bbcac8426184c218c413556b788c6127aa99c0290046006c017953288f304c423c83aead6b00bca7c81e6ad67177c30c569982b2) (q (ReplayFast.packedGroup 6 0x5f462b68bd6a5d74bacbe856138d7a19142fc9612b21319cc2ba8732a69f15c49a78882b1c30fd4c70590796ea0ab45af55378d7654dcc3559059ac217f46ad4e65914e217cb7148038bf217cc732460590061812c81d86b090e485ac80c67f08e163fe23898fd87be0f02903c56b240d63ee15888acb1f31b2c38358f7a5224ffac7ac4650c7d63ce1c784c8ac1f1ad4b0758f18a421622c77c361274e5462c76c0f905a11ed63da9558b1d74accc0455ad8cce0adc1a195acb1d30d842c092f4b1cf057484e58e58ca2153c38d565d87d65972943c545250d638e18886b10dc963863399434a50f19540529286b1bf0adc45658dd8eae488ac6dc56531b31b0c98858d786be5c72c6ac30d31a71b3438358d18a821672c67c4830c8a166c4508714b19b213c2ce58cb8a8e62d2c64c6bb0e65631e29f947ab18b0f8cacb534d89564d32c61c6990e2963062c58470aafb1b1c3aa535d83d64d723d0c7a10f8a55f2c5fc089019162f612a96f8b1770f94022805101de0e5ac41c3552ad1040e0a18103310562e607a82d0b04f609c9d958b784460cdcb7781628f4f02fcba28229066d1d9e0148079024905863b387a702c152161119484b08f210cc2358b5894a15bc9c655b3a4720e84ad958b38202595ac31d2a12c0e17aabffc5ab30c55ee638797b8aeb30d0cbff439387a60e4a1cdc65907355afe1139758ab6f0d7cadb54ed811a5afa2c1c1850b0529d62af8a74a907193ca76476b809a1daaa15c6af2855507e32785f529da520ca0f58b1a23a41040b98f84b0231b3cc0858afa59221ea270c04f00961382c56c657300d62ae32195e58bfa5714af298a6b15321442cd58a78cd2120c34458a58cca1a22c51c38f0be250a2c50cbfb0bf23002649ccf119260ab461148ad8c8e22b2bdbc66909065edac3ec6d530f94dee9bd871487070e0c1d1589f8f2e5562c4ec6a32801626e241868eb133121c323868eb12f199c34458958c8e31523efc6732f410afe3ef82beb1271594a2b58918ad2481aafdc47f2bf5570e29f85491891512e9fd83a10be2512c264559da972570cace588d8992132c1ce988cafc71944bf1588f90020e42c43c635088560be2439886ab8b1abcae24d918906121c6c84cf9890e33e2129c2530aea60bac46c12301095c3e32f970eb1171a0ca6e58898a26166ac43c54b0b3d62163118538b107523408d58818abe5002c3fc5f911995e1e2a29786b0fb0eec286587b8ad2120c2cd42538ce615d439d42438486094c31f587982d63e22c3bc213055a5e92b9bc2a92e6e098aa6bc68329ad21662fe885887730ee42f7495f8c56257ac3ac6450e29257e4af844307c6127ac39c20d24d961c633386731bd1513e1f88689289e11420f0c22103c112661f58498ab7717f4add9142b0df0d4c198863115495e861f897a0b0db17e42e9586b8d764c42c34c883093b12749cd586786a6534ac32c6672735618e2d686111ec161869358308b0bf0d8c953585d855a1a2ac2dc67707e221cabf0c3f52fc1616636987518e9e1d4433f8588b0af18dc133585583be0c12c29c571179138f62fe8e3cb0a31d8c9a1584f8c8621bababc1c52ea65d5a682cd0519f9346e02d95bc9a0b346c2408d04b09b1b44355584bae8a3e22c18c3110d7660c2c24c7630ea15e063359780ae73051cb9c583f86be60ea63dd83f18f5611e45493fcaa130aaca8458458ec21caa63dcc7b068e2a0ac21c57f1bfd610663b82ab19ad60fe1a28343164960f632492a4a8ff15c4a3f8882b07719d495358398b561aaac1bc6670c8a5122c1ac3470e3160ce592947b163960c619e91fab05f12749c6582bb05660bc2c085791bbd60be71485771bdd60b633396d6940319d41af834714024a9ac15cbed17aa15d45dc40ab8112037c05557b98b520fd4bdc530b8d024c2ac14c7692f4d609e9758376aff75fec19c5825aeda2db2c11c32d0c7d60865dc85851791607e1fc843eb03b0adc1588c16af13120c3349788b0370d4c983581982e23dc2c0bd6ef2a2960561b3981386aa51d2bbcd77906f916e618885b8b02319e42f454d78cbe016ca6b580f85625dda8d8d1b10e46478ac06c85f10a95d3e33285f90d7a5d3ac05c6570b916026158866b0d1d601e02280430b9116e619e85b8b00b17c4a785803903210423f3c7e7115560060a5932aafff084c15597a49f6702947d5832b1f655ff6942947aaff708741ac57f98be25fd2b9ec127039e0c2a0f0c1e12e795fde93582eeafeb1b3418e8706afe7196421f43938b6a0e4abf8c3d70ef15fbe0b28f82afdb0cac87057eb8d0611dabf4cc870be6322abf3c6c90bd15f9632c85c2afc70fc443757e18cee21babefc05500ae17ba2e2c5c512d15f760e987c78f8e1e8abedc2b106f15e463329790afb32d6c1558b70afaf32741558c28afab31bc1558cd0afa7056c2eb57d1868e0ddabe7c1a903cd5f3633285f90d7a1752be5c3672f2952b6a2d92eb2959171632d85c4af930dc487657c78bf21af437257c58cb21712be1c15b086d2a7e10e8a9ea95b0d14a56575186ce5d42be0c21d26811f660e787d8af7f1204b7457bd90d62332bddc5a90cde21babdcc66f10e50e6e019839b2e955d3eba795dea96319a4a5855b186e6439264bcc970d1d1f96040807f0c3516e632481b10bfa56c42dc86a10fc9) (ReplayFast.packedGroup 6 0x15845ff4a3d947a3394a738a3d19ca3ea46c08b3b0ec6606c6978df90fea4b2451f8dcc9bf32cec19f822306d21a041bc837705520c3415186d30bae0c1c08693849b9b06746e64a3da9321d8c7d48d81033a2cec51e8a3f82ba2ffa51ecb3b147e28f46e688450ed2396464683551bf21d14bca90db067e34ba6fcc05b0cbe43bc84e971f24b9373629b8b3b0a8214cc29a84a507e60fd470c8dcd1bf215542c2911ca9333ea4a4c57058a6e2cec2a0853507e6488c6e65499948e5c8c0ad819d29a13ea659d85370a8228fc51e86d329323394bba94e70ec6067439187211dae3ea2a4cd4991b015676b25922aa96f0fd443d93771c9952661ae8bfea65307942eb94bf26520c140a593c29cd314dc2af8e6906c22ffaa31c3f328c55166033877910261e3cb8283aca5334c04351938ca44b056cc3450538a864ff272fc3470e36397c38c4fb38d6a4fda72fc6b51a5e1acc72f86530ca2323491d8dcc9cd34bf439b873525ea19d43618e691bf2339497b8e189f53175c1b4868104465164b6781df270a0a9a7ccc3f92fd5325e323866b055a325cbd24ee78d2a4a9a72ac3dd0781394e361857f0e75393636292989c831b0439d48ad855a22b2712c5770a6937ae3fc97da9b77169cc27441b81ee4652209c41b0c3e104a6b6c5ad0b56185a68ec6450e2d0e1e2f785eb070e5c8266cc3eb0c3131e610581c697d3089c19c4b23812602e250ac7f906f114de29b8c791ada28542eb8cd9055648940ce82c9217a0d9c3b090c8942b38946b68be91caa14dc63c8b23068628541958369033a336415582c9217528565f48e550da628547298b231ada2fa472a92250a6e31e472682b71bd614ec2a296dd1b763474aee96cf065a39041648ee720a605cc85e96db1f313b9e9288e4992e60c1a720c681033a4e1415196f90c26494c9dd4deb8a6e31e46b68a151ca6393415b8b23244a37ac72096dd230a5be43099253033a4eea720ca150aaa394a6f5c53718f235b450a8e5317d2395472682b716460d0c9128dbb2e8a39040528fa91f321c8c96982c8942b2c8c6b68be91caa056c29b8c790e22151c36998490ab221e444f93010a66285429a84a507ea60825f4cdeb0af22fa2720cb23244a14dc63c8dbb2e8a3eca6f5cdeb1645347668e92250a6e31e42d885ab039639040d88ee69bd71cbc6f585470a8a39247294deba44a37ac45892c90e5e056c51785351ca60fcc724cdbb1c171d849114deba5ea4bf439b932f1bd619d43618e4919b24bdc705529fa4164c042528571310a4e6a912cd6d244a39541b08be8a44b1b4c94f8cd9244a606cc8754598da6175c355838b26154896369929f19b21a04a739459044635b41ad853706b21c8491283050616600414f52259c9a34743698c792c0e07949128e492ed2390294cc66f25315166c9d929f9ada0d745f44a178e42526434547ab894a15c436194588a6f2c8c50b8e41253e394c1aa96df0a76196c29b8d1d043a35b419f98152eea2fa472a833719b2056c33a959d116222e43d5876902f652dcbd3529f8a6e34743888d6d06824a7cbe098298eba5cde0ce90e6a53f35b45f48711253e0d8472a87632e6d4a7e0ce871130524a7c72a86d3309264cc3a090f2b267067494f8e550da6087419c8a171c82196c2d59816a53f1c44397929eb0532fa4591819d0e220d9c3ae94d102ba3892a19c2b1305222aa50bca1706aa1d8ca194a158a8e057450a85350a660fd42528deb2d4e382aa19ca1706aa394c3258b230a6e347471285472866227c9808be9033a64cc3b88e54b26735b4b9b978786ce43cab9bc35d3265285e29b8d1d2f8239546b68be92eea336433a8a171ca60d049d9889f2416567250bd7c11caa5dd466c867517d235b432f959d11624b243968e25164615e450b559dae8e389250bc15d326d28562ac85772aaa37aa29bc351142a36ec91d8e412bba56747128e53142a36ec3308e4d2f2e056c1a8821d0d6651ec453889f142e4e1c98085370c460fd46f5925b1c9217ccb9b953cab3b3894c9e8e52942b2854712522990be567250bc89f24163934bca835b0d3e4aa4c9f4a15af2e056c1f98a150c5a197c32d8e531c82150ca3d889f260214dc25184a50d561b647054a15880a3934bcb815b06a20874ca08a151ca62c8cbc181af03863904a3d88a7113e4e1c98097352f0e17cc2529938942b0d4420297972f2a285c50a805b2e1e48a40dd925d0ec1650e0488034b28314ec2a1872d1ca564febe58e54b27b151c591593baeea3362c9cce492bea382ac9bc53b0a6a0fcc2aa8dbab26b1cbc3b05933a9ce3362c98c04300820bba9b5cddd26d52d1e15b8b46b25f0d4cba8592d8ec6517291ec21d06a248f2c95c5fd0bea35ea3dbc1a70f6e547ac94c04d26b90a061ae8280b04f0d1cc135927a2421d1488e537d8d7e4df2c92c3e1077d648e8c985b5227137962b58de4b2430e94c08591f8cce1aec45388a5113e217c426920b0d161b941b8805eb0bf19d4c2f5451a6025142a90c6bb30d65484ae254e986be53a2c8ec56d29d5646e3618b08abe3553caf8479f877661f4a30879f026a0ffab9ed73d09c55ff6bfe8532b23322d4a7559178be62fe2c8ac34515a5644e3ee93b2b223199c97e590f8ec64b4ac75d8eb27f94fa62b993e8b21b17ccc52590b89066022bded7bd1081))))) (q (q (q (ReplayFast.packedGroup 6 0x49c5b08ed7032e164c76a4c8b9e2a3c5c2cc8ec726b63c42610c5ad0b56184437c85f126c2140435286a91be6190c6f78c8b301e372c02283e7099618541028309020e4aec6108e4b19c6629c0ed80d11bed30866f98643301e18e431686652bda1a24610847d03b6023c2204df38b5616b464395eb1cb9322e31c862d0b5a190c6f78dcb087611f434486930cca0adc6454def8c8637bc7258c8b090e0adc3494def8c861994af68689090e31f26e5cdcb2bda315a6a7c0ed0b5616b430886f90d52132428085ab1af216b407686110ebe35c402d8c43135218b439686f91a1617c49b086a50d520f9c2658615040a0c2408392bb1a9e2204404948306a633da6a7c5ad1afe19942d58d790c861a2cc5382ad1a9e32cc06881da9b8b1994b0b4d99a63e1322693c5ad0b5e6492685c5ad0b5603b430886a5041e4e7403e83ed05a21c1402d875e81db140435280ed1ce1317e2d68e6681db03b43b048638b5616b4bf445bb8b5616b46bc85f31afd08e665982ad188503b635287070a5216ec11c886301da3b6a526c55b1ac9218e2808a4d1d525d8435287070a4216b429393e30b7608e44318529284a03ec76d48639d323cec31986390c5a16b423a8f47089637dc6a78def18be121cbb48d991a16155417784c5087516ee35287070a4216b429393e30a1e140475486330c7216ac6438e5d1af239147098649056e16ec43184751be60ea42418f3290c714042d685ab1cba1994722847d0d1e221c3b788631be6127c1d480fd1e19218e23e86330c7211ec2ac85a08b7718b42808ea90d4a1c1c2dd84c10b5616bc29383a31af2321c15b85211c263914515852926c218e4b3d844126a64d1c74f9939059116ee2808a4d2ec21aa42d585bb05de133c6938723130516ee2d58d790a023aa464382b70c921a9438385211c2639142d68e5d0a4e4f8c28786390c5a130c2dd8f0d075237cc4318e9f08763c442438dc49d3f16ac2338f190ab638c2431c5ad0b56397433286330c7211d423d847d0ab21a3cc0685a08b77130c2d58b3125c63b5c2a08e30847314045268ea90d4a1c1c2d685f31afe322c15b82390b6a3b849718ec284730adc32185ad1e1634b435b833d036216ec7748863098a13043eb8e9f1de208e40b98b389e170bbc2628f0b25c63b3abb0c75f0d4a39c62d687031ec2399e73385fd0be639c2733c5ab0b5a5d847334f258d0e3c7a754c6a500b664ec02d8a4d0c7618b43ad8ea91e4a051cc42826524623b72c42ca4d00b61d6c7548f25028e49dc02d875b1db93c96352863b0c5a16b42d883072a82221413296631db93aa617785ab0b5a3d8477a8f251d520b64c424a4d8b6216ac52681cb00b6072403f807b327a1d6c956593d8d4a64ee3af8702b2731a94145828706095ffe7658ec906e63b1ab21c5ab0b62093cafbc207038d4ab60cc8edc9cc73b6cb218ec69a670bf41514a4d8b5616c4526835106a6071c03d807f033232463af8edc949b18ec2d5862d0b620bb45268edd2cca01ec07980f9154b099c0e34a4d85da1a9431687610e0e130c396875e8a031a942808d33154a32447318a4d255a1c1c3b052ad8c5a1d7c1a982ed09861cb2526cc91154a14046998a4d0b5616b42d88c7904164ab4bcb86152eea5c34afb4e638d4a16ac2d6993d0c22082cc9c4c91954a140469985ab0d4a16b417582ef06a61d7cc9e861132760c249e69738954b140469985ab1cc616b4736862d063a28f42fa97ff0ec22a92280c2d30a023fbcca38c911dba17949154c918b56398c64881b11de9140628099478ebe0b4c2d58e630b62016c64881cb0362067476145018b561a942d6993d0c221bdc38283ed0a0164f62d58e630b5a39b4352993c8a0318542808edca55b16ac2f88e630b620ba463c805b255a39da797cef10b6a3cbaca2c6a932830f9426557ff8eb65ffac9fc70507da4e7268cc10d1a3164f63818a3d0bea3d82c9dc6a50b5616b4308820532731c14c9bc3ed0c2964ce03d861483b718cc31d81db0541647e9fd8b30b21f0fa424f58c98b5657cac54c3eb1ad9621669b8d270bea34b2c27d0a102da3e22c10d82120894d4e1f4935294031ab450050afa15e3e2411990c8b04305cc7c458018ca65492bfdc35f23170ac48c557eb994e0ab461b57a5aff60ccab95c043215d5c7615582b712d95c162b08534ad8339a485a56a5913a2084466547d894a51f2b09c6510d5a17e4b0193fca3bb18acb525023a3d6408c22591dcab934074acfc44f23b152663569612a04f47bc8f0844b204d500633f83f908f54cfe29f98a9211b4b2494894010d32414a7d8c3f12b913ea6a4895e89f2b19ccc644e758cf21b3cbef4e7387be0fa42384e69a24617348824e5f8d5a191433386bb1cbe39a41b6836f2bcd39a672f86ad0c8a199c35d805f2e5622d41b9959e9cbf1914356991f2a4938d619f971c9c333e547d882f31f4d37e66fc85650ae2388a6fcce090abe38026e6c213267d360602980570a1934be4e989d1006933962908762991b165c8744c0789aa1364846445987ba49bc24d84590c7d2ffe02b96c096772cec5ee856d1c752cee2af8561180d28fe3b08726947b38d429b8b3b0a82360451e8e750ec2157c73488b111724b2494887691cbe39ccb82815b2a0e32345ff835f147d2ffe72c8a3f8bae339251ec537147a) (q (ReplayFast.packedGroup 6 0x146c26985889b1f16ac2d68df11bea17dc9aa469d873a3b74120c7230aad021e0618ecf008a1a9431986390b5618b42d784c50212131c34e808704823b5476b8ed30a4a4aec3f7975f1cf60e8c0bb840d07ce0f6c7658edb08ea3b44b43844b1d921c1c3708d948a4b3b4c76a80c30c6618e402980572b863aac23a93751da1090626386390b5618b42d7814f04820e8c91884408483053ca4a4147aebe058a043c4c7098a16ac2d685af07c60e8c215808724f6101402486a50d525c5c0a38ed51cf63b5c76884d30a1200dc04480df02ee0f2c4b98ecb05d25a1c7618ec903ea05143bc80670f0a20e4120851b1d8e1b841808eda828f0124b8b8ed51cf63b5c768808901be05dc7658147063701e424f4147ae2e5a1c7648145079600dc92993c305d23aac76184d903ea55943bc88370f0a146c12086db0dc23b1cb7b8eda810f16ac2d783e3074610ac26384c5008a111c24a8d8f08be021cb3286a51daa39ec76b8ed101be05dc76596871d920c6c0a386f71d563b6c38384d90dc2149218dd6871d9205141e5925327860ba47558ec309b207d40004087888e042402486a50d52570c28485852576051c0cd897301da021cb498ed51cf63b5c768831b03d200dc06f817707963b24765814506561de4766878f2705363eb328ed88d3b3b3c263869d1dae5c5c2ac8639098e030c31985ad08ee49ec79984c50d52156435285ad24f6140c7a18f4f0b2e58f234ed35b1d9e363c26285ad2c3e49ec34e844f2e2e3b42b0fc3e30b5616bc1d18559098a012406180450d4a18cc31c86a90c7618b42d6847b092a015c99d84d30a0e051c4b9808503d2066476a8e7b0b2600dc06f81771d965a1c1748ec9028a01741ec8edb1a4a34cc76382651a160a847628277182d1a762ac869d2c3e58f66e98ddf0ae62ee2b0fc5932e2e3b526c7c5590c7214ec76784c5018618cc31685ad08ee110493d8f331b1e164c2ca8f3e9b1f363c2a28dde9e6711342278f32aa93552405355eb87be13c2ae1c6a50d52014c02b850898ab3154ae18c4aa98b0144a62554184ca0d62a9cc1532d2d509636d87609b7b041c95d4ae9aa7236f45744ae18b5616b45705423a45a10fa6dec5410a8a36f2574d539164a14f457453ad85a625ca9cbc42f00254dee58c854915b936c62a5854d1b614d6e9db87eea59f03dc21780c1255b016c2ab4edf80a23b7a72ac5ad0b5e395293fcc63014a3672933c44d17713cf62d885af007e650a798c2011e5b0a1c9674f1f8516509a767c19d1d9d3c6610886ff31513c5602681f10ee93c36b2182ed2a7d3c2e12a82c89e07356c0d88c369a6718cc31d8d3303b53be62fa85f314793bbe34592b31a393bae35285ab0b5a64fc3814ee99d5605f47494edf808216c42d78097021200d2754c6b50e2d3a7e6f797629d333abc75f85cd1d6933a63f780692db108e667482391b093a2e7458ed09d1f16ac2d7961e9d173b142e68eda9ccf399c7b04e719e5a16d47754e679e06173479e4e5d841a5d72725cf611e6216d477a4e458b6e3b6a712c0f51c275a4c9164d9987da083c6b64d7f8b5616c4afb4d4f9d8e08c476546178b5616b410886169a5b2a9c1d1461787ce185a685ce7b1d8e08cc7614ce384ee3b1266ec6bd2845322e10281e698bf3b0c76482d51d9530869d68e9c947708049674a399e2e3bc41198e8a945b07d40fc8ee093570fd471249a788560e8a444c6a9099d13c62d685af09e20f02442cedf0b6a3be2431c6510a921c6a2ead397276516ee35285ad0b620c1c44295408b6f58f476145018d8a1752190d37b0b6d065e075808481db03b428085ab032e1d7c3b0805b063a4e8437d83211af216ec62189ab19ed0c8607681970ec20c743af805b0a0216ac2d683211c8a392c68f976918f90c8619080ed032e1d8437d86fd27421d7c02d8501033a3b6c76a8ec310c60adc76380f501fa39ec76982370b323b2c3918ed6864303b40cb87610df60c8418f875f00b6140416881a31d8e0adc4318eda832f03b40cb89a7111126ae0d88ef2934f03b42808f6118be0c7c9ed89a710c60adc78f82d101f23b724d3c5010b56269c62f831d145a28ac4d58527278126ae2f28edc934f317c9d08ef5063a18e42d5862d0b5a16bc2f985b5147628e46968f3103620f9426083a310c64f0493380b70881222607685010b763d840cbcdef24563b72076c0ed0dee37bc0cb92ac85733bd478f82331d1d076e10292ce832f065c2d685ab01da184437c8d0b0db617c428085b10ebe016c3918c7905d6076c6bc8d7f1356269c6218cf70c8619940d894831dc63b847778809028a0ae40fc888124fe0f5434441db81da1d7c02d81970e4637bc68586f703b6068c76341dbaeea33a20cbc5ad0b5603b430886f91bde1bdc9b086a9032e55041028d98832f03b42d685ab0c221be46f786f726c21aa40938d9901da342c2d685ab0c221d7c316872d1bee016c6a78c2111121da443e87b10df21bdc28086a5040a0c141ad8cdd03b6030c7098c8b056e338c5b096530ab2065a709c33b00b65ec463e4cdd81da342c3af805b0b5a16ac3088d4f184222243b4862d0e5a0cec37c86f719d2322c5f697a719b937de6f78df38dee068a6f7c5ab0b5a372e03e993299c7342c07686f70d4a16ac2d683eb0c2a01ec10281db060a0c2406181a106b6) (ReplayFast.packedGroup 6 0x76c2d585af07ce0e8c2028049019a1e343c180a90f02021c3cb85ab07ce16b430a942103d2082c7418e7d00765bd42d28e79098a3a223c0c5ab0b5e0f9c1d186330c7218ec23a8e87086a236441c8a970f1659da2a8c3e700cd076e1f3826d03b6154477f827700ce3c422d2c3cb1009154607d8df2891f16ac2d685af1da60f8c7478087074639ec20280370112037c05487850f024d8c066826d091e076c7628277273a3b1a247c79700923b6c1e681491daa131474e95591d56123c764814103fa1de2247c2f91d8a09f417a8ecc82930f343e280490d52143cb7d84cb1d92596476181f72e163aac17a82f91d9a5ae47624103874a000406186330c7211f423a8103033a3b3c76b84c1074a16ac2d78af3091e05242f883e72cda0c8457d448f9daa0e9435286a91d56142426c8aec829316b457a85ab15e61a9476d8e8b0bea2be417c870682070e941e480011d9e040c24781488a5f1aa42d585af32820e8a247c53b0c720e9431980c308fa11d476785ab0c5a16bc247844107462b641f2840d1d121664578448f9d9e14ec2a841498c7218cc061847d08ea038c02485ab0b5a3b040a485f71d562bcc57a88d90fde3cf474e80ff0276123c1f2950f2cad123e29d8988829314ec071847d0c7216ac31685af088239ec1d18089081a02a41f287891daa20b42cc848e820718e41d28633018611f423a8103029214fc57741498c720e9431980c308fa11d457781030b3214ec387852f0a7a18e41d28633018611f423a862d15b211041ce8af70b562bcc57d805b14fa193c051862d0e5a0cec2d68af50c6618ec2d285f30cca576c54b81490c2a4e743c5c205054105267a995751db5040e31c83a50c66030c23e84750206103420281490b5616bc1d1808100fa2bec02d80c1033239ea0a4c54315dd040e0ad83a50792038c31d848f104e4d8cb4194ed02060cec19b410381c60234247882726c620a43c180a92a5a1f0441588350f2e18e431980c308fa11d408181491d963a1475980f32c8d052629d86390c5a05242208ad8829314ec0a4855181e6146641c81988293030c7748ed52dfa3a744b9973905ca134c76481450a31040e29d86390b5618b42d784c507ca0e8c220855102be55d47748ecd1d3a046417a81411d9100060618ecf0c6618e4000819d1d82365c0438ed301c6040c76b81691d3a131476a859907aa052420282c308ea3b44225848f104e4d8cb41815d1bbd0b0e07180c30c6618e42d6927b2676111c23b848f09fa209c774878a8293021c76980c30c6618e42d585af074601f41ed80c108ea3b4402d81488207021c76980e30092030c31986390b5616bc26084c7086a3b5434e8e9d074649c40a18edb1dba00e40b3807d07b63b2c06084751da21c8c115825b04aa112c7618ec724ae398c0818df11bf60b0c16082d904f2609a6cbcec11cf630840b684c71dad363e7b08f251e95052622581489073011435485ab0b5e020403f806b00f2055c41c83a29b1b19b454949a7934e377c2a38dec9073623441c49a78a9a15046f148398d520e74265814f2d2a04920a4c1491b2e151c6c641498a8a153c6f140878b5616bc1f189a68003030c76786330c7216b404380011072052404896bd08ee49ec26b86a5029217dc35485ad1d9e18cc31c80c301225af423b927b0a1a363cb6d805b1bae55d426a4ddb9eae3cdc26d8eba9baf18cc31c80c308ee37446ed85471eae3aec0c58bb482933b3c31c86a90b5618b42d78149328a0e8c2658cab088137569b48fd08293030c76786330c7216b4747847724f6052426bcf331e8a112c79c41499d9e13042d6927b0d521a94281814909aa16ac6ea8dd71ba6135c2f98dd889af3b3c26086a90d4a16b493d85030b563754747853b0b5e135c1f3966d1bb60c86359832089af3d747a385971ea50c86325832089ab3a6c75c84d509ae3ad275ccf3509b63ae20a4c149278520e6000808701863b3c35286330c721aa42d68ed91d3a124423b8ed324f61134768883909823b54b29850309aa374a6c7c5ab0b5e024421a94972d5520e62d6927b1d3a12447698ed91dae05cc2ca88391cf517de02985f690731a94354963d139614342fbc10d1e7912462d585af07c63a3c1d18ed708561242000c0871d9e1aa42d585af00020f8c74783a3099610ac65585259d3a3b5c248c1731cf500060ce800080cf16ac2d6939c8003021c0248ecf0c7216ac31685ad0b5e3a7476980e300020f9426084e92d0a0e8c76b925f1da23aac20284412ebe05d4225813b02023b2c05c8ec700ce20ac2488e631dba04be37c861080cf00e42d585b10f2e1de408d81e903e60b4c0e48ec280033b4c07180871d3a030c76786330c721aa42d585ad0b5e3b540a18001088e11d41ed933b0746134c27e8585154e3aac0768e7b020205c40448ecb06563b349c18189025d00067698ed507aa021c74e81430a4a038c76786a50d5216ac2d6927b1da2112c0338f3d021a142475584d91baa375c34e8edb0bee000234ec6a90b5616bc1f38d2c80cf16b4767927b1da23b540438e9d0b5616bc73d817102e63b2c76b869d2cda0e8c2028edd1da60f5474e814301c600e40338e9d007216ac2d6939d0c2a5084102820b1d8a3b0c7a88d0b3251019e769844b07aa038c0248edb0ec61b6c6c78e632c863b0c0fb80671072))) (q (ReplayFast.packedGroup 6 0x3b7c0568ec11d9205b40458151015249543c28ec51d161f140d381d518da09b429697151db1046676d811d1d8607dc01d8051008a3b4c1eb8119098a3b5409c8ec71cc61e0c07481970f765c2c75581072576023c68582f91d8a4eb4a8f419781d220ac2638ed7098a3b542cc8493080a1034b4f8e7a827304647698051008a16c42d7813901ce39ec0478035020e16ec08c80510b5e16c40228ed30272039c73d808f006a041c75584c51daa131c76b85991e6203bc35286a90b5a083493683db1da23a2c28484d91c0d04e608e8ec31e623b140d380ef0232131476a8edf1db63b4c1eb81f70076014402285b10b5e04e473d808f006a041c755813f0ed504e6762804d098a3b5476d8ed307ae3b0c0fb803b02724c7441b81971d92131c28e85991dad065e76d8ec31d8a00ec09c81a7041a49b41ed87771da104e62628ed5028a3b24106926d07b63a2c1ce8ec10b5a131c76b840d02da2b8a08ccedb1da60f5c74e81191cf6039c09c81970282050c76498bb1da9065e08e8ec31e623b140d3804d1db607dc01d87750f2a065caa88ec0832f3cc476280ef012e1daa09cced3023239ec0738e9d1db60f5c08e8ec303ee00ec02880450d4a18ec2d5862d0b5a16c47638e631a160994640894719123be409c8d191d5604ec160826d03b605cc0b88ed71d961304391870706b20b4c191935d03ce3b1209cce7b18422a2208cce9d1da6014402285ab0b6216bc075808f006a03fc0cb8139028204ec0a18ec91d563b5468c83e5098262ec37e8ec107463b5c7638e630b4a04642ca852b09da3b620cbc0510b5e16c4022808f006a03fc0758e9d1da63b6c08e8ec303ee1aa40cb80e91d8e3cc476281a72c7e09b4145852f1a323b042d285fb022e1e4c3cc877d0f7a560c0d98ed104560f6c2788aa726ad17ee74e8ec305b63d4442e8eca8b4b05a4b558ed68a5f3cc4352830a832f5a7c76d811d1d8607dc01d8ed307ae065c3bc882b0eea1e5402885af0b620114047803501fe3a742d585ad080a10d476b89892cae046c7a8967b0dfa62ec02d85a51cc639842a68492832f1aa42d585af009e012c7688eab07b613c4696411d9db6014402286390b5618b42d685b10b5e047476983d7032e3b240fe85fb1dae1e0474e8f0d0a5e00e40a08ec71cc6110407480eb011e00d407f87831daa181436d87892cae28cc77c8a228f1305d4b3d825b1d9518161f28ed31d8e03a47318edb07ae01142d685a50a4214a499d80851da207fc0278e8b0c091e0e7648edb0d4a143c37087070b491e062fd8ed7032e3b2476d811d1da61a9431c85ab0c5a16c42628ed50e0e1b842d2951d2c8639ec2208ecb02ee103457345fb9db6065c764811d0d4a130476a87070dc216942638f0c8b4b398c51e41979db6047476985ab0b6208247f79659038e0b4c1718e9d032e3b540a189890b4a10d4b4f45a580723b2c11583d70c7618b473d826701ce05c4aa98f151e5a3b120cbc051008a18e42d5862d0b5e0f9426081590746065c220411d80a2011435485ab0b5e0f8c74780f1074604741048fef010a0564c46411d8b5a0b0c76883cd010e39ec01b85ab0b623b242d2822b1afe072c9358ec705a63b1407282351d960ba474e8491028204743ca8f148b4b3b240fe85ad05863b441e6804f0b5616bc1f183a3080a021c73d80ad098a3a74786849102823b1c28dc0e525a902b62d585af07c60e8c20280871cf63a3c76b86a91daa132c1ec81450dc23b7c760816d011602b43c288350a3a146c2c984d31db2119c2c440af898a3a742d585af0746101473d80450b4a1e643c387bd015e02b4072800d1d8e564cc5d8ec88b4b3a74028863b0c5a16b4aac96f51d563b24278814d203249547458a868a330ba4b1444fd810e0f8c033848f1cf63b1c07285ab0b5e0e8c20284c51e323a747648491028202bc3c28797023a0b4cb148f50891f16ac2d8822b18f2342a08cc4051da63b6c1eb85ad01d2124c41587970232556409c81411d56021476484f104063a2c59942c388c649ea081ce470a6d033607d849e80033b3c00080cd033a040a0e9c64310b1052622385693055040e2d6844724f61a9435485ab0b5e3b44225844f1da63b641f18e8f010e0e8c73d8405006e037cb6487850f2e20d408184c51daa0f2c0a48eab0a121364b85813f160a07a428d85fb0db635b476d41498f8a39ec06f80370092030c0a48edb00ce34cc7638ec504ee07b40e985a5034e3b24b2c8ec282071aa474e84cb2ab23aac2768588819b000476780cd033a3b4408185ab0b5e0f6c1d184050b5a4cec93d8057018618cc31c86a91da611dc27484fd1daa3aac1ea848f086a2a9c76b87ef0b320b0c760448f880a18e43168e7b08825b242638785313e3a72081c5ab0b5e3b441ed83a3080a16b493d863b1d1e021c22f8ed71cf63b64aa581850316063c7608eab1d9a13c41958ed50b264d0444540cd8002030c76786330c7216ac2d683a50206123c066851908ea3d1c57a8af30be62bda2a8c1891c21076e09d98b2819b0e941f380cd01be03840ed808700ce3a02066c5ab0b5e0f9c1d18405074a03343c296c90a32076e2d585af07ce0e8c06186330c7211d4743843510722364b3b820f040a1e0478882771dfd03361d280c303b6154406680890f02146674780fb0a31033606183a50aa2) (q (ReplayFast.packedGroup 6 0x26042fe89848f2f0fcc2a194348f2b012c3ce4793916e1dbcc48478d8bae4bdc0f286d7247d1e2e34f93108f1315fc48c47838d76010402286ad294a229444f884d26021b8c9be850f099a128c255988113bd1e062af986a8ef315a47ca47778be217f42fa89eb29e256623b5c0730082011403b84d12b52133a3b2c071007e011403b85550cba10f4248c49108851a7611a91348587006c00c82c28d374b94a0246178c8a1c6a302c487267d17ee32894168b4b06140be90748a5f3f8c0c08fca8a5b0104022851d8d4e133a28dd095264a41ba27ed03f2fde426a278c75729cd124e330826489230fe424f447986a64eaa1f3c64b0ca6250a1edc6ad2c290e0e04480df2a9262fa189c5a710e61f349ea42c382c6175a160c05500a218f431a82a683ab07540ebc9150af6244a0eac57f0b022712096c12d0af216044e3412d922615d448b40158b6a00541c940b981e202e2089c3db070504161ee96b6818b0a1c16740b987ba118c24d408d80f601fcb1b922c811712e43554067848e51b200bc5fd0cce192c35d9311116a5b5ca9b938729c5004600891c908964712008c44f089a470a001c003002e3aac06e8df28007005c00880dd000216ac2d88ebf00ce3adc07180e91d223ac40478f312a3a3abc0018eac80cf005c755801100ce10bc956887080cf005c75580dd2792123a02cc2c30001005e02c801701ba00041c786a92792133202cc313002f004406e86a503ae0044033812d1d82041400b86a902260374014922d00b23b1c0708e9301723b0c011808d01163b140d3800103663b441c080bb080a0194031957b311d0236000838f1c8a0232045c3eb040a49b404540b9836600a4b2f8ed704b63b2c0b780b908ce550a05cced10d4a1aa476c850d09b65b42046c0110052597c76b85ab011a15342a38e1e811b3b5c2d58b110a7e2c7202cc0290c7602e419b40179d82004401f80dd0b5616c408f8e9301c20234763951d032e3b0c02c801700ae39541ee82c107cd01662eb8a3a802f000476883811db60164031803d1d8a3a2c0d380170eca204c3e19681018a0752096c01100020e3c2d585ad0b6204b476984791e7a047c02a80571d260384763951d032e39147458a1e88f30004008812d1da65bcc08482c2873b0004b7982c3871e2222096c0dd0585019e06e812d00ce3b4c161c0e301d23a4c7638f1f0a5d019e00880dd025a5b6402d8001071e1aa4b79961b0b5a3cf408f806f00aa015c51b8e931d1603840338ec6825b0044030806301ba00041c785ab0b623b0408282c3073a047c7498ee901c23b1ca8e81971d86391423c805b05920b4413682011d8a04b43e396c688f33b0477485ab17e90e763548011058600a4089965f1dae0374916805b00463b04000838f0d4a16ac26481212d8611e41ce965926fd0e7606e801101761014916806500c600041c78ec3073a095476380e11d2606cc76883810722200472282051d8a069cabd44798b562cbc71785411c850e761f480dd007e18ec9078ecb032e0e5c0b78edb18be526a161c01101ba1a940ebced301c603a47498ec71e620b0a08fc03f0b6216bca624011873a047c00880e51d8e0374b3283ca802316ec1ce80df01ba0044798922b1d2500462dd8491032e047c1f38e5500c2019403180dd0002124c9158ed51d8a3a2c768838109b20ebc23c88110022075a249c5bb01ba48ac75543e78d4a1aa41f3850889230e7407280e701ba3b4c788922b0b75047e1ce811f01ce3b4c07292e31e21047e06e93c907d20e7407280df01ba3a4c763811f0366065c7988e8b1db63b440288eab07d20374000838f0d4a1aa42d585ad1db2143426d8e0f13ce16dc1cb82071e1a054c9a9448f80020e3cb2043e787ba58ca1e5cda100010e760ce8e7a8627053c06e81a285870c2c047828b01a50b061cb85ba8367118c0d9429580020e3c73885cd110906ce2d685af0d35065e1f5806682735f74096412f8b5616b4097411f88ce127a08ec5ab0b623bdca8e938e823703bc78f41198c6618ec2d685b10406079c92a82f301fa5112083c0531b7902be027804d1df502b620696c881171a942d685b103ce0a5418340878e461d8a000c19d266a000476786a91d26022c1f3808700ce02bc0568e8f09fa132a057c6fb0c2d02b6767933500023a4c04385ab01160f9c2d686151d923b1c7698e9d028216bc2d583e70746014402286390c5a16c4102820b1d8a3b0c7a880ad1daa1304220808f006a03fc08d83130f3502b60268ec701d23a7401c850f07aa1a74247935c810f16ac2d7808b07ce0e8c02880450c7218b42d884c5098e3b540438ed308820f54075808f006a041c08f81211d564c7cb14813f03d208141078ec31d8a3b1c01d81a701d21daa043c5af0b56022c2638ed71dbe3b042628ed507ce0e8c20285ad010e0b0c91780671cf618547688ec91d8e123c0b681e9009e0f2c0a2851a8117014408c83e301e2022c0569873010e39ec7478ed71dbe3b040b684c51daa16b4161808b1e623a2c76d86a51d921c1c3708b34815b047408c808b1db63a3c3548e9d09961244c5d8f5105de526a045c3e301e2021c747811d1d861aa4685808b1d3a132c24880ae8117021c73d8ec701ca18ec316811d04ca342c76d85ad058616ac2d783e3074610147478ed701e23b0c0fb8045098a) (ReplayFast.packedGroup 6 0x20a43e082c300e201d41678789315a181402195b72586250cc188479130120a63e086bb105222d442f82c300e201d41678789315a181433a8043133a266c32185fd0d160ab4961893290531814c1f985f12151f0603a80770f1262b430d8605134228f4512835f0f8228d4414983f32221b0c4f694f113aa15d450148298f1262b451289a1058601c403a82cf0c0a010c45a87d32586252cb938479130d1f06321835f0cea1db495887348f3b05c446247898f3a0b0c038804300ea1f04167878922711f060ed8a430f8218123cec1db148618143ce87c1856226923cec78903b6290c30282c300e20104021804500ea1f044d282cf06be415c9ca898b0f3a0b6c16c894d06ea1f143fc8a2910be190cc9188108f3b1e240ed8a430c0a19d438682c300e200fc02280750456084c32481b1059628a48c98fa51e3a1e74414887f1382101c43a47c183b6293c4d286bb03b6290c30286752b6e60fc51488b510be1e760218045300e171c320973a8f2f10348c647898e5e1d7a3c1d8ad04560b0c01f8043008a4e2c4bc899b0c9e06c4189912d22723e2c89783ef0e46101c96e476b8e461daa3bbc8c500e601c4020803f03464e94a6846058c0a0b0c0ed897506a64eac302c2c312da0b0c4a881db12ea62b44b48605036224b43b2c3550cbe2222302c2c300e201d416782c303b625d40218605258624b2302c2c3007e010c30295dd12ae3e3446546058586254c161896300860adc89c87230eca2594899853d12ad17a602180452f8914b61618071007e010c03a8661043a0b3c13241db8eee0b0c02080450a5a17a444f920b03b6255c4db98db13623a844df86bb30be243a0edc5e9113e4c040ed89f311c21dc448c41db8bd2227c90587770c0a076cc6d8041008a236c46e8ea10abe61ac47946058bd2227c9058777058622144b1855f2621076e2f4889f24161ddcc6d860503b614ec32286670f2e1e244ef986b25fa4c143c1835b02b64e5419c897d043a5c6c49e4797808601d403b9239008a0104750861b0c0a1c44397875900e601c400d80190336058cb95879d0b6a449a302c043247217a444f930113ee23943b8891c8bd314b40ed853b0eee1914333804330ea51ec38d86b5067617a445a885f0c0a48e49d589808c0b0b0c021804512ae26ec4bd85c7291617c4c2e89368bd30114020852d0eee076c29d947b30ea1ab42f48ea10d2a1e2498845e9808626fc91c8a248a5b076c29d87770c8a1c443978071007e010c0228077080a128429684870c0a1d648a68fbd0bd2229ca5293ff0f761c6c4398a25046e522c4a545e980e201dc3bb8405094200fc29684870e221cbc30287591f7a01148e68407008645347a4866703b614ec2f486450e1a0b0c42f886f0d121a3c2f885b50b8e28944b4827100bd181629687770cce076c29d85e931b6121c32282c3008201147508961272a25f435a98eb132517a624386450586010c02288b51162217c94886890d1e1eec38d85f105520cec2e397af12d20ab44a1452d8eee199c02080450a5a14dc75089e10f2e27ca296c2c312ca076c29d87770d761ab4c3a889f241660fc4cc41db8ed6076c020804509a2143c3bb8ea10f1214b4c6c89e10c0a277a296c8b725561dbcad089f283b71ddc3228041008a076c4db876b1d4226c4c6d89b3116229d429f92910d6a1c6c4bd833b2755076e020804503b61e24750876a83b7011401f843d08fa010c91c87770c8a01043b58ea10a5a625c2f881da8a5b1ddc43f887d2522482cc6c87c113c2631c4ef41db808a01043b58ea100e21ddc1618075007e01dc21e849f07f2110c33082cb0c56010c91c852d00e6006c41588590d6617fc2f98601111617a492784631f22453c89a904d1fda05cc072804903b604dc83e485980e20b0c03a82cb0086282c4fb8969128614fc1569132905701c43bb82c300ea0b2c01f882b10b2282c4fb8969128614fc1568f9e90b31ddc038803f008a1acc2f985b511163ed492785e890571ddc388872f00e220ac35985f30b6a222c2f4924f10b1222e50689e714ea27e242cc0450ebe474a415c7770cce282c4f289f712861b0c11b92488f071ddc33389ed2736280a3bbc777130a1ad4161896d0cea20ac50893ff113e482c3c189eb0d8621623c1c2c312da01040228ea1147a222c4904777a72a28f435686bb058625b433a882b0e5e010c0228a1127fe1e0c44f85f12416171c3998779144215943bb89d091171aecc2f48858586010402286bb0d8625c47508960905722144158041008601144de8985128a48e43308a210c96251c44586bb0d8628f475089ea928f0b0c4b6835f1339222e35a82c312da19d4a24833b11130874b18488590560b0c0388075137a25141678043247920ae1618041008622144b689bd24722884178899d067664c4155835f10552216161804312da26f44c2899d042648e41a0923705565c6451048738d5a1ad44c348598aca1cca41cd311106f1f74c3a4835944220a44de482d929a62b44a1482b861a1752414c043008a19642e44827a6a24bf2408c6670d15201611183652b112006039807100ea01dc391962103460d0c85d47c78cce577a3e2c043008a52223e0ca2131b227923dec04b03b51eee35993fe8f131e244f0855f13bd1e262b287888f3b010401f804520be3edc0b290a48f37)))) (q (q (ReplayFast.packedGroup 6 0x10403a82cf134a0ac482a482d8ed6101c161807100ea0b6441682cf134a0ac48b6482d905a101c161807300e201d416789a5064e0ac43e2919f14521bec2da919c905b101c1618071008a01d416789a505624632137c4810c8e01c403b80d3080a126c3b580410086011438586b504de1c5c38a882b081e451c16d905c9057010401f80431eda0b6c7c74453807e011480a840f1ec909be24086470cee0fc4038807701a6101424d81db00320b0c06b876b003a01d4453889f1046217c34786890be220ac2298e95074a616cc08826f03ce3fca415c4810c8e0104021827904e609dcc2d8efd1e563a9477682f305b23c8a414c63d087d181615697248bab1ad4c3a40d381a6076e0ed89a91492101c52a82c312ee1dacab788a710be5b8c3229809143617c40ed8a49080e26a41618977056201c403a82cf00860114243875f1386648c2f48a2a81a71dac20382c30baa20a4069897512ca254c3e0956f113e4c041b396a712c2258ca02852d12ad034e2ea8829055a0ac400c82c300e2034c154867f0ed6101c01f804300ee269449986b50c8a09844cc833b0e2e22a43b7852d0c0a263c250862f11a6121c23b8559269120a62ea876b080e0b0c5218829147a20ac4ce971d06820c444a2852d137a23b4975921490572674161882b12d920a63b5840714861ad42ea867f05860d9cb53957d13d615644ce89fd27ee5c744de852d128917561b396a71052175433f86d323fa1d3c2ac8835105921660c4906a906b1dac35a84070586010c022899d12a6264c3b189950df64fdc2e3898f0a5a266cb8d8932905b1b4c00d8073026e0c1a414c5d5080e26922eac5d5080e0b0c4ba892506ba006403880d300ea0b3c3b580730082010c0d09031217a3f5c92390a703160b6483582f5217117563b585d52ade22ac3b48341058601c403a82cf00e6010402181a12062429c16c837c8bab1dac1a086b5058625b450888290baa20ae1ae892090530b0c0388075059e1dac039804100860684818879d85b2429a2eac3750baa1fd4c7b88348f071d8ca7d476b83b626341b3897905862544483835d00e226141588075059e01cc0d090bc8ecb120c1d491d88c0b00fc02193b088f31b4c1b38304880f11e4203876512f1101e169840700e201dc3b586050e52197425082c300ea197c1658765315a010c4a9899b133a24cc4c781b1055a1e0a203c0710ed60b0c03a86050e52197c16589651422101c49f4765858601c403a82cf05861d94b8e86050ed600fc021879ba2fe3e9411b91388ecb1dac01f804304c225143b5803f00860984161892d0c0a0104158917f20ae1e747d246058ed61814c568711058601cc038803f008601d403b87572756186c167832704c21d943cd894b105a24b4498894506220ac42fe91708f3762b430287570ed64eac01f8043058601c403a82cf04c21d94b8e879b144a5b544c3479b8ed601d4302875700ee62b430d82c300e20b3c9d5803f008609843b2971d105201cc193916b0f3520a601f8043226e3e8c11b917c8ecb01d403b861b0586254c4cd8979126626844ce85fd0ec91dae1a9876a8f830b0cb8e82b112591dae3e0876b00ea01cc3e083270c0a0b0c00e86d329f60d9c33c95ee8f8318143ab87c1100319e4a7d47c18c0a0d9c00e80750586079c30286c70eae62b403b94c70e9e185431987012d1e0c2a3c4c041007e4ea216fc6b705bd1d961618071008601d411582ad03620b2c89b46058eca076c4d488fb00e601c40d18605058625dc020803f129e4e2c155834320623dd485d81730e46430a3bbc72321a518160ed807300e201d43028a510eee26344d483270622068c86c477783b65c3c4a782c300e601c401f80432716068c857460583b6181423c898c8c0b076c4d481db140e488c4e18a1b008a010475089ef280a21043e998ad14560b0c4bb97272a0e253a008c011202a405c22490128627193c1894407b15a01c401f8043008a01dc1568a0b12fe06c47c5912f244612844db840b2261076e30287890f82076c4ce86750e1a101c4998213055a4e54c56899b058601c403a82cf008625e40d891390eee44b41a488d28f07121c898477786761c843c144078eca1e220edc7c1272a0b0c0388075059e1e2402192c3080e181441482b106be0b0c0388075059e1e2433a81db105a24c4400882b0eee2164462482b8c8601040218045225a41448bb82d90b6a55aa400c33f1189101e038807500e601dc2038343067a5882203c8290c92181410982b1058601c403a82cf0f1219d4386803f00860114415912d22fe3e5c8bb8f0710e606c42da974307de101c4bd865d1002110a439c789058601c403a82cf0c0a20a4158882b00824144021912d06be62b433a898114160b64413856d123920ae302882905620d7c161807100ea0b3c3c498ad008200fc442882b10e62392442c60510520ac41af82c300e201d41678789008200fc467887390b2415c7d297fb02ca0cac851485980e601c4020803f0e46068c9dd832b2eb520ae414860505620d7cb9387d3142920a6161807100ea0b3c3c498ad0c0a19d4386803f008601145108479258626144a2833d0426193c3e881b12e3a648c7c5912f225a0c4c3918721080e0fbc22189bc8f8320ac41487c1058601c403a82cf0f12181402192c3128a60c423c89849057) (q (ReplayFast.packedGroup 6 0x144945847491db61ac9da914291cb12ac29084ca90e72874504887312562386035806900a2014c0cd93b727712376315862f08e9236e0c4907091b33e0c886840b21f1234e02b80530a421b2c284488ba8621be4a14483589b2407a096c58d106a04b444589cb119f231444448cba10a112c84448c580d601a40d0488b825a01ac03481a1111622244e3488b825a222496288d89113015c028910f1fc6112c88248858b32443a41ac58d143a28244ee855d106a21ce2a088fc906b015c0289022905b11bc235863e90570bbc1ac42fb8296446417d4821904a221a129c6730ad212941fa825309ba1664228480d888e0524c15855d17c11e46008965c87575444a8b8a7681971e4440680cb001e0eaa1cac381078e0e523ffd6bd2cbe13423e2d8590b151f0600980bb04b2024a3c4c4ab0d964e223b5c6d90b1a140a38ec07d00f618622e9c6bf0cd20ea42fc85d31042114233bc0110c2634922f4c56d2a1664422e2c57b0b022f1a296c6f12d9d13ee1f49546893700e401b8f6688a70c7466197132f2a5ce4bfb44078c861afc28995e487cf1afc28995c4864f19a442f88230902513a16ec3f10cd21142161c27904ee457a138cfff1fea09d4806426f84de395c2a58b4484df15242a78b2683b71b2c68440d3890e50142ad9301109e622203bc64904260ab411d4075a1e60dc486c407381e25572038c3d10721010e11280d101410106195810d061500fe00880fd1a4a0e5c381401b807a102c1e787f0803318ac31b82688023004403880730082010c178819900364e5416183512716101c01f8763003242bc462401b8022010402182f106a2006c008804100860bc41a882c312a624cc156899c80370b0cb8e87c112890066008807100e6010402182f103320b0c1a8938b003600640b18788803f3f5c13e90b08023101c16180710032010c03a876b01a6035c00882cf003e17c403b8975148627644e089a50bd214b41588a29129a06c441a8fe880ef004403b80d3135a26f44c782c312ae19143b5956f114e217cc048483136d01de00f85f10586034c3b585e90a5a0f9c03b8945125a24cc49d956f114e217cc85893e80ef1dac35a82c301a601dc4b6895b12a619a4b73848312c901de3b5801f0be217a403b81db2e36266a0edc01f0be217a43b580770cd61ad406996e72e3627342418a0a80ef14b400f85f10bd20b0c0388075059e1dac2038043133a2884b8e83592da9007e008876b0086007c03b89bd133a14b44a287d12472288203bc01f00221dac203866b00ee26944c786b50c8a14b4499834b055a3bba03bc01f00221dac2038043008a2704296894d0fa248e451440459cca55ba00fc2c30022034c3b5840712ea25b44ad895712a61ad433496170a5a24b200ed003231209f48ab401181a600444c880d3058600444ad89d10cd6101c4ec86510ed655bc15888a710be1a3c24389c8802309bc161896d0cd21dac20389750d6a1204008892d2dce254a008c2c304de25b42408669080e25d432883f100e201dc06984050936076c3b5801d008601d40088559003e1714453882310be114434483a50be2114cc0881e712d61734894401f83b61dac0208043008a01d403b914720ba0b648d68271003e0b749a187c50c290b7603980750ffd007e0ed80450002034c00f807723960b74c0884fb07790b76161801d003e011403a807703ce0efc4b591650b9a470a138c0450e8a4732008c2c304de25b4240807100ee034c202849b03b61dac03980410086011403a827100221f8416e914720ba0b648d683270df60bccbda42dd85ba076c00887e1058609bc4b684810cd2101c4ba865100e201dc06984050936006406b876b00861714453885f0d1217c422997b51fd60bf483d818b1205171632886b50e2e1c54207882a88a70b0c02180450be216d42e242dd858609bc4b684810cd2101c4ba86510ed61ad4038807701a6101424d8041007e010c02291c91f76418c16e914a80230b0c137896d090219a420389750ca21dac35a807100ee034c202849b0032035c020803f003a007c021804500ea079c1df896b002219dc229844f1f76418c8a59167081e1c72229c2c304de25b42408669080e25d4328876b0d6a01c403b80d3080a126c00c80d70082010c7f58fc708a63fcc38ec2db0e3a1734b014677880e0b0c4ba86510d6a010401f80431f7241848a482dd881e0b6c38e88a710be1f1434485b512d109c6161826f12da1204038807701a6101424d81db003e51741df82712b3e47ba138c2c3003201c406980d7203909be137887300e20b0c03a8271059601dc06984050936006406b876b007e0b741568885046620b47b242dd8caa084c03882c300ea09c4165867707e201dc069840509361dac203804100863c4c82a91311e1e0b7416d88752f4221fc453868f0e2e290a137c271080e2514137894c90e71204439482d808200fc0218f6d1f1e3e7416c827904ee3862138c82d04e221ce23f8a1084e3101c4168a430ed61ad4385867700e201dc06984050936076c00c82c301ae01d44398e9508a64ff445397e3059e3ff41b38271201521ce4168872910b01c403b80d3080a126c00c82c301ae010c7f58873818e2482416c07100ee034c202849b00320b0c06b840700861204137882d1fd620d60638924905b20b420382c300e2) (ReplayFast.packedGroup 6 0x204a4742118416084417749678d664fda4abc647090e62924a0c655254920de32895d12809209641b98da8ff71d7c38047e384620dcc16a8c228faf0b8c0e247d585ca25ca3d0c0f70496024cb62478f8d76157c399473b8eae4fc2398c6690906262a350d6a7026d18a631482b7055a3282314cd41055632ea16fc6c105be2e62259c23f0abe513216fc6c117b21b042598bfb05be1a5453586a1306a227c90580c917c912ce36084b30bae2dbc33a86c3179a247c35c895b06aa29ac5ac8bd90c522eac2aa95f317ca06742a08ed68c53084c1f997590caa1f5c31444b38d8229ac36084b317ca15045ec46a18a8e2f62259c6c109662f642af8be48967056c36082df17b21b0434f8533108608fc5f242df8d761b0c3608bf90d721a8434f872f06b61cc49b2873b179a259c4ab84b317060cec19c8a6b1732056c1af8bd92e3e2dbc16f87230e4206745f285411dae4474afe858d0716521216fc35b30262d6416f853b0a8a1c9c32e8baa85bf2f34299883f0fc663249e68bef061a0b7a39dc7310d822fec5cc835f16de175cbba815b067629ac5ec86df8d2a1a7c2a3894082731c6c38c861d0d2a4c4a064c55f047e1cdc97e884329b500369068e58801707b43d0878f0192002c00681388c4b081c1754253847e20cc41283a904a508fe2af88b70e6e157c45b92fd0d86157c45b991113261cbcacc86730c4a08fc2a08af725ee2c1a11fc6250abe1cbc11f86df0b1a0d948df46df8abe189445b899332221cbc3c695988c4b157c45b899332221cbcacc86750d8616b44ce423f93322684391833b133614ec2af88b73222264c3fd872f2b321b2411f92f50e6e4bf434f86230cea14c4980884f0c4a2bdc3c686dc8c4b6344ae68376847f26642af88b713421c8cc88823f2a0e30f211fc9990abe22dcc888ad10aaa35044c9872f2b32268419d899b0faa195436f80a50e7651a4312823f035e06c46ba86092541268645b89a08dbf157c45b99110dbd26862af899332221cbcacc873725fa1b0c33a85ad2eea2676af98ccc9337157c45b9519322228f24ccc53b0abe22dcc8888a91332266c97a873725fa1a5430e86750e2a339c6fd92f71c35266e2af88b729c926662af88b729ca157c45b92fd0a7622dc454855f0c3a2664a8287369333157c45b89931c2e3384af98365033a3b324c9c66d1c8104ce09989930ab226642bb978d1bcd2666099899317c91e7e255879e932715644ca41338ab204cc4c989958cf234424c9c559026615742b0978d177904ce099855f0ac22ff24c6c1ff2f9d04ce099898c931f155c7a04133931e15642af80ed04da04cc2ad856117a502f604980bc93234694391917c82671b5c33d97df25b20eeca7881e3040a1e7c258840128c211ec1f580f1010a4a548ca81330cb2186a3cfd4f125b208140f183bb0dae19ecbef879f0a0661f409a814d07fe25ac23d498f8ac2157c2ad8bfd131a2ddc97b8bd2931b15742b0855f1789262e2cd980d0d1126261569776930f03f4180839f093d2616092802f03890e36166838c930300dc01d803d0072412c7b48435208d25fe3228d9331b525f61f9943492f70d1c2a3871a92f31b1c3824415806e00f41f88647090210524bbc8cd257e4ae24bac0f5059525c62a3871b250a62d20e1c65b043a0d44bcb81c324765e0a4b6d4a52662529a08ccae9124a389a008c0110231041e008810692d700449a9496980222ffa3cfc0110f3d0ee600883b892cf0044c33439780220e5a4b2c0111a49258e008947092c30044a37460f8022183a4afc01128f1256e00894ca92af0044a6944b1802212c24a9c01124b912ce00884b292a300449f0494f80224f7a1c5c0110715253600893c087ff00441ff43fb80220fea166c0110599252e00892ba928f004492a49458022493201ac011006902160088084925b19d44964797928a1e5c8cc840b231d1e5e2078796928b3e7c7ce84091f35250e7d78233228925069fc8532927f0a94b38493d8d0219e40f3493b9fce062483c49378956562a499c35f1c6924c62ad8a90802b07dc00a492d8d864d3a3b6c6430ed90b7624082dc81a714f4069492b87d63af2492c5411b6105263978148870f18d41c347b783d61eda004c13b0011010e200804292430d14c00478d86ca1e3248ec1eb2d8d234e25588d2923305440a98708921f18d44af42818e1e0a023b6c6650ed91f7e38687de92171abcadd49078e1e5f822dcc6b10b71240e32495e291f75f2486141178d5e5cb2054c03d2d15006e02a8a52801f191cbdf40098202045a002c40b00121e140548005001e006a479d0f3224a063c7f343ab87560d3c1a3834d184523861b5868129b922be00883a1095e0b341fd80b50885043e1858305021e5d02439c3532ee91b7e39786c30d823554afa86de8b53197492d41a18ebe4492096c05100ae04b423981a10b150b062a688e8834323cc16085a91222245c29e806b00d2248c0d08487221916a616088f30b5226d446f854b11c116a616088f311c214f42a088d6858323cc0968873123626e450989f500a2015c46e84730ab2199c2d486832dfe0b041ad8893141e1b0439d88af095628644698a3e91271b54bef45a993ea01544b385a925b2283a2d4c3630c8e199c1f9870d0b52224c45a88af10de28641099883128123ce09683f900ae))) (q (ReplayFast.packedGroup 6 0x3f12056c47d1bc61e14aac87990f0e38646f990d31eee02b47ec4e19a23e3f940568f868f0b11f46f187851f95385e11196689c1f182464549af890e120c4d7493b927643ca706c0491f9536de01c965a9b63123409d90c6992f36c409dcdb70a6d029e0a0813b20d902267f38f890112029a004d03b1efe002464b90709c0f1be43b14e058e9e162a6f9c3d703fa1ef26f8c6fd2be614aa6f6cf7501ce42fa6f2cfd701be3dd26f1cde51bc5379e24384831745379607380e31ec5378e7bf80df1fbd377e8508fe702fa41e24e3c6cd138d377685f90c720d60f5c3de4785809200e47b7907720e641b4b6681410f09236e46d90e89baf02b41eb804b027a07f49b84dd5ace225a4a00849e801300e47ec8fdf1f963f940a0804b001207f41eb948c89b7136cb354dbdaa5e54ac7fe4db78bf238f26d8cbcd0bfa36426d0cfd720d6062c8624693973a17f45cb46918d2618743484d978c8a1ab47774d95afd60adc1588c149b2734fc2a18d58814f3e2482280a720f134ce29f89ba892312442504d2da7661acca984d2585623072657cc0f056230c24aac2ad195d24d64978955055a24d268cd0591f4e401c64b9080996b12046a549eb996a27ac65c4d0981c23f7a4ecc23313b1338607080e51ec5335e37e8762990f60746434cbb879a1ef21c4d443077a0e242674c978112029a187d067061e423a497c2b7056224ba3bec77d2a51321e61c82ad19513216255858a990701b40e34c8180b21d8c3af86c70e0e14a447296a284d709ac09b4c7f81ee128263ac6d3060931ae82187bd20ed183e1fd860e97fb15942ad8b1a8f0b2ff43c2430f8a56134c448830f2ab1319601e87f098bf15846f24c5b8e8a1d72626c62d0c7210fa61dcf85213a05ac8714c19983245bc0f9913c983307d40fc913283db306461d81fb03da456a61dcc1922a207c48b84c1983de07f40fc915697ff45740f6917297fb07f4bf84bf9885a264a5e6ca3d090e120c6ca4bc78daa1422209c0a308252eae0b3816b1ecd2e0e9cc903496ef146c0c1817f1f95002e13b800a8f6b139c35545a594ce29b40e88a5c8a5f1ed42d2852e8f6b3f4c834818b2139029e3da80a688172ddc2058fbf08123eda205c40b081a47425bbd1cd1f7a103c8f6444da04e1134224901a928707d40fc9138800b0f3c002479b8f363e4c4a14b6f95862d5e563940515912cd62af8afe95c72b0c29e8ac887330e6401a4a97890619a4322853f2ba64e341b792de95231f74a614a85890619a41fa853f08a24cc4c3a4a558d5a633a529cad115a62b2c5638ac901a62b0a528d12102ee3e22527d12102d24112524c4a5283662d2521c0f52f3d1e4e3c98778947f191c42f88190822628c3444a3b8b5a53e20aac3fb255d03ee0aa80fb0f2128d625285730a6528ce10c8a2b8b56196c31f4a29821251aa512c70f090e0fcc347887f2592627443a496b80a225aa511d76d0ec106ae0d581c48287050c0a29032944318e43198474943b2e445d085711725027604b809d054524de49b973890970f8c425449981fa126204cc28701310a9eac8883a80835dd42eb822306d61b4c340830506160a7c1538041029603bc350940a82730d1ca28889f0271286e35d948089bf137c1bb4a198d06630250ad0f7081e3dfa509cfdf216609dc85f4a118c5a1c9a506c587139646da505cb010ae22c3a504ce150999281e243928693df27444f78bed1c1a15cc7144a0387f219ec23a49fd8be636da4fcc055040a02124fbd3cf1f1927d626195d693e705c482049ef93de610c5ea49ef8af2614a34ecfad0d3a08c411b8fa08d3b1a747c849ed9ef6436c0b8903693d7335c2408cc093cf121c23f8af693cb2c8456f848115e12786364861493bf08dc4ecc5b513652756365934c93a327442b685670ac238124e8c9d117c2156c5e949d18aca157c5e349cd9fa215b42b485651769272e6ee89ca829305242af856d176d272e6ea936b1c510a4e14993dd0c7d27261a993268e27187c34c87130a6126fe243950a937b15b4c8849b3936630ea4dcc6bb136f0d7c9d3983e8f57151c3d549b5ae2649ac9c949b3950a31d44d98c87137e31aa4d9cc75187626cc60c89b506ce31ac64289c9136630644db8a8516ae0d1c1ae856102ba067484a8ecd21de1d0439e86ab0946491429996ef10861904ae749b398d6088c1b489b72eda1cf44dc9329066226cc3ab872319021844641819d137a447a4d9c9b92eda2a144e58c650b0a26cc62d49cb990a1294bb6855904460da45428339068e056c29988431152535438d49c9937231aa4dacb57136a31aa4dbc367136d271e18e8702936f30eca738c19136e30eca738c1906ba2d5a4e1c367280526a62a589a893830d4cc2249bf8abe15044e088b1259226fc5ab819d02ba1dc429a8c8507e631342aa95dd21da0cac84d49c1819226fe1b08b56937b17c42fc956d18fd26ee2cf88a10e3526de1368c810592462a4dac35d0ac226ec62683f30a7a26d44db8534937709b44dc92230aaa0b2464082b1230a1d148d149b98a822a124dbc15d150926d6980884f0b3e121c64049b396ae0fd46408c750a82120c4d249b18be6520a4d6c10902c526a61f98487134b15840ae92e50a6926863879292933b084c64b499b8cfa088c1b281e50bae1e3495e8097054d26661a18faa9327) (q (ReplayFast.packedGroup 6 0x335c10e82651c8e11e23c2c6330d55006e00487230036149c3b1401b8e821d140048723098216242ab83f90cc210fc24a8f1d048a006c1cb87630a521e14a9d4f1d8b120024391855707f21304330843f092a1cf43a284c31e3a1d8c66b852905de07049b280849e3b0024391855709821d1433087631c0e335c10e82651c8e54ea789d0fd1d923ab474e4c21984239ea784c24100113aee2d786390935390632d96b281e73e0c0b5909a80133aec00480f30cfe0d9cabe4de39dae3b2c0b78ec085870b0c1384a2182b2592429540099d7603cc39e87450cfe1bf40048a212e720c1a510c05925ad002600485270df203cc39e8c7f2d3e378c04584e989d228826f1c67f0e8a51d4720824d1e3a133a6eec3f92e65002600497390dfa320639e8eb28883297c2438a66801303cc33f805925ae03cc0ce867f0e8a149c37e87571bc611046ee86f9190214a411584fb001203bc7894ddd80b2093c12b82450c7e10041fc8385099e0bbc92297a48883378c3ab86fd0df203cc39e87450ab2067433f8f091e463bfc6408ec50882119c96b847d0a1e3c9428d96cf12cf553419844419d8a39e422089671bba58124b3cacd15922b1c56a896715853c263ab85290e7a1d14784808b0c5a18ec7958f189e131d5c37e86f90e7a3c22792ca6514ce297c99f8a709e3f09d413c8fd49bc71be439e85ab2abe2812004cde300113c3e5648acb15aa4cfc5614ddd9c863772079cebb0df203cc50286ef0b56557a692d0cf21d20db486e45e5a186349481840f38b1203ca0ddc2ef2f4903ce7878ebb0dde149c0dd84c51e4a3c7c9e480f31e46022c316863b0bca3cae17482649e4b125c9b78661088618e40454f239dfe022a78fcebb03763c3c37786f91e23398c04541bb9e2206ea75fc037087a1fc44f2975b0d0e3afa0ddcf1f1d7655f437e8f23038206ec49e97129e4749e423c4f1f9d760164afe8ebb2afa18ac31b8f0f04ca3c7643283389e33494cbd24f158c5a18ec1344f138f0a0c0a787cebb0dde1bf478797390b76022a788c7431a213c3e75d86f90eae1bbc37e8f0999023aca783c24704b218fa77fc62d0c76099a77ecf8721ca05dc88f4efbadbe1d8a77cc72f0b053bbe21e8ec51d7a27948884eedabba1d8a770c1370da65642767ca6b0bf229ba766d0bb0d0e437273cc62f294534669db8084815b18acc2b40099d8a39e405690dd1a320b5c0044ec59d8a3b347b38177207d3b360ba979d1f053b167bc979d206938be872904302e23e1a6e0c5fd0bf237026dec05b0ec52b66bad89e70d0e38ba4f3cdbd213e05a488f49e593ca279c2418ad89d7f410c7c38165213d3af6b22960884bb3af481d4249849209723f8cded0fe242fa75ed09902ca3dfa2c1c52f17de427c888911f1fca160c8914e118a5e2fbc7084ebbb1061d8a211c4230a3938467c3911f1fca448cb4d909e8dd712dcade44418cc21102374c6e90d2a1baa5f9d11f1f0e41dc5f9904302e63842692c1731ee930fe862837121dd255661f82b712a930fe6928c3e9d730a7415180550c7a0884112838c9d6f0ffc23a4eb58a7a358a759c367060d302e15b82b1181504ce0998d949cdf328c1568c32979b2f3429b438d871a00d2509d80d0d1d173637c96ae889f1be474a43cd9d3636f48888a13219e44047ef844f1a1242cc01c8141079a1734a2c4e2fa222433c87490bf06e235ca4c8ce2f13210b6e116827307050b6673782db20b60b648a04eb186ba42f2756c1412cad1e76818879d2171113e8878fdf089e4402737c2db05ae0b548244e5b8c8a1924c4a4803900639bc72d4ea5930633e476942dba276416416d91aa9d37013c02680491fe13a561f6931a9d2350a41f68df2806f00e401e80371ed5389e71396ac9d1324fc2c28496814f029c815813d20651fc674490f5220243dc8868f7f219e41c41c0840f03f204f43f84e8f9bce2ea22a8d0bd20d63f5c2a890309d13013c02590829afb146c5f74cf99a0a120c67c4d7787da186ca1f807f07bd35ce6be8d731aed3a0e9a3975c9ce3184c738449b87826402056c0ad0935386671a8e189d0316b43088e629bdb37b407480e51efd39e624d903a9b630fa42679691092131ae30892731bba31ac0728db11efd39c615293370a5538be8c88e2f1f4539965b282ad169539861f484909a17391468589b284c300041308e811e123c6c4ef8ee09cb3025c23b4ddda4e636f485f8ddd1ee930766438d9505620adc6078c1301a6307272bc483090e34e25f9cfe51cb241da5f7ce5717e617e45f743df87be4fba72cc18921e1395e2fe99169cab1b4c1834d7d8bfa35f2723d607140a49e2721c6872b62375a5a3c2b1168d37ce30c86110416602a5bbd0bf219e0dcc86e451b8a362ddc7e9818920d136c60748db09b7b37cc81d4d099a1236f2720c38f0002096c12f824d0b860e1431f4cbb8e7e1aaa635cc6b220241c481d8cbb222138f60f981f9215131ae3438c6a9a1303a46844e3583f607cc0fc8a27227d364e6c98d6e9c5f5bc48014e19944e3862635cc6b0792441a6eec47d01ce3772713c5b10d55289e0f48a2703d938660fa81fd226d383611889b29be740c434390429baf42e434390d693fb27f46da4799aa7e1aaa3c3c04b1c191e1602a82010109126e3c2903f09363f148158f672066375c821478581c6) (ReplayFast.packedGroup 6 0x19fc0048059066a1d8c1528e890a5619740a6863f28da36c41c483a11aed0e26c0893fb1afa2fca19ac0590e7a1d1429486fd04d60c1a16cc33505910a4652b976914d5079e0ce8009124a1d8c15281e7096a130404385550182006c529829124864012148c0091ce2067417e87630e7a1d14a148403144207341c482d883cf00dc492876305fa002473882a50e7a1d1433f8059077a0a4451081591be21aac2e683df00de51041f2830b095e50a493582f106761c840f381df1d725c0c16641e78ec650a40ce87450cfe111c94a81e70a3611d46be802b07f2279c916855113210a4601b89250ec601641de80091ce20a9439e87450cfe0f346bb90050cae11ac220928308da20b414885ee8883067494a851b0aa25d6c52984412c09154660e8e6488d70fe498443cd806e24943b18059077a002473882a5033a1d1433f83cd250611b4b3d981108d65774b6f801b16ee3af468d446b88d601643b1872129090f363b1819d0e8a19fc1e6846d2c7e4a54c08865715b231aa1e6c19d0a360f3452c8a5d056215421e6d75b079a581473249258e7a1d1400481bb8df21bf43ab81ba905342ec7ba817721851fc685d8f7502e240c23c2cc8727ca14fc6ca46eb8be62a1a2c1c63110510e2668d8687124a375c1b690bc83db0ff40504037806e0e2451483890972490c1c485892e72002401b967b03da55d426195610e5e1e1437593fb0b051e16004803703da0a9406046eb889e5b2a1c4c589006e07b4ab08009054a0304916802d2d423bb400482a5018248b41fe96d92cf6021c15293c905fa4c24a77981105fa53bc02c83bd1df10bce332866915e900de0f695610dd6398471a8036850b05bc0bb8f7081ab2ec42a38ba6806f00dc3c286cf0b5a03542c487e1050a12d435542858cf21b3ca2083890bde0bcc17640378f0a19e4367944103da00dc2c480870fc20e2417985ee806f1e1433c86cf288207b400485890fc2021c1c480370bde04ce14282c8806f1e143679441071207b40ce893f0b1216b41de85cb00121aac25b8037026627943f84133aeda62c409985e48f0b07b406a800905fa39543c284b51d1e1d8c74886d308053a3e3c281ed010d1e1672a878503da24fc0ce8e611df63bba730c0d503da0d4c3b14e55896e0f9493295bc8dd71bac21e8c4d2b951bae1c780010dd504ee09d854d100538d60f684c309721d8c396862d2b792dde6b98efd14a5100e35585b1038e0bc206ac40312e612e40a981252486173426284c303da00a415280d5033a002417e89850b8e494c2c48e10921f55b475e4403880607b45bb85550cba0a9402c8799121e12dc65d858923f92dde0f68762880707b45108e350e7e398420181ed05fa24fc0048e7116ee3b1425a972f038a3a943554e3583da2884730840303da24fc0048e711c6a59fc72a4e6183da331a201c24100b207b415293c905fa24fc00487631ce2288439083bd1cc21d0c39f8329065632ec31f955f095a5a842018ebf00565d2ca774e6180b20ef472a4e3580362dde4f28b7714a525ae045843b8c5a18e421d437186e242ea438c62d0c72110a0f6c1ed0b1221c4377896b2ea134961d58a8d067a2afa4b5c527065655f431586350c661aacaaf84b508864dbc21d49259d9a4392438c589086d0f36bad868713cd0e661fd839907190b6669282d9155507b637786f90012125c49288712efe3c4437c8009124a02fc01696a1302200a401580c100f65dfc438967b2e8a125c29486ef0dfa63c409b852f1a3252bc0f381ed0799249600486f90dde24944b58497011652bc164819d1cc525ae49286fd0dde1d144b54ae995d24dec587496b811618ec4b58338924b1d5c37e8009124a06742ab84970a1e3b1471a4e4384fa454a71ac9e51c6a2ddc98382c89c6b2b2c7878ac70ab62b22641c2b1055a29e2492c3670eae00241ac86ef124a1be4abe862b0c66557c2e089b4924b1bbc37e896b0eae155c49241bb83762fa631d8338924b002437c86fd0dde1d5c3a28be88233249408c854f0a8e36aa5f4c05903772fa419c86ab2abe06ec31889630b82320a70cc1672135381e0b490989a37581472190c69a33379c747848117712eae37e8306970706a449e47999cc210f23a9c2572745006670c8e35225607dc8b84009801200643cc8009096a346c2ab43bd829a3b8200cc009098612d400c964f0a4e1bf4377852917562e0c0488753080a02dc9e495150b5e16b40008ebb0bee0ef468c80a7000607a46eac0a91da12e0e5c19655001212d437786aa97572e0c3a2947497070d9c0048019096a130c37e86ef0eae2e0cabe86332bf92e0e12d8745037625aeb428eb28033002425a924300311e662aa8762863340ec0b88f7e80372e0c5d598192059006600484b50032346c3b140198012006c261950d1baa1bbc004801b096a0c643cc80192f6625aa6eac01b1dfe39e4056896ba55e1d4e3a980088f0b1be480247538eae155a1e0ceff0d550bf6041875280370024260872300360bf43b185270dde09041b3957d2aaa0774a6042fd8036002439184c1096a130c78486611e3a1d8c7038cd70a4e1bbc29487852afa56f42d7863907820bbc21f81c1195625ac6ea806901ba0cac610894f12a203fc17e8ef71d363c4a78ecf091e3a0022791c80302761914999871a9e3b198439184c11c0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x558caca8610801707b40ce9223077a53bcab18611040a029c36a82111cc2550c6ef8d09001500de0ce852103da0efc41b80370a42131425c81ed033a0224b8f92c722f60cac9db8a290212022c01a83512b6a57d44c884eb012e027430d88f31afa0f948d34089806e14841f48153098a07b41df819d0112125418784310a461704a78813a8a4737944fc92d8861f0fe49f884c50a1e1e644c88dc30cb2022c27584ef1c0e11ec7708dc0811300dc1f481ed033a4dbc6e1808b0da213ac75f40378a4212ac0f6819d077e20dcacd861b101a148c1f48089061e24ec01b83cd28aa10849b78ae90a3a11842329678861f0cb41f48eb901e211a4a1392d72ece5d344a3882a806f29a401b830e901b1484255959b0c3607b41df832b0111186e30894ef268e143610292d88113067452784ab2b360fa4044936f29e224fa044c19d149e12acacd90c9224e3af4a788eb92242022474743bf877e1434911808b092e59c427584ef0e4e03c48ee450da8620fa40ce85232446125c63f967100f603c430d893b079a53c4767830e877f50c41f4819d077e488c0458c7f2ce213ac36a80f1065632d21dfd43107d206742559223092e31fcb3884cf00f60e8c30d92c729e2372489341ed901a14843b1805903da2fa41a9917a83db203402c851f0a421d840ce85ab0e8a0cac78481ed1d02033e35286a90e8a360402c85230a3e0efc090894b0a1a59c463f80cf129d1436000838f10e2047c52c95eb28010efe3528973024a0da4b3c8a59005201ca0f6c6a50d5216b42d5863b0b5e0efc28681071d023ae49b781ed092d3c262d685ab0c223bf65f78eda8aef3bf45788577161d3bf62b0856b15dd3bee77d8b270af22c3a77dc5610ada2c6a77cc4ab309920362908ef882932034c15814917893be6255984d0ec117a61b085e8800b039c0024d2d8c9634b24c4c64913113bde32298a68b8b15d42e244578d8a115a777c365265113a62748a269d671b4c75941eb8dfe5a620dac1eb03691f5e10487d6970707fc5c1427f8cd609fa01fc3e9007d005e35880169dd31994b0943b98daa0ee2770ca6514e6157c5334859a17a21647eb4c5fb056052462f4ecda21259ac87f413ba24e04ec8904ebf9d4a449203ac07521913aee29087609d7303c4c874a278c7218cc23b4019944e00620b9cf6302e63f12752cea51d722bf42af8aee9d7315742b48b1a9d6b2b5c562856915953a965938af10aea2c3a748c3f92efa11c2747cacb1c7b2b2429f8ad48113338415b808883eb38f485381f521713a2686a837321c530fe61f90d49b8339c45398a6f2a4229a226dcdc109b539ce95492b1102123662d785ad0c7218ccc7f440d881a2362738ced92b1e2ff214fc62b0c620a7a50ad123218a1a1c887440d881a2852732d0c501d2443a730c661087a507490d82649c3315342a08cd497fb447484e816d1f092cd615882b71825282e5058b2717fa2c32505ca0b17fa2cd25a3ce61168e40fc0b7902c968f39845a38e189cc340d45a390e09cb3447484e81692081395e322982c9cab5774ab4935692d3395c4b444fd89fa39547b88173205939560b681691ecd2ba6574976a9c8756943474e358c8619244d94e119586121c56546eb8dd626ca0c0d09b20e6060488e4e07a14241e40c091249be303c4a134dc99d7a370ec279120996b184470844db9b92370a224d1ed211647dc8ef91d10892136a004c009196a270a6f2c3ed2d6618426ebc3ed26f1373e2178496889b1134ae4902698d731ac82245c9837a17226d8d079224a062c7f34d7d91e62fba6bbcda11181346e32296e51a3933866708de499c70674890440d881a10247be4cd7835618fa64bd127192e444a65ac0092a0131ae0ba90e6983b260c5554bf38d8e1d425d3ceb51a89002e8648fe720f2002c85b4b7797de449a5a3c17502d2424a574c661049a18fa56cc3f92dfd2546354895094b33ba47604a5399c63a4a527ca4f2141108e35284390845279e3308266827704ec75e49918c56621a4b4ccb51a7d05f67f2909f02fa41da49fcebd224d035606a854f01aa15145ef444188824432492ca5121cd20de19a912081e703cc8704615833a0ef20bfd0a120f205fc87945cd9f4a3f0c3438fbc8aa30b94381446d8e4e117e19a8f5a8883381c81d440384aa5dfa1f2cb471cc90f7e8488fd702fa41aa1e6d82122410b0e8388fdf02fa4262108c35930721aac2d68d8f04221852138c2c304e2390c8c243bda496432219ac11915d100de2fe8a6e80130024b9c80372a721bbc37e8eb285fb0494a098029245a21c201bc00905fa00dc25c867f02124edcb8f92c702c60ffc04b924331fa11d217ec037077a19fc0048153066a14ac73986390c5e0a9417e896908e65db494a4335801200dc1de84b90dde149c19a43bd80121d1439e84b91b9e0ce219ac6ab24863aea0f3c16307fe3962004c0092f1a00da0a6c53f106d00260a6873d006e002419a845b03ce1d5c1528e892db219742aa844300b2557a1c4c53f14c90cd60a680370e7a1d1433f81e70eae0cd4391871f0712058cb67863b06610e2604b84e92ddd0cd6b3f96dd14423aca0f3c14d2cfe1cf466b8eb2831341cc0c48fe0837742f40bf9090829b00240f3814d03761d8c2aa8e8883771cf43a281ba829b079c1f4803708ce117c22d819d0e8a) (ReplayFast.packedGroup 6 0x5d7472e8de7841e1c1a6f2cb9f17222e4c5c68fb316f10db686f90eb06da4342067cde7019d0dce1b9911a9baf1a9438347cdac0e1f326e5c64529911bd607e91948de31bd43554373a24a165c889437186e6436c1b890ca82971bc40a596a29b9303d478380bc9b832fac2a38bd48fff02443ff4189831243b26dac6092fe936c61b1816e98fb3de40b690928b93196c2e44c6b885263d23f3c7e70e2d31a607b8c6900252b66545851314fd2516107894515b20b2a634d46d2acd2a668f9908b09b2477a4fcc4a507ea2a624fbcc6b22411a7634e90ee93a319143248a8c930f261c24b49998d0628ca4b5c0f72a9d20f687590ed0b3243a23e6c1ab05411a76875859321d9189ebba86dc82df1ab4a664133891e05bc34e95dd2ad227440998e5118fa0adc59389a712d60d0c8bc413382de611409989612bf904ce34e816f2bba55a439698452dbe19044e887cd0c56056cba2883d0cce0adc31396dd13ee26641ad86670d8612949cd85711ce622c42f892c90a720fcc56f89fd10521b2409985ea93ef37fc58786c32b5a2f52313c9f70c4e26665808d9d24fe15144cc46278ae2189a4fbce1f1a2636ac58781b113ee20a241ed5dd02b637e441e47cd98ee31a46318c4b1506199c1f989f92869189e252929f27361f3445892c90a72189c1f98db519fa0cf49ea483d9c12388c6dc8be70d8612941f9883d2e9127466a98d591ae234fc6b583f30cce50d42a28aca893b199c24e85388f2f0adc3cb469d82de3704396862f0c5655a4aee96df13a2162cb978c97222e36c424b8dc909922584922815b012e372c23d83dd0942551c03d81c70d39325e4428c969b97162c4e8872d0c8218bc31595692bba5b7c88e8599110a372487d8dcb1b62103c7c24dcb9892311c62b8c51253e21f4bba9809181d372608998c4949b15945264dc182de162c4e895dd223a2b8e571854b0a8234f26d8c72d2bba125c317862b1caa402463f4d7d8cce61a267acdcb232932d618e94e10d9a618263dc54b1b4d0c9663d912086470c941914c4187562b54620834919e9325e88a911d0b2e4432528ce892189221652888849923086c01a437386e60dbc1b690b886e743341b990bc98f7446c2cc9112910b221488b4a518b261654885416f82de325a1f7cc7b1ade30e41a78aca82eb61046b5416f992232d419a8b7702de0d141a0834715062c3c5938ab51602282c590979703861294c6c815b163a22d4458885f259214e41f783f5255e2bc4341867b153a1db458f416f8ebe2c940ba816f208a294451490a099cb0fd441e9908996b1d7c65a8cdd8b16449265ac5932235325e3af912099231d7c8734b7796ee2b2a5d3ca6914de17d45354477acf602fc009809508ed2dde6ac85471add2ba605a839895532ab429e8ab294b32b9c29e8b16940715342a08e3693f331a42a28c4a934f36fc2a28e2892d736fc0528c7c82cb41047c28165213924fe2a0854b1b5d23ee7e48277209d23ce47d90d29147000420784091d0d20ae415830691232e045ca8beb17c633745f2483782b24caa415c1592c9659244a3830a901b2e9c29f85491a791ed600083d3078e3cea206c56d08191e96028805708e51e8e1b090ee8f331e642b0856b1bc11e665ed855d177d1c4e1b58cc28dab1534a55461b8e361c4c38c43238646021230ad20b1145136e0d79392881b157c5ed40cf975a11fc5df400b801657cc2d685ab00020e3c06792e30a42375c26085230c2a1c8c21d84031db6103426d461580b655e2291c7631db913063b08edc819f57cc000838f0b5618b42d6800b07d203f40cb81dd195613049f896a70a461cec3918491317a033c77e452380160fa40ee84c119ca4fc2260c00b07d2551caf984c11956324228fd3d90c410ed61da80348a1b2e541888b8089e70a3c9a544ef8c8a4ad430b44eb8c8a4c52260cebb2445119e32296e50c2d00c60c28fdc8017002c0188521010d00c601884671b1e32ac76e4467801600c4260862d0b5a14846f24463a2c609d413c8ff88063002c01885210986130455483ed1be61e943088e951c8220aa224c89120890efe1dd8a0281130e041e383ae80670fe49ec4031889232ac255800b077e148422480332ce2125c07894f108c62ddc01886ab065613ac479403180620222231c4c12852155a019c00b098212ac1df8521089211f429d93fb0aaa00cc23186ab0da213ac27986d51b622fbc0a491f888c70cec28794f11e46449a019c40509a63ae423180328893002c29080870c290efe2908087001507b6c508c048197224406587a280670ef40198eb88113381c0448dde801707b400585ad0b560efcb758d8e877f002c000838f03da0fa476e957510e25bb2187c001071e4dbc438849684233bec770413b926e0f32044c4671d7100de086946a8067111c766400b801600c627987b4801707b40ce8031106e00c40058037033a14840f694310a3e1314045872709d613bc36a862b0c5e11c46f98c968063002c01b819d03da101491184c5087a25ac27584ef2b1e113474884491452269c6ef8a608017002c018819d03da20da018c00b006e067429081ed2862147c2558727099e18ac1d1802d006200cc1de94ef0c2208141dc400b8956566c29081ed033a00dc00583bd29de1434308400b8956566c28f852103da00dc005832b0c2a)) (q (ReplayFast.packedGroup 6 0x1b7e09d84270e4653ec25d45cd88b61194c1144bbabe6162a213c7670276155c21385cd06b2093c91c87630cc20cac196833b033a056c96b882d24b6607c33f861109761b7c2c591270d562fbc27f893a8b9b10b4232858d0d0255ca213c76306b204ec2ab8661065a0cecb8f8265084e17343b3c58d1df216222e6c7630276155c330819d02b64b5cc0f867f24360ef436f44278656109c21684650b1a4d1c9a18cd92d5904ee0ce813b0b9a1cb439586310ec21d1419845cd8ec6249209dc32b0276604c2e687670e7a1c843a087e5ad9e2664c1147678656604c2e6819d1faa0f322e6c19d0ec250c41e68f6124a6494430987e5244601d44c98325187234fc2e68d6a82770cac196819d0ec604ec1e68f610212494c92889991d661d9a4ccc09f02c51d9e03c80810ec60d6419d819d0ab21d9c19285371cae509ca0589990fca50427efcd711ace005c6b54fd9a6da123a7ead25112e63aca216c42d083e608a7dbd49f08e91b7e29d855904f62e145ed8c010dbe300a72bc537127633e65f38beb1cae2fb20b9c1731fc12f360ce876321cd032ea1680ca92d32f3467c896898d706749cf4767893e1284635973281b7439c7db904481b3036c3b380d89fa310bc8084d199a322f9a7e3c07b00fe58e26e3cae90aad2f1e005800893033f1c873494381022612401c2cd1f2d112633084952f5a131cc0f44359bbe370489043bfa14241e47f38dc70891050e86c89432192293c2ab842f222603a491c853b1302101421a858d088e162c2ac800710060efc276861102820ef40a193549007377c6e0912102df377c2ab842f077e48e4308912717de200c51e8c0317e2192c0b741cd83564a8c0e643bb87762f1a7e5c029283213326e0cdc11f9315042a68bde8197440c8228fe720f250e4065910899f30c4467c4fc7b0f242827e1d6f31dc13ede0b390a09dc33b848734449889241e27cbc3a109993e0618d81249d03280c72785471c45294e5298ec68d0b11843424e79a4463df241bc6fd106d142607a8e788227142408984c89cf3019cbc24169a07205a484b49a79f2e269a267c4ab099d0f1e1c083c72c460eba6f3c97313a9341636c83068633341418c4d4da1de165c8754c7d849a097c31f495592aa28f21dac7a5076a11ca142c25510ba379cc5c40f381e60a1463e43d78cbe1974ba2403b807200ec817410581e204121eac5972181050e0a18d4d23ce0f4c8e3414387aa0f5a0a0c14321a2050481e43d7879e0f5c8e74d4d87a20f648e54d0593e622142cb8f8102e240f2617c6090b81309e6178c270abe3092616cc41075630b218cc3191f6d33fe3af87232bb902b602d80ac950b157454249699a9a25a46b5405d87aa0172605cc0b2fad33e667c8d0487bb0f7424f47899d4249ec3c4493f927e3a02056c21d0cbe02b473c863e99f333e467f4fbf898e10fa033c0f500ce10e27ddd0d50eee164c868430bac9625cc0a8830a99af5764105865919ad22167dc88851f6d3ee623e8c970e46438c2cb90de9f6f443439190dc8eef1ddc8654c7b8a9a31ea4dcc31113711a6e2ad84870d35284e15b864914253ed62438a128c2b120c2cf8851109e4b2430a4fb3890e4b82509ca130b3d393625183a90d8a20c494e8e4c937f15944df98da9f5f152c2a08d9a9b1746c48f449fb93f6362c2438dd893f7120c4fd4fad8ac6120cc444faba3aa13648434fa78bf261d49598ef687b74df41ed888f0c3e62ba7d2c5f11ded119e15684668c0716d43014fa38a8262d27d0c70d0cea084c90c4f9f8d761ab441c4f9d909e515a7cdd45131993e5e2a585411b653e566ca8d5e9f271d8439446df8dbe52f27c7c54d0a82358a7c6d3fb2bf211aa7c5c65d1eff16b433d86c92fbe3dfa7c3c5411af937761d0923904b637727c1c1af2fc93dfe364925b12c61aaa1cfc60d073d1276252849c9efb02fc3b380c09ef712bcb5a4f7780563cca4a3d091218605b47ba430b86160c1cb24894698a318a46284c298556319a2e6c0a50b9926dec1f88b90ed20d7c4db83791ed20ac451e831118513dc627e832b277521a61af983b250221a27b7d7c7039e0c3423c4f6d8ca64d12777c6d71ddd3dae1a398e49ed30d7c9914f678cfa5f9a7b2c2ad19493d861e6917b1b853d7633889649007200cbc54f538d4e133209cc6c30a8e15c425281389e5b067c79694be8f571ab43d54f5183ca5c4a457c661115d3d3e4c284d09e8b1ac4af34f4182b65e92799c6591e653936b9e8e4c9e7b4fec58e4f3b908622a4a33481bb1be206c95b45fb8d6a17ea79cc3532bb93cd625694929e670e84ba54f2d824e53d2795d76f06153c962fe94829e470d1c30b4f1daff2603a788c6c90cfa0c9e32383269e1f4ecc38b865313653c261588d978bf2365a77ec6c92ba9292e356961114953b8682281711f1105d664381749d9f13f4391801a92fb15144be4ecd8ade37a275fd8bd01ea5774aa74c3f865630fa75dd8b10e4627ce4f990e29d23396476c808a93e727cc7c24e5584f209f48aa4be997d23952747c2cd2bf93a26353870287ff0ffc1c64e87b0e25b5a740ce230a8a36e2730d0c30b2643120f7c1ef03f2456272ec1f901c23ab26a6c9691a9a11fc6a04e559c8257f2626c001071e3132720c963067135ce6b98d75325628f26ffcd7f05e10c6e040831a9be7) (q (ReplayFast.packedGroup 6 0x124424787470aae313449586f70d43082c35047478b5616c402d8c790dee1a86175925289231b7c6eb83cb0d4a1c1404a8a291dbe0424000838f0b5618b42d6874707d6065c4958def0dee493c24f8cf519c207a424884050aaa0cac3af86a1027a37523a3c6df07961a943828095145200041c786390c5a10fc120848e8dbf0f2c04a864d863a4942272c001007a13943264095891e0254b2a441b885e106a04ac6a5012a1c1431d86df067102561e581511dba123c04a846f05ca1c8c3a340959dba0f2c3eb805b0e460c7404a47d79dba18ec1e583370efb054417287479e321b7e3a292348b9b18ec3a283388b8b0514764454f945a3c1200ac7b90efe005227fc4d70b8a3a5a272c13f1d550136026804b1d5d130612d87d6897709dc85b41679d963b040b38e9c88df3b2c73d816b1d8105b673d8ed702da3b0221ac06f00d21282219c2512b8d109625e969c88073f140b88f628573392c15c89b280bb0674003805d06a6148a1dfc001071e18e431683bd887e155a185c06f00da35b209ecec9027a3aaa02ec19d00b9097e36c86ab09ee0c1a02ec00706a61d8c02e41ef973a2e442898b9480bb12ec02e8a4682df0f94bec8b9a80bb57cc02e40cf819e346202ec58b00ba001c09193c305ca3aca02ec05d1df20cac3e2405d80ba14ec003832b0b1a162c1a9832d09ca155c1fc93cb07424a24afa84330c2213fc4169485224e24ec5f7898080bb07bc02e83cd317a5b64bb594e7219205d40b7832483df07bc39383d7079907be195805d067615641e6967b317a5b64bb590c903de01d489082fb1cae24ec7e441ef8676156418583250a6e30e40ba8d711ade35ac32492830d063a1a0f5c6ad1f4d05be27282a482871df43f440d99f1e2dda065c5570cc23efa02ec351000f001c31d805d066258ac065405d800e18ec06c814300b6032c391816f06721d1402e416f80020e3cba2976b0875017602e800682871d8c065c00700ba18cca7d405d833a1302003c00700ba290425d4095abba3df202ec09501960d5406c805d0e421d0439e8745012648b403c964b1d6649f493a405d80ba0256065835501b21d8473c80cb033a0d5400380d92b1e050c3929397012a10942c5858d088e52141648d0909a6337c27b8ddf077d025606c80cb06aa050c9cb819d22261c9419d96350806030405f90c900fa01ecb25802b005208a404a90d912d252144af82390c320ef451e827b16e21aec4db8b9a828706740038a4e8197001c0658a410196001cad58c2d305104ee0f78bfe819703641ac80cb0276001c12f8425255e1d0452340cb800e5e943ae8007033a0364ac780cb02760d6c1ac825b0b1a25cc29d855902de162a065c19d0eba04ec06c825f085e001cac7835904aa342421292af0a76175c0a1964905ea377c4c083bd10da07ac2ee80ca8287001c06c835904aa1d740ce835b2b1e096c0a1425f8aae04ee09d800701b2563c520819d168e25cc3ae84348277001c2378007148e001c1ac80d92b1e097c0ce833b0ab2163452792d712e61194bbe8ddf098a0c9409d425f81b2001c12f846f98b65e9212fd58f033a293c4b98ddf01aa448202eca47000f0364003825f28d611bc02e854f0e7a5b3a2a7c3d70e5111bea358111021a0cb419583550d565d14b6c84392c961d1c682858a84bf036400383d70e5a0d54ba2865d1c16488c3a0873d0fc9001e3b180072e46017606c946b02221b7a003c0d92b1e001c2ab946b022228a42378aa6800f067406c80070ec628a44fb4007833a0364048958f06560d6412d80070ec611bc12f805d064a48e429b87632686067444892e71275097e06c958f08de1d8c003835904b662f4195833b033a156402e8325247204ec29b8763033a097c03a830d2c925ca41de98ef1ca1097e6768fdf1add017606c958f08de0d6412f85cd0636494c02e446f8ec60364c5e832b067606742ac9685127611bc03a8b79173a2e6c3588bc7033a1d8c49d8b9b173e2e7472b8ba10a9a1aec41c446f94421b64415405d8ffe0362003c0d906b2096cc5e832b033a563caa7896b00f20374b2592530ec6001c03a830b02820c945ca8d6f132e34fc49d854f278630648f991ed09a60172185d685054a002c49d8b9a827733e429b40d98276036431d8339066e06741b393350eba1c8c7ec40d988de067406c813b2f4a0ccc1aa8ee10ec21cf4767830b1c913b862eb82c9033a291c8648a0184720f9451e8b9b16b62e14c188b7088df04ecb15819d1b8611bc66c962b0276291c36c858a930328f46008c0317362dc435d8a0088df06741b38f2a82ff5dcc85d40d99ec225cc06c817f0ec21cf41858eb282ff04ec7b08973033a05fc06cc19d027658ac4c08f61027603647708329833a370a06cc0d9065206747b089730276370c6ef8725105a163206cc13b1ec206746e185d712e606746ef835901b211bc96b85569ec304ec0ce801b09fa021c9cf4f2b8ec24e7a770c74919b312f435541bb837641aa09dc19d027618ec31986a51fb213049a0832b010e1d3a213ce7b1d9605c474e413b82763364213871f0ec21cf43a0981699b31d8c213c427033a3364770810912cd336609d8427033a3b8425e86ab0e921b7e66f858a884f04ecb8f832b084e1c8c36f858d0b124d0c368984d25a613dc3b3cf2b060d1b7e36f867f0975) (ReplayFast.packedGroup 6 0x63f40678b291656399c6c7976f1e6262f4b7f843f1b223d2a067c00127223bd201ec0050dfe16b42d7803d0a4263f43da83e908de0564008938f0dfa013435285ab019e00fe01f805311d2239c0018e99052a1ef475340cf800a1bfc01e80cf08de00041c7863b0b5618b40b640cb8dfe11bc37e804d0195033e354964e807b16b42d780050a4263f437f86fd08de0134000838f0b5600f442e80cf1cce392c59440cb80020e3c2d58e4b163900f600286ff0dfa0134000838f0b56363c7228b2a800b05446eb803d07960014075892b0196123a075c07f0d41032e1e5803d02a2375c00287470195001624781511bae001449582050d4a1c1439184790ebd032e000838f0c7218b451483bc807b123cb2a83cb02a2375c35287050232000431d85ab0c5a16b428c8723000a24ac0cb841b00da07a467a83c104ca10141ac81210152253c0d98ed0800b1a940a887050e460f2c6eb8639000a3a7c14280ca800b05441e58dd70a3204640268001023a00f473d80051da500f635281510e0a0f2c391831506b20b4c6eb8519023a07cc07581190db6000401e967b05c90c561e581511bae146408e81f301d6046436d8001007a18ec3168265062a0b4c090811f05cb3a4c024931d0fd60b9218ac0eb03e60f2c0a88dd70a32047436d85ad0b5e25cc76a8eab0096139426984d92d623b42172c3151d9105461e5815109aa0b94247439d9d8639146a789b285cb0f2c23d9655259e054417284d70e460e7478c80fd041a1d7c1b582ce89af0544172812500461a943808def0f2111ee1e5864d08f5135618e925281433c5400085ab014111ee24783cb2cb20134000838f0c7616ac76e86fb1c8a2c74b2983370e461df2237c001071e1a94354820905c6389a1e7c0010b563a1477289d91e510f0676380e51cf50e7631d862d1fde550217cc001071e18b42d882092e1107ce76980e91d8d04762a78a2d03e63b8a08cc5c51da903ae00083cf07a23cfa067c6a500aa3cc417c8950812b0d7c1b18a5c809b06740268001071e1a9431986390d5216ac31685ad0b6216bc04a83e9019e03ac08c847b08de042476f84c30a42110c08e86fd0df213ec17583c12e1201b403d8035093e498cb428cb4823b013406780eb0232130c492411981d6033c02684c31bc61fbc46980cf01d6013404a84c31bc603dcaa784050bee000c3f78055000216b42d798fd1dba1bf437c813d023a3752075c001009a033c04a84c301d611ec174838f0c7218b4221863b0b56046437c84fb02db099468541678eea1dfc1ca4119819e0134075847b0b5a000404a84c3071e18e431684430d4a16ac67a855081d7013406780eb22f60d4467440eb819e013404a83e90a42130c2d685af31fa000435286330c7203ac74889ef280e0024b9c875726de565c7408447080a3cdc6ed966a81d7013476e80cf0a42013437e97391902162a067c095019e109c1ce8166819f016406780eb1db2308402685210c660cacabe89ee81d7033c610832b009a5a143528bab0656013429086a50c663812067c5ad0b5e013429098fd012a16c4b2f9397004200a402d8dc6812b01342908095009a00041c786390c5a033c21f80eb09861cb4083c3351dad03ae0268095019e18b423d84c302da041c319832b290e55f408c80ec819f041c026809501d613542618ed900020e3c21d88d92e72550c29780cf0eae052226ac107009a236431994070923272c76c40eb80020e3c08484c301d5041e0268095020e5ce424886fd098605b476f84e91902163a248c04d0922025408389c708f5041e083809481d710ec3bd4095809a148404a804d0d4a18cc46c80eb084e308476c89cd01da0cac3aa40eb809a025446c95430b5a16bcc7e8e9309ae3b644f780090f3237a204ac04d012a135429080ea89ab00041c786390c5a109c292843f048103ae02c804d012a1354000838f092216ac2c4858b09d200243a280eb2cf609eca3a93eb1c8a2fc226ac09509aa1d5c2c544d5812a17343af40958922076c352863309aa109c04a8c2089ab01342c4858b275e58fc274445f8e4e10ec22f4119898618e446c8001071e18b426a89cd087e04647ab44d58d4a23644e684c314523a42248c04d01ab1be476e40cf81aa033c7a1447b89864db2238c20b326d041e0268001071e130cc78843b2d3e13a204ac32b1c0901360ce83cb012a013476f81071bae11c4495807f0416081492982eb06565c4a238c6a50d52594c5138d270a065ce426a8dd309ae3a4a083c3cb0c9a0132050cec31d9639ec4ef8eda809b11c404a83cb0db61a9431c86a90c763b6476a816d08de11ec3918557189a12446eb892b03d208140268107014206cc2819738809b00041e886a50d5216b42d7850700060134b5884d509c912461728de7086e27ba23dc3cb0d4a18cca03870505ca379c4f74471812a0f2c35286330c721aa42388edf0fde17dc03780571b02135423d848f13c63f44b294471812a0f2c2488dd708e2106c24744718d4a1aa423881072e72023c2818a271a4d11c6b2986a50c6618e435485ad0b5e141cb58847109aa550c2978bc88923595424786a9012a0f2c000838f0faa0b947e5965f2ca612449ed8723086e1d7a248c6a90d4a141c31986390b5a16bc37d96b1280e11c426a80ed2a8613fc6e940958796025451486df1bae)))) (q (q (ReplayFast.packedGroup 6 0x64b338011007a02c402d8edd0006020e51182c8807b067401e8edd0e46016c050804d00020e3c31685b101965c24041807b2c750286050804d0022000cb2981031db502862618018807b00640589717077e0064b3180b08033067401e80a1015e006421380b100b635fc6ff80f91306000c08c40f980b637fc31681070e51028601e801901425be4b2a40af800636641e540a180b602c201ec019009a3b7400180a11b7a00f2050c019009a032a00cc0af1db9004600c801101f2591c9ac85ba802300440268019014202c208cd61914ee3ca477982371d19033e07e80ce8143016c6bf80a100b65774bbf4107906e0f2a067c3e9072d00660ce8019019e013408380030b5616b406596592ffe35cc76d410780060174391964c819f03fc00c80b12e2e041c00c80b10986000c6c78a3d1eaa5964b3180ce820f37dc05840cb8c7618b41318001071e16ac1ce4019820e006402d80030b5616b4308803d0195006608387230006017400c410780220f2c0588157000616ac2d68611019600f49188efe807b16ac2d8803d039503fe00187628197000c31d862d05e2098c00396191e363ca4779951b046229da058c0030a450046026800300ba0044057c003010d0136001962c807b0be417640198b5616b4308964c80235934001c19d0005001631d85ab0c5a099451c89b28007000c057801100320bac2d585b12a3a18b4002872d00020e3c31c862d0886041a00cc01912e600f2002c0050986006201ec003015e16ea00cc001071e000c0578f0d0022260c177800500321be402685ab1c8a2ada00cc003015e3baa001c011000a0134000838f0c6618ec2d685af016200f421d887107d203dc057800305da0bac0a980190a420484c7e811f26c202140ff82a114a63a2c5504019affe00041c7843b10e203dc1f4820b11aa0212001c0af00020e3c0588405000a16b42d780ff0df2006406589730a42000c09e80a931fa3b4207fc011015e5ffc0588001071e00f421d887101ee0014316804d0d4a18ec381962904c630740a982fc819700f402c40af800a1bf476e403d8022001401e9673016202bc21780110c7618b4133800501961be42d885ab03960282065c011007a18ec31680b1015e10bc13380050d4a16ac2d8870318f2130c175862d2ffe18ec13389830f36308a01ec0110c7618b405880af085e099c00286fd0dfe00f2057c0b1002200140268001071e16ac2d685b10b5e07cc62684c31d4263f406582ed023a1be400c81191306072c9de8e4715d202bc07f8f12823b004400284c301960bb4bff804d023a3072065c005009a1bf437f8d8f2742032a08ec6a50b5616b4238870282330134a4d8eda819700041c785ab1c962caa058c011000a3b7437e80b10196047417540cb8232016400885ab0b620544002811900223b7437c80cb002218b43968334819718ec316826300020e3c2d58f271e2e3d647788f2f1c1902c60028edd0df214a4293811900b2004437e804d00020e3c31685b101960bac09080b12e1201ec0608ed71146398c57240b19dfe0704b1a80850162252a065c11900b200442d585b1019605460e581c91f8e3bfa065c0051dba1be4008862d02321cb431d85ab04c63b5c0a8826111460f3c0658c5482a33df402c411d87d218ec2d5862d0b6259c463f807b154904660028edd09861bf400882ed02320fa42d585b1023a072c8108efe823b001476e86fd0022130c17697ff009a307208cc0050986001476e86f900221bf402682ed2cc22ab455d8ab52936121c7a340eb901a364a065c231046a39f201ec2f9019d00460028001071e1484008803d0196054c075843b10e20fa412a8e25041a5ce42dd40eb8b5a16bc002852131fa00f431c811d09f6046402d87570592286407540ed8d8a363201fc5ab0b62096c0a8403d819600041c7801102da00f400283e9061e125420284470a42054c76e86f9007e11f42d685af31fa143c02686a50b563b6c677819700b61d5c17e80ed14160ba47688e452cd62cac3619204832f1d7c0048b3d0a7e2c520b6c005007a0fa476e86f900020e3c2d5862d0b6259c463f807b0232016cb848d0a823b0044316872702330cd401fc0111dad00f601e801100020e3c21d80050a4201342d585b1007e3b5c06581191146047402d8d0b02a30ba40e5411d8ebe00245724119800a00fc0088ed700020e3c21d85212d3e0cd4274875701d7161c24840d58b5616b44fe8db88197004402c403f8c5a0044000838f08bd00f60088001071e10ec002862d0df211b2008c00509863b7439180050022148423e853b067600f401f804d00122c84583855b162900fe19d853b08fa1484391803d009a282a01ec50f009a16ac01e80ed00122c845958b3d0b3622849d9403d8b5600f42d6932f16522c7c5828b370b361b0c3599452807b22c445b92910ede166cc194011807a001435280110e061484391853b0676143c02685ab007e00245908b2b167a2c1c32586b3276622a43b780cb11b22c544988af6819715642ce403f8d4a004401e92350e0500f606a80048023001402686a50b5616b42d786fd02b21bfc237803d01960fa40088521271e63f43da803f2de61bfc23786fd019f18ec316826500020e3c2d582b8819700f400286ff08de1bf40268001071e18e42d5862d0b5a16c42d785210196) (q (ReplayFast.packedGroup 6 0x22d445888b713f6217c948876f1e4616746d3850f0cbe541c1aa86f1067e33ec0e197971b3e190c21c8f1d196d10e63418439021211c417646f18a7636745d2856d06c226f445b876f0b3a143c2f4872f0b163ee2355cba506c22b6c6ce86ab1b4626f445c87690dbe620c62346df86865ec2355cba51b3a15b43978adb18f6162c88e469b8d3606746ce8da9174a15b436d858b0d531d84892469b8d52067434d86db0d561d8c890469b974a1a6c34f94e7196d1a6e36d87630d3e1c8c65b836b0d351aae36d819d174a2b6c6ce8d9b0ac24474c9396dd000d1aa66ce8faf15b51a862af8f9a8d3f1aa4350869f1b4d1a860ce86a08d531aa45d283670d351aa66d28da30cd634ec1588d9d06761aa46d387630d5a346ca7f89fa8d53067469d8da3056209b41b3981305923ac45d246a19a761d5c5d2835d2f0d1a7e6d18d3b1b3a2e9456d871118f60a9234dcd3b0d4233ec34d86a91b461a7cbe08c47056e5dec8ba46a9867a0d046238da70d4b1d5ca8346a19a761a8456d83432f2a311a350cd3b0d3e067486d469b9a761a7c67d8adb067e1a6c86d469f86ba5dd465b469b9a76369467d83112b3a46a2150c0090541193699795988c7f12ac31dc6cb02d918e61d2850f0ed518ce36387570ea118b632289308c531d84b874621897a0bb2308cb270a7a2c6a301c6530e2d07a66fc81e9180517de48181af142d173610f8c90803f3c7c00f45c5a0823f140c2902c885310a420e82f88b7728742dd8d650afe35420f4c1e90af215fc70044d78d9a135c66145bb8af215cc6ab4491884e12422dbc2c92189119e33584668b633e546ca97d48b5f18a46578c508b5b15e4c7345aba6a2017a2c7c35b302515bebba8cac840f01ec10395f08aa33de4bbf90ba81b73f0c06d429ba7ea0a6c149454f83862c42216c48f273d0006000842c8a5b000477c425f8002097a212c001084914960008cd8839b00040e645238002335a28fc0013045019e00080668a1300042844519800231f2283c0011d1d140e0008dc8829700040a544ff8002488227dc0011e0d13a60008c6889cb0004a1744d780025a8a26ac0012f091276000875289230004a8a4249800209220aac00102a909ae000826a8527000414942a780020a9a04cc0010131123e000893688f700043d040bd800202f2238c0010a5911be00087c088db0004416445f80025212121c00104851166000984c81170004045444980022c8a21dc00108b110e600098b6885f000496b442780025bba20dc0012615103e000958c812700040494403800259d21e7c0010c410f2e000941287830004b6743bf80025a721dec0012b210ebe000958e873b00044ae4397800210e218ac0012acd0c3e00089528617000494a42ff80024f1a085c00102150bf6000927c85f7000495742f9800218fa178c645312d0bae0ae89aa85cb0004af942c19dde1b7215cc99b0db90a961a394331e450a86a7386c729f6291c1b386792e3e48fcbb78c8b0e110a560e181b2850b0e041d7426786c624b2131c27b1801098600095bc84a70fc40078481102a207422a42378e664cbc3618b04846319143288ae4840b175c36e41ff94d615e458941f78d2a61d20f9c0011975046608c89ec83d338e42b98e1c83cf5ef4c5a4029ae8a00a20e3c1c7158e298cc748aec838f15fc95c8a6082af055c531857114c907062bc86bb0d5a487c3b84029ad3e02fc060852f005201e409b41b383660d1cbc741b396960d3c5cf4197ae3e079a0c3cbd913362daa0a8c6bd02a1060e454947b294235ec65696e11ae905de00086f082db000435541578af215fc57f4153a5a61b72077d34b000203bc28f41518cca61b208cc11913e504f66928c40825f296c538834114b9047e59a8f65186904660c78118823b1aecc8d411988063f6a018c0310232061c0c78fd2823300c484e81831fc500c687780312129043e00082fe820f0004afe410382065e645cf4103869a0d1c5bc40ff84b25dfa07cc00105f5035629e869a819715c424e40b183ee180a057c67510d102862b687a280b702dc22440598d4e043a026c54325564c4434a83f30d3e611c298403f8a8a4be201ec55d152d00663238a24802315bc52440058a822692001c6c504a5000600c8005007e00440018001071e18e4316803d0e5a55d46558cc70886228c005893f15c900f601f8019195600440028001071e10ec19a4005803200440268f59007a00fc97180ff007e16ac2d8805b293a55d40e38004807f00440018001071e16ac2d685b1007e01b402a805706163b5c7458edb141e287c2db81c700b60b0451b403f802200041c780a110e2000c0658edb00b21fbc01f8de32c3100fe00180cb1db65864000838f01963b6c02c8011014221c401f85b70006006421d9539001602bc05885ab0a8238aa057c0cb015e3b6a065c019025e3b7202cc01100b1028600880b101f20164000838f0b56040c0658e7b081e035405085411fb205dc76582e90b6e36b2081c0f9016200640018103114603540508ed31cf616540bb8ed900ba3b2a081c011000618b419a805b0e5a0304152800b127e586207cc0f91db5032e065801281f3006400880b1025e284419a40cb80b60cd2058c0111dad00160088001071e3cbc00240af8006040a050cae100062b9a01ec0111eb500662478011807a) (ReplayFast.packedGroup 6 0x345c29b82130cd6158400c8d011dda021e97985371a2e2af45c38561010e20b2285c66509065ee4285478b8abe210445a878b0a6120b600392e890532e1c2bc8827970e53ac9978c9f133634aa3f2d2f703fd1f1e0ce86a883f307e40fe868a852329a452d829114b917a624385e88ea329bc1888a5a8087024c02141138956044a2b9c2e503e615cc3f28b268dcb0b24abb457383e6268c56582e5161e07cc397858b07e6541c54186551602299c2b9836123821b0c7af8fa106ca2a72102cde711c90656109819483e71b9429b8205159602bc590875106a62ad4188833b03e60d542448a830dba321c10985b906ba19ac1ba8b1d032a1fe23a8c20503e62902102cacb015e1b940f98b0f1df60814aee8adf164e14dc50d9845116214ec96493d1094a1bc61728b00840b2c9c29b872313920d5455a8a83159660c410246e583e602bc3ab8acb16422c9c77d8361322222e43b486e506760d54bd88a828dcb238c4b0810683e72c3c057815b03e61d5c5658b21164e3bec1b0991111624b24372875116021b2caee8adf07e61bc429c4751819635f41f9853b15be197439646e5815e2b2c1b09911116a217c333833b06aa0cac54182b70f8e209c2f886cd061a1d441e087072eca0c1a0f9d71f02b62c3c05785370ec22b2c59081f3105a0d4c1aa8ab5150614b435883110b72192415b8b01163a1afc7998adf07e64964420883f10be2134c6f97910dca2bc458f85f10da619fcc3141f3961e20a42b981f309562c02416d5dd15be1d845908537105a6054541482d961e0fcc0ad882d0a7249642518459160120b656582b70c8e210442f9791163e1b3c1e0954d268109ae294826a90532c3c2bb85732d4e2c023a4c757298d1716297848f0b89065e0ce880d06a6606caee882b059205d43d3817f0fe220a42478121097a065c4b3874902d920ae4159506832f067405782c902ea1e9cbd18da10fe24edca0a8df1024219fc0cb482b86a65cbc32f97952f2e0c3e9db830e901b001cba885a9033a001c391835504c21b4c0418d112eda0d9c21b88650cf205d4b5f876712e617922d4c007138502be2d480af0c7e20343b040af972a16a45ea80af0ab22f9c533891b1792162c2528367101a1d5c5f58dc10c8a25ec44f93010a6620560ad8be8901b0d9c0578a67123601741308963066116a6a8180ae8a1b0d9c172985889cf148400444d7ad7e3cca057cb9509ae2ee40578b5517aa139cc0a82e531062fb45e4853b31c1139e5ea84d717722f9c5338beb068e19144b882e51791135e0578b5517ce299cbc68bed05ca199c5e48bd5027225f45f5966f17510ef63158728815f299c1a18be70c920adc115880d17da135c5b682c906be55dc3b081070a1a1b3416f91fb015e39cc18681cf0be20c24c6983bd09ce5d92286c80d09ae2f9c15b8a6704560b24abb875f17da2db41af8343033a5aec391850d1ee25d6cb3d97452ed60cb41958ffb0b52460493391868a1b08ac5f3880d056e135c16495770ec21d7c28686c916da2fb46f3848f021650645e483090d86073c057450d820e0d4c18e82ed091e12e477e8cb489af135c4cd8be489af2f9c4068bed0cce299c1a182b7045614345f5875f1b2e55dc29b86132eea0d941ac94fd09ad14365f68be70a1a14dc360891b020e0d942eb887309465afc0ad8b8117aa0e2cbb48be30cae117c5dc982b19c914363608be70cce192415b85f910e61432406d82506ce2f9c115826d059219ac4068beb0c920adc3f08be52aee1d5c29b85f90d7a64bc286cbe7170214347a2480d97ce0adc11587110ffe2db416495770ec61b1c5f3871114ce0d0c3248dc11e46229c3e9885f00ee5b8cc3b81af175248e45f185f317ca19e43f0835b0f211ffe340931706d255f43b147ef85ca162a1dcc36b1ea1078636c933d03ca19f40f08225077204d4a5f47eb85ca27ba3f4c3f301951f961b398588faf1b5c30c47c187d601e444d831b17f2119417c47bd918a3f9a3dac06900de128409647b3859e55da3d1c40f059d1e86b4f839d2cf51e6e4658fce8293317c0a440df81be3f8a3c8c213055a09fa3bfd1f100ba46d23bed7ed27711dee6208343067a0eac55f477582ca0cac4f9476b81ea10ca3a9c35d2fb51d4629098f88a131a043a742698cc20c5413440678a12019c07f4747821627d2384c70b1ed91c0e02993d28bef05b436386cb0b1515c622a8823323111b6003976c88af1acc68e41958c920adc3e9885f0bed030e15b8b4d0562303c0618c570d020aa4bb694e704464f5c02085d71336025c0e781df189e065421c8c49268224e422b8c4508da1c842838762832b01040ef86d3127212c40b640c381860b9421c40c3856e2d341b080c3188a4ae445c8769116e1ecc45a886b0af60adc5a682b1181e0d942eb899b2eea056c627833b032661fc1bb812718a60c3454d40c3856e312415b8a7b0562303c34182a90ae2619445b87b3169a0d840ae819501864f5a34fc53b1af91a6e35686bb306d10e66ce869b1b4a10e46d4869f196e2e94340836b0d8e34ec56d874f0eaa368c3ab85591b4e31ec791889f2602366c0ae86f78a661bc6251816c88732b6c69d8d9d174a0d8421c8c470686368c355c9bd241a5ec2006c361001a647221ccd3b0d3636940ce86ab0a762e941b08d9d0ada2b6c6d189bd0bd2))) (q (ReplayFast.packedGroup 6 0x5f212ec04701b6015c028825d08990a36028805701b6011c23981f100ce075c4f8856313b9097646587588337019c4914047808e0b443a2873d26c9011e0f8858b00ce02bc73a891f008e0bec4894047803a07c403380af00d601a40cd80db12460024192828d00ae008c010805111ba19fc02381630e5202ec488805d090e226c319842504b90a3603380af05a239d4161891f05f6244c33f828c85f7019c0f889151246036c02b876485a307c42c542c38e820a360338927051a07c406d80470aad0a3600e81f100ce02bc2a68923122a036c09680090976235c3a08487008e24420f8c8d303e21d8406d801d00ae008c010802500a20a3402e83b50e06002c22689d2851b0a344628067003a2324493428d918a019c00e806900ae0154010806d00de1ca49f992270c5602ec2228893051a38bc5f78922851b036c02880570e5223743958053097a130c22c858d0a0905f60118021004a009c4ed8d2f13ba3e7c4eb40db85ca036c21a855500ce10d4034806f093e0fe406d865d08be241448a892300d601b41468929003a02bc2b2817d2dba2424499890c851b0a34034806f0f4a127a146c01d01b605f421a863300ba57720bfc06711a1036e21a806900de127c23e8067003a036c410867f1246249c4828dc1085e119c48040db80d205f402a805100da1d7c06d979505a20a740bf40db80d201bc24f80db0ebe231421a806706b2103c25084851209036e0be801d00d601a402a802300a201b4462875f01b60494bca9203059605feabb8463126a25ba06dc0db13ed05f69db88c506b611f4033801d00d601a4011806d00de24340bf812512120b0c146817d05a10a36037828d06aa620c81080ac8587019c4868923124e55bc32288a710be60242eb8904851b019c491801d00d200849168901056e4ea20bfc067121a248c00e8069004201b4bcb922d12020b4415b817f06a6249c41380ae82fb541cc4190211d9d019e3d993b700d601a40cd842d00a2014c0378ddf0ebe019c1ef817d04f6267c09687b53106127c22d865d0cdd05f60358069033601440298ddf0ebe1d8403383df00aa0bec161868702fa1bb437d830880cf01ac00e806903360144029851b004601b416882cf31065e5c146812500ce3b3a17dc42d00d201bc24f846508b610d417d865d08be24d23d9c8c50042008c0b1805100a610b43d9851a91af015c0298fab23c510b6462805100a610b246ac08b05d9222602b8053220a41d488b888926e5234600e8547122d2326a67890c91830d5419b48bb8cce390a326c5650e5e636c32648358c8664323ded1f5180e47823d1d2170e651286034806d00de12843d1849e8cdf117c4978949055625ba303c6c328fd12ee02b80531531121602a80510f7a12ecabb41f18da60d9c9b2404780ae01447db858880230ea4362866f07ea011c29f94b7316a004442088430a2a1444411886b11521144466947b090612140f888bb0c0d1e5e356987511521dbc3cb89e903d627123cbc5131f5a52644e742c782b612ca0d1c9170ad6233a0ccc83523ad007603580690346066400e836711f9007616387970a7623bc46a88e3003a235c2f488c0803b007447c85550f2f007447c88ef11aa01a4010802700da01bc39696df2ad21974464922d05a2235c1d184a10f2d0b1e0cc832b1182066400e88f906aa0d9446488d500d20144029806d0dba0b1c15583de9197015402986cd063a0c223d9c7451bbd0666460805100a623149db851a803b4edc46a88ef0f66007447e88c106c2644445892912ade2344034806b03320144029806d2f2e232416882b707bd1ece460801d11fa15e446f442da76e14ba00ec8ef0f6623dc3568e7511d21af42fc806d00de1864332864500d20154028805311aa232c36e82cf056210b4af3801d0e7e0c3418448cb8f6623dc3568e7511d217e446a8dc5119201540288681043259a23d9c8d50d8e1ecc41086dd056201a4036806b03462084167805100a6232c3a28d76919701ac03481a300a2014c42c88c09043015402886811c2d1ece0a9842d80d201b413682b10f650b762168e0685b33bdc41082dc807f02bc29f8b79170a1c442ac88cb113e22a4980876f11b2296c0ce803f0b3e2dec2418b7d0cfe16142178b7f16920d64b1382b72176056c16c48e58cd2626a46ccb79068e296a465c0af0a7e2de45c28f2314b5228e33f8711015e2de45c281d10ec655f41ad8a5b104e0ac43ff8b62914315749c6489b8d8e1d5c38247018d8e1d5c3804581818e1602448c2c9047255da439c2ab151121c66aa8c29199921b638f87211d8921a664186dc8b2746642c9919a906f398486045938b26465a416cac315a62b1c0698ac88437198410d82f88f4b014402b87a5280210d2414c9550dc9209e2a6834725da3c8a3b9c6c729e2002438347398cb25aca233c34f08cd1606c7d8821090319a41f8848108a915c62c08673018e15c22d4c4830cd2284a043c647010d0a969f485431e75021e33582b11f69006668b8019193e2af45c38cf3010e34d42a382a5147900660438abd003216a4a738d368b5334d467983471a2e2e1c2bc87731051021e55e87391a6e16a400ccd17003230ac0438abd170e15e40ae882711624b243b894631a6a59bc68040879a6e1d8c00c98151855006651e8761010e4c1c5c38c9f055a) (q (ReplayFast.packedGroup 6 0x298c453885f14da5b8c0d6c5f129e259f2036c3af052208f4538812f113e482c453886b044229cc4cd83652eea175c53582df04b609540488a6d035a0a74c4581cf038e4b0403686d9307229a2148c23d14e20884539812f113e482c14886dd29d22972148c23d14e20884539812f113e482c99783fe847b08841488a73015e1b7411e8a610ad229741c48a57012a4bd445a885f094d0e261108a73015e08f4530856914ba0a4436e809525ea22e43b483890962296a11ec463044229cc14886dd0cea0e2452d8a5d012a4bf445c8769047a056c2508a5709630cf47b444a1843a230211ec4a114de088453982910dba19d423180af14ba025497e88b1259222d442f87db0fa6111c1c48a5b094e295c109833d0556373408384a314ca620429c954b0c3e08f2253c0af044229cc14886dd0cea0d54aee8a6d14be0ac4c4c44a1844229cc14886dd0cea118c0578a5d012a4bf4459884d0712296c35d98e3242617c453184ab29e208845398a6b0d820a4436e838914b6297404a87351166213436c8107307229bc5d398e2890b55b453544638442084222dc4830b3d0a461488a57086b0d54bba429194ba10d4115838913360a445364435815e08845398657086a29bc1b281071336175cb5f8a6b05be01ac108866d08be1ccc5368a61116a192415b9788886b0e2452d8a6d0622088453986bb0d62199c32482b72bce17e41ffc99b14d50f56a86848f19850e26110838914ae5c3c3b0835725b6041c18e8620871302bc1108a7314ba3ce452f8a6d0cce0adcc4c887d2416636c1728a62825f29741c48a5f025e0f5452b83ff10f104be1c48a5f0ca21c4452d812f1d510ffe2a18a6487ab0e2452f81c314d21acc8298a64871302bc52e838910f251ec52b8a6924761c4452d812f2951088652e83d5044229c41a2812f2f96295a1eaca5d14da0f5436984350e8a0d6c05783ff14ae0884538819d0ec6118c273845a88c71b4c1b5843488b70adc36e82c9106e14ec9774459abbe297221ac4352aaa1614531822114e20ffc52b8653015e299429f871b0ab2227c98084a50a66056c166816c886b02bc1108a7107fe295c329870b117a22fc530843514d611642ac8a650a7e574c1fa871b094e12a4453889f2f764c0410b821502c214d222cc43514d62984057822114e20ffc52b86530eaa1a0453686dd04260ab42858a64886b1f84216c2e50b110ffebe5822114e2296c52e83ff14de02bc536956f113e4c041b382c305ca056c5318a650a7e589a1ffc6db04421d8c1ea43fb880a121c208855731e50f56a7f83d487b714fc35683da87ab0b942c485a4844329b405783d5044209821eaca5d0eae13c436e82b12aee1a94164422187aa1a0411043d594de0f545328a5d0dba0ac42558a630012144c069855b14be46842aa988305910f5653284ab14c61624069867f14be1974a4f83b5825a0be2110ca6f14ca5db42558a6301a6297c32e949f05f208841128056873301740e8401180221732067c011019d03ee00880fa871b004475b438b8022200a191c0110a0d0bee0088f5c85a300441ff42cd80223902161c01117d10a360088ae884bb00441914133802204ca0f8c0112c39075e008838c83ab00441cc4155802205520d1c0110c1d066e00888ae8333004433b417f802259da0bec01112c904b6008896281b700444b040858022257a037c01112b501b600884b080d700441c5406980222532033c01107f5015e00882cc806b004401a405580220212029c0d91c7901462138162807f0b4c26987111bca1ad49fb84d30a7e0d0438c889f260201140ad8bad0d6a14fc1a08719113e22944269213175e4c04c5a8ba32f1a0b4c38885d7007d011e28995a2808b589c29a83f3087100fea7f87450b0a1564057853f007e1754453885f0c8a19fc023866b008a60243478de5085e0f92022c67f015e53fc01f85850e8a011c29f85d5114e1f4c2438051172210e41a08045085e17c45a8860500ee3e0c5e54051815e14fc2ea889f26023d04b134047802214fc2ea889f26022da440a9626807f2e2401f88a2804f0fe433f93fb24723774ad98522804b14542ce4023af1a5db45e18b670cd626545de8023178202bc2a68b8f1e460d1c15888ab09de1da4ba885f106fa2f1cc6a40238cd62e3c1a38f088043527497d8618803b43141ea90be8023014402b80db008e11cc033891300ce02bc00881f10042158c0cd8009003900860f880671229004603381f10022014402b80db008e11cc4f881d703e2014402b80db008e11cc46789c48023014402b80db008e11cc03489dd00ce014402b80db008e11cc01380250042008c697801103e2075c02a81f100a2015c06d804708e6014a02ac1f100a2015c06d804708e601ac02a806f0a561be437785ed118a5b044e740118022014402b80db008e11cc0f88067015e075c8f79223135d01a6028805701b6011c23981f100ce01ac034806d00de248c49481d5257222dc057812d0ede007429d850f30f500460338011015d014e4628888803b011c06d805700a2014c24181990f3500460cd81f1003a39d4028805701b6011c2398067122a244c493891f0ac605fc3cb8011034500760cd81f100ce01ac034806d00de00744848915124e24a435a817f10490076146805100ae036c0238473003a09744ed88cb0a9a) (ReplayFast.packedGroup 6 0x17e42f8956d166e1e0c34d47978d76192415b8e730f070d8402f47658cca579a1efcac70dba0ac41ef86e48ea3067c58343df958e1a941ef47198cfe10ba1efcb090e5e60545868b0b07be229442686ad0db65f2c1b38ab106225f1cc288b0487bf55bcbe58ab0873b017c0ce8eb085735db41ce82b90d7a3bbc582439d8cd21994576878d16090ae615c95df11022134c71981b15610ae62f885f92ada2c1211bcb01033f1cbc1ce82b9116a217c1ef84390c8e121c56398090dba067c11b43df80be2b1c1b0839d057222e43b4856d0e5e2b1c0ce966f14fe0adc1ef9775059212e62c590c487bf0cecbd88ac6873b017c2b6872f0ebe067466e4237961a199c02f856d046e22dc3b788b510be2c14563839d14fe197c1ef853b06aa1cb21efc56d0bd2167c21c8483081e2bb21ced83d2bda121c2418b0308722bb432b8604833f2c3433e82b9116a217c333956d033e17c41f095bf087249a41ce8a7f2bbe2b1a15cc05f0ada199c11b94eb05710d8e2a48fb286272c1c241805f0ad65802140cf25101222044c4423da64e06560ce87033106175c16482e50676272411e84b907be1b741b18a0b06ba1c645478ac116362cfc3358281166250c40ca8dea850319ac387864904260cec2d385b90fa20c4c2f9828116860fcc59c8afd1f162baa38cc35d06761ff4a7546ed94ee0c44545436386762b4453c8aab158e2b5c33383630426192472988b50fa6217c9ea8077159a06bc50b943087bf5d6c4a389732cf60f7a25cc7030bae0b94c4185b1047215e4376871909722b4238cc5d7310616c438182390af20b9438c46ed8bae620c2d88703047215e417286ed0e3312e443446edb106175c2d88703047215e417286ed09722a22376c5b1047215e41558aa30973162c17b423d8bae620c0b7823d0e06620c2eb82c905ca5d6c3768107097202bc2c588368ddb08f417286ec8e070d9c10346ed80ba10dc3b085068cef12bc0b64207859a09820e4c21d2f065cbc10381c8860b447497f90e28607175c1b2899b2e3e5d5c03f92d11d460c0ca1b83048cdf175c3a6465185be1e2a30dc3530c1f1d84913460587f2117a2f6c5e30bd910362f1840d1c4517b6be88e1e8bc7157c2bc80ae8b9b057429d888328c610e22e3c15d28c516961fc926105f1165e3ab819703e514e62cf908d10a111fe23f889d2412166a27cc6ad0a2613e2285d21129221682282c4970ec647ba27cc56327d90d7e29f861a86af05742a38a34821f5a9c2c284ab021e27520b9cf7102e6063cc58424d849a0c5217bce711cb204542e242c7863a0d5a104c2c704125c3c18e876084130b1c32f8355043a604c19b978305ee0824a83972f31063e4c17f86fb2d590b1e28582c7033a1b341aa821d3106041c29282e5066e27bc2c5886513e50b1e561850b09f2141429c8a9506be0d54c41810701b614ec25182c715b914e628586cd0cbe1a0c200816d248a175a295c56d2249142e3b095068a0f27bc892450589f214141ab8cfc8a0b34fc2b9833f015e0d54bba8cb931ae15e46d544f99b7e36cc6a38aeb06ae340c5d9833f0ac20d540ce90e3190a197c0838f9286af5c3c96d835705da1d8425dc4bd020d100610f840105f112a6b06888682c312a40b044b790be206432384170d1e028c15494de896335541888d0e87070e0c9e244a79bf238e42ad8e1c890b2f1c391883688c7432c5e38fba88b3067441b43ff8c6e1d0c198427f86ba09fa1c4c00725e1065619d819486171d5cabf42df8a7a0fcc2438a3e853f1d5c395429d8eae55da148c5b10dc9093e33f8782838f17c40d6d56d0db9055e86280e51f0904be2cb8a14812b13fc1f085e309f24f8a036c6370c6203c4185405f844229cc11e8a71025e227c9058a6d035a1b740368a6f012a017a036c157038e29ac11e8a71025e29b40d686dd0dae01b452b808b0426229c3e9824f14b654349c98a5d067606bc481424f847a29c40978a6d035a1b740368a57038e29ac36b824f0be2055c45387d306965c6c03b8a69035e60e425b85c6835b093c2f881ac849f0884539823d14e204bc453885f14da01b452b866708b1055e1108a7314da199c11e8a7100da295c09788a710be055c2f8845882af055c0e38a6b047a29c41108a7314da01b452b81ad0dba5fd452d86b52e3629a477e830d14ba0254a5641ad838e12120abc23d14e208845398a6d025e227c9058a6f30d6055c1108a7314da08f4538812f113e482c537805f06b661ac0e38a6b0cce01b452b8653114e217c0d681e183c21b720d6c1c714d608f4538822114da01b452b812f114e217c0d68988838f08f4538812f113e482c1108a7308c64cba036ca6d049e297411e8a71025e227c905822114e601b440281c70db901b6127806d14ba0874148823d14e204bc44f920b114a2134453886b270e08845398a6b05be1cd4c1f835b0dba5e5452d86b5053a29a432d829f14de1d44be3429f8d9a60e4b5f8339044201ac22f967c853b17cc9609735039e06bc14f8264849f08f4538812f113e482c453885f044229cc154829d14d619b439a835b28ea093c53686450d1617c42f9958114d10a7615c8a5d047a29c4097889f241608840e38a7280db0884539823d14e201b436e812f113e482c52e81c7b07e0b7c148822114e608f4538812f113e482c52e983f0d86))))) (q (q (q (ReplayFast.packedGroup 6 0xcec5e38d8b0a26541c17283df057229fa0b0c1e105e619a42bf8405045e125c0b08217310608545e387110eb60dd48f1852d15b10dd6388875b0a7a2a0210bc669042a2f1c388875b04560adc10b8c97293a63b42c942178e221d6cc6f8881109a15642d487110eb614f410b827385ca2bfa10bc40524260d4c5544215842a1d8439394310cbe2cc454781d3056e0e3c1ba42158e5e04740ff8761116a47b4b98827282c308bc0f0816116861d8408e87270cbe2a2a0b0c22f03c20bcc2bf87110eb60cec202988306a6006454582b731be21fc40b87cf02c24f544818b2d035e602c1c78a59001d058654598df110e1dbc43e881d10fe205c96486690c8e085c10982150dba1a041b491fd11ea23c41f884050ab2114452c8b172dd2481c298853507020582185d56d157109ce39394310cbe26ca117c1e1080a1c443ad82e510590786388857f080a08bc0f087270eae125c3ad8ea504e62b8c2c691ea84e70bcc0f0822f0e4e1d5c388875b1d4a19a42bf827303fe22d4458882310be4b24afd98fb2b7e0e9436e85f10c7e067ca028fb11ece2c4a139c19d04e50b6e1f886690c8e2064411885f10de105c9e282db11c909ce11781e10e4e1d5c20284970afe184488641e188263a94388875b0826078429d82f307e219a42bf864704e60c2c08e81ff0bd222d440c88230706105a185c6dd0e221d6c29d830b16622c6c20585f316721b2433e832710825014254c63f1619102e32384a9314d0c2e29d83f10e221d6c3348a3f2a2509ce0f0853b0e22021c3ad41e1959614ec11782f307e219a42bf81e1159a09cc56b8a3f081509ce3ab8729178e1c042f88609159e5a94116c2e5158d07862028497045e0bcc1f886690afe191c0f086c70eae06743948bc70e020dcc2f8855915921c3c11688411046217c9e2868d1b7609cc0a9422d85ca2d5a0f0c53b045e0bcc2bf8ad71d6a1c342d383f10cd2191c205881910be36ec0f0841711ca0d541168a7883c307841858a7888171e2c564430b87e219a4411885f096e0a7e94786dc83c307841098626845f08bc14f8eb5080a15fc24b858d0615078638683f10cd2191c3ef8875116a21fc95c9911265e22b4563835b03c22b3a185cacb23de1c7c57191ea853f1d5c32f829f09e221a4abb429f8eae55e2117c57f080a08bc24b830a845f0a7c392871f0cae197c315871105e60fc4334857f0c8e101424b875b1e9a3d248d9840b056e637cabb887f2efe21d41178fbc88172a3c2b48669151e07fc45a882310be1144c4b83a50be25f9c3754375880a102cbbf919e853f197c3888405092e1d6c14f82f31d4a0c9429e86150b522a3a192ca81023a2c6a14fc757033a0a7c5e3832485e70bcc57c85ab15f60dd457e8413833a1d5c2bf8405092e444a1bacac50afe191c33381ff116a217c1ba81c715e90dd62bf86470cce16ac57d8ac503fe22d442f86890be21a3c15498090dba206408e8a7d0cbe643457985c1071e0d5432f872d29be14ec20942f385e62bf41ba82f30b562bec1aa865f0db63e4a179c5ab15f62b142bf82f306ce604c53e894111024a7402f866f0dba0d7430d466f8082266c0e797cd15e9186e15b857f080a0b2424b918085e7199c33582f315fa1b74777976c8b57191c30d8af9158a16ac3378afd0d5619acbb686dc8d57186c57c87350bfa1aac5794735958a15fc30d8af90d5a5b9c53e86470cde2bf4344887f2522485419d97c08d572b142bf861b15f21ab4b738a7d0c8e17c42fc94b915ea2abcab788a70d37217c0e3466f8cce397c08e81ff098e17f453e88b5155e2bcc1a8821d2451186e31f85ab0e2215fc202849715e215242ab8aed23d6156c57745ab8ab215fc57785430a722bc22bfc40513c9131eab787dd03fd0dd653e85ab1589071e3449809038d07fe333805f06c263a4ba38e5315fe2bbc333805f06c24bf42ac87350f3e07fa08ec05f06c204743f98797241626f43ad411d85ca08dc1b086671ca604741b082b7068a0de208ec8b50fb604741b082e50d3617c42d582b716820dd426398d3045609acb3f866e898f1b341848a9b039e0d9443b86dc86f71964302411d8afe1a6c2f8811d28520d8415b97b106f60cec18696df098e0bb22bfc71106c20adc333875b137a5ec445a833b067a217cc4c95dd1559047608e86ab0ae5047608e83610d3617c415b833b067a15fc1bd830d2fea1b3446a457f8d3617c455b85f315721b240d683610cce0b945588e53116a192415b82130f0609fc33d8aae823b16ac172811d0d362c242bf85f10c363af40d6878314622be40e7955a8c3716ac1b0866705ca047495388b50fa61a6c2f8822b0e5e186c9508657003206bc19e80770f370c0c36e47978cce1fd43f9929124163b9ca2d46ab86c21aaa3c1d8e9250254221bac22b061a0c743bd83748d37192415b881110fa482c34d98e900bd1a6e3c1869b0c920adc408887d241639ccc8887350d8608dc3f2899b15e91d6e2b98b248d37192415b881110fa482c36e94e90e5e08422d5c7970db608ac2f8869b0b560cec3ad9227121e1d322d5c6db04561cbc2d587610e9916ae2f886db121e1a6c2f885f90db60adc397861b2ada2ae418887830b551d6e36d99348d371a6c115872f0db61d6c1b2874c8d3708ac39786db0eb61d34901833b04561cbc36d875b0e9a) (q (ReplayFast.packedGroup 6 0x607c91c81bf28e601540598057020e1ce20a7c0f70cb20e84a3993fb05720fac30c923927f60fac32c83a128e6125402a812305b206ac0a784bd0c7e13fc3e0850685b30fe433f8522857303dc26184bd0cb20e84a3993fb2472607c142898505d20b9c14f871d057213fc4bc42b9874203dc26192390cb251ccc0f8285130a4fec2aa82e9053e332c38e429fa8da5b6419b428580f2048c7bb922c81ef19641d0947327f60fe4221932101ee48b41f58e1300561864294974b02461342137c0af172614fc5cf425f8eaa094e18e825e8443025c6d04117822e08841298b21150615cc56587630e99094e13781171506094c590426f815e045c5418b2104421b74156857306ce2b2c16483ef06ba45d45e383592fea5c4c2f887d88443045c5418b210442094e593811d15950886bba833b022e2a0c59085730eb65db40208eef039e2c7c0fd85370d5a5f34417860283f701040ef976d0d021b4c1b285d72eea0d6413087130782446496380350c26027208bc21d022e2c9c3698367067207ec36e86810082077c110983900d628ca110cb210ae6045c59381fb0dba1ffc7778b1f0cca01040e7875b15965f2c55a956f114e21ac67785010de107ee3ad8acb1642045c59397cb156a55bc453885f2f822f1c36985732dc617c40fd876304420d74b88830d0e0d07ee3ad8acb1642045c59397cb156a55bc453885f2dc617c41b394fb268619fc812816103f5045e590857315961d6c322872f098e07fc3af8ab5116a22c4bd597950386217c94886dd06b62c74c078457022e17c44e38536846f57742aa8bc72b6508d64348ad0845f5d547bd8084842f488c2aa83a111161d8210ac5f10bfa647a0fdcf3d15bd07861b3812d066106b6248979682c3191c2bf82f30cd205840d6800f03c207ec5a18b1b15ae1ab42a190531dd2229c34d8b3883f74b3458b8ac91cbe131c19285fd0a9e2aca0f0c6690c8e2d145a08b190d76642445a885f0d1217e459b81c715a9059e1928ac8801f06b40b082f307e219a42bf81e102ce143c290800f03f62c04533857b25723ec42b888b5163e3c4436e41fb8ad215243d1869527d9003e38583f10cd2191c593826f161a158c23f800f27da166c3988b39074a1a5c42a85f10d92511c437882310be0a7a0b3c1e1035a0584179857f02ce2c9c0fd8563095107ee1378b27001e07ec254400f87e219a4323845105b2207c40e85f1102e4a4443e800f082e1eec38d868f071e2cc411a8a05151d07ee1378b2707522ce40fd88a70f7617545988db5158107ee36486690c8e217c34485f10ff5059e0f082f307e219a42bf82150af64ae47d888b51046217c22882f1074a17c40b38a67163e15c436494470db9059e323857b0d8622ec95c88b510be0bc40fd83f10cd2208c22a80e108a20e9c0278819082a22c494885490f461eec007851502cd085611b81e1095608520fbc8a7116a07da10ac2f302c206b496683f10c8e10147528335161e0fec1b188192416229c0fbc1f7262107860b081ad080a125c179857f03c208543af91ec842b0584202833483c32d143af853b0eb61c347a4821715a906b60b082f30afe07840d68405092e155c19a91eb0aee085453341ad8c7e06b210ac563062507860d6857f05e6058420284970b1215642738669080a12ac02f8557066a132c26491ed091e0e3c3a28253033a236a0d6c1e102c206b42bf8b410ab2101429b83350a722c5a0f0c405092e06b40b082f30afe078436e82150c8e10141428b370bf252c442f822f0eb50a1634085590d9e0c9c3ad8405045f21542ac83350b3d08562ac82f307e219a42bf86470d5a085427c8549294a4fb40f588a70a2e2064411885f2dd21144bdb82852aae0e5210ac6810d5a15640b082f30afe101419a85891dd261d43688b1f064e229a0f0c1ad02c20bcc2bf81e1042a1ab42ac82f300be031c240881f2522414c58742158e1615642028549294a25b4453898f05b5078602f81ad0ab20584179858115a906b62968405092e058417983f10afe00240d6992d03c20c4c58041e183c2158c2be8a6683c3174c8f28513163d06b6202816105e615fc58485370ac614120b0c1ad05e61c442bf8161042a1d6c202849703c2101c2fe822f0a7614b41898559081508be0d682f30afe058410a81e10cd2074c1c7822f0da250ec04584ce845f05842bf81ad0e220bcc3ad8405092e0784203858906250786388875b03c2034c11782e5160508be388875b0cd20b7c42a87110eb6157429e859e83c31c443ad83f10cd208bc58841ad83c2058438882f307e219a42bf875b035a2cb4117d6df0a7628fc11741ad95a619a432385b30572217c34498090be206b475e42b98e221d6c2028a59045f2154903805e842b05840f0821515a62d0c08e876124662a2a10ac16103c2183c17981e102c20854388875b045e3a9417987110eb6101cbdb887d24161de458684ab0c8e0fc42bf881d0cd217f4398863908a108be3c98b30842b14ecc224161842a0584391853b03c21c44179857f080a125c3ad822f15a610b40e8422f96861c347a4821715a508560b087230afe101410a84970572101424b857f1d6a08ba15cc7110eb614ec19d8bc71b16144c116421582c21c8c2bf8405092e0854752822f8b1a47ba10bc1ff0ad217a416d88b4842b1c443ad87230a76) (ReplayFast.packedGroup 6 0x54c0cf8b1b0aaa06a41ac81e08353041c18e84bd0c420bbc1b3870308f226d45c181a90cb201ac28f4153833e15540fb832702a60854083831d096a1d7c70a4215822e2d0c59f821507b608ee1728b0c82a715540a982218ec60e9a0a9c32703ee155429d86c702da19dc251812d02a609b41648235072a08ec19d833101b618843a2819d05ea058c110805e847714ec2aa81f7064e1b1c0b684a302a612d41bd82130ca609b411a84bd29b2229c3e984db04750dee1368235151219acbfc84ee82a71b7498384890ffe0cec0ad85590a66210c4548152864f0c9c0fb855506b20eac5e643278aaa0d6419381e183c2041a193c55506b207dc1d5875f2e6d011e454855b008d07de0fb800f0aaa2a341938359033a5cbc79981cb165e0db60d890aa83ef15540fb8b41033e2d1408b852d1616156c2aa819f168a2cf45468ad5056e14b408b853b033a16a457d804d08a60da4164924683ef15540cf8b45022e1b6c0fb8b0b0a262cf4004819d0ec6446a185c5131f52484a0fbc555033e14b45a2419f83ee045c29d819f15020b9457f830b12fe2c52185c3451591067e0cf872f0aaa1d7c1ca419f861607dc08b855f0a760b94bba83650676067c0208b06861707dc08b853b06160db436e837b0abe0ea42eb815b09d628f21d4c55f0d761ab4be994ba86f70db436e872f162e0d9435d86ad2986229444f884d24165cfc5898211265d0db608b836d162e1ab41bd436d8cea157c1b6837b0d2a645494d437ba986227c905991d00bd0db63568a910f1d0c2e5408a8b0abe1aec356947d243e28bc53f815b3192175c02f94d51b621b720fbc555167a1554546811d15a9067e33382e5058648940cf4153a9b2185c54440418d861294a28889f0e36187430f9434801f07dc0078abf0aaa054a007cab31576003c5608041155e191413fd2cb022d07de0208aad02c22aea020cab305ca2ac40078ac1008214ec0fb86dd04fe2afc2aa8aad07e650d4336878d157109fe0078ac11566045c2af82e515621294020853b0d86514444f871128f6155c1bd8ab683ef003c5608ab3022e157c1728ab1094a010429d86c328a2227c33a943530d2187c1f9815b155a155455f947d0e36006419d80db020d0136a2f813a8083045c55d8ab3001e2b040a98abf0a7e010434a86c10d8661d455c8ab1113e017c97b920b323a1b72020cabb001e2b040a98abf1566157c29f81f710be013455686450cce010441c41539576003c5608aab023a620c53b40418d663e3455b400f956609fc020801915761d5c55f811715560b94558853f001e19fc02f80d5155a10bc53b8cc503f61b72007c27f008200643ab8abf022e14fc55d82e515622abc007862d316a1acc4208ab710be3e949fd40419576045c17286db1562144c18581530a7609fc3b182e500122aac397805f033a445c3a28041310643ac55b835d0cae1e6a0a9c6db04fe1d8c18582e51562144c397815300122aac0ce911728ae44543a288530e460db4426830d0dd10c2e1728ab10ab62aca13fcaab157653fc17281170b1207420f1c561010d054e00c85f10bf2054c18586dc82a717c456080190bf22ae436786790bd617f455b81530cb6078c9fd8aad02c2100402b8a3a82a700642fc8ab90be22b043678679155617f455b82b114ee618c19382130c922afca9288a704fe017a020cac10032010455583a90da6054a1d4c6430bfa603c4408801078901061e68ac100320104453886b07510f3656086dd15560ac41b38aab0dba1d8cc0a82c907390f1655c86af253a21347b797cc8083190c56080190d025dd42eb80410676077ca928abf0e42147c0358260875301040e781e52f9a2ae20b4c2b12f0101d62f797210bd5004e009865f0e4d00b603f808113c22462009c405002602940ce802d3096293a016c3831cf23e22009c19d0026338c2a28383005a4944929872b0656184c03a8c36805b101400997450799004e6718405070650c40ce8dc30026030473c80bf088201f40168409074605a21d3d4e7072b0b2411a957687070d4c39542358dba21a4439823486eb2b9429e8b1486c745848c38277201d0a7e08f887081eb03d414f4043884e010a193c22b0ef507062a381c081630f4c058432586ca3cb2189c88506e50bce2ba861485e31a9c726404980923972173c47b09d10b6e293852900a9003e0078aac854f1a9c25582a7060d0b662558058852711a4149806d0805031610080c48573100cb28429f89d211bc123831484bb08ac3a6417f80ce5fca0a7c2fb03321bd420783008277053c32c83a128e64fec91c83f9027602040bf81bf0c3214a41c5825d0cfe08a417c425d82fe04ec040807927f619641d094730c32097407b814f0a5233fc504417f81ee15540bf8f32845f06740b2417fae3e0d64ac3413b829e19641d0947327f648e40a0981f2cf604ec1cd8f3305b200ac916871d1d425ac42c5847282770e8432c93fb28e60504c0f9239037e04ec260817f00fa0a7a0bfc3a10cb24feca398141303e053c02a80b307161bfc39c414187d6125402a413b8cb20e84a39981f02764bec0bf413b87421964c0f967b247206fc169814f01ee1554a3993fb07f20ae403e83c507da0f84306946d128a05047cb84732dfe11d41178d090c4219fc74d805d0eb21b74abb813b1b6e23ea15cc3a10cb2))) (q (ReplayFast.packedGroup 6 0x168a081c1f1171e011c2878b9f020615640fc85210f3e2e741379499173107e600485ba82072e7c5c9821303e22e3c0238b930206227c90581f909ce14845d09865172107e65cf8047173a1d8c7cf8ba127e200220f8c0470a1e2e4c057855d03e22e442908b9d03f22e7c1378a5483f3011c0f88b9100161484057848317261574334850f2bba2e34323853d1316166c34982df10a907c60578b93008e134c0048ba131c204be2a0805e81a7632c02f404781a62e4c057826f0206229c44f88a910be482c3b7810f171e011c5d08667273607fa087c55d08b5040e1378b9f0c8a040c38d40478cfe034c13780af173e2e4c98081f1008e2e442ad9405171a017c0ce87ff085e2d945a582c907ca262423391a10be211f40974047808e043c5ce41f1a602034c13780af172616145c8962703d7056c381404781a62e7c5c986db042a229c44f885f03e202bc3b1826f03d62e3c9f88047172107ae3568b93150a3bdc0f583a50be207e210acb9f0d5a19145c987150427151c02f41f197422e4c90585e330d507be1f9853d090e600c3c540d383de034c2aa8b8d05ca02bc02f8b93172212942ad9405140e210c5a588b731b61a945d040d381a607c45c681952bb907c602f8b9303de02bc2a0864707e6004c24387571742199c3c5897d10322e44a1e841083df2e740f7827903fd07be06987030ec1034e02f8b93042a2e842968b9104262e7413c859703de07c42a080d3171a1554aee833b0efd09e65c99223171a034c0574213972614b45c884a502b6017c352875709e22d2c9118b6507ca0b243248b8d2e8a19ac10983f30a8a029473f89a0842b056c02f8b930e5e085413c819d00ba178c3544279972618fc5c88f87015d08565c995dd171a15146be81ff85ca2e420fcd8111731040ea3d8b9700be0a5408141f380ba017a0f8c0af0ab62e4a0e9cb8b1741071e688893d08f106a6b8f81f0833f08a41914181af821faa0b4cebd2c5e28f20a5d427282a37c403e849a824743b4877859521d103a68758c8d21dd03960728de10ab63762072c5630aba3802055c0e504f20afc05540318062017a00bca89002e2a3c01380e9022e048c53e86690906052c4d98169071e074c545818131ba2a320c0c9b30a7e1acc1908a850be26484375416994fa045c013815302d22a3429f86b3319e18b4287943b14fd05a608b8017151e054c91195dd0eae2f1c545943b080e29fa0a5c12314fa045c0748017151e009c0a983a127f648e42f8814507fa05a4aee814b00f20c6c920843c82d32a344e8853f1dee1cc443f850f259250ecc5a8a7e82970e8432c94732472577411b8bc71e9d05169fd83a10cb24c24221812587d64dba091c017151e054c1fc867f024619641d0819f08d5048e00b8a8f00be045c013815313660494546853f318e048c44f85f10dd617f498098112f6a53c454583b3076e002453f87732c16589c0a5815b033a4ee47808180824b005c547867f07f2054c32e92232bba1d5c53c82f9178e2a2c096845f09921b741c78168824738d44d98a8f022e14fcc638321114e229444f838f10be2134980812309ce50ec53f887b2c4e188c0ad868b091221a2091c1170e222a3c54583e72a4e29fa07bd2d3072903a601381170ac2295a00bc027002e157c08b40179512009c0a980e9151a274400b80f71516013413f8a7c81ef4fec2f892390742199c35d986b0d5a22d4459885f109a1a24371944b08fa143c2579309087a13440338285037e049200bca8901d22a344e88667136603dc54586bb30d617f400b96d7001e0ceca1540f79366045c0748a8d0d66009c53a81f281d3054c32e80f71366048c0a980271512488caee80f7035238d44d987110cce230c4638405038e2a2cc3588ed0bfa5484a9b88b5071e05141e8885f28761a2434581f914fe2b640748d232ee221242a998e0838f197408b8a79038e07ce31f8a7e838f2a240ff88b510be4e1c71a89b302a6071c54386eb12ee569c41a8a7d071e11f499041c7951207fc45a885f0cce3dfc0e3848314f906a64d9850f0016548408b8a7f1516636c36186fd116620c498c81271536059e195819482471adca43800e81ef5774397815301ee2a1ca2f8a8b02461ac400782172b65048e54480f7150e517c545986b1166213435d93fb0be257740a995370dc6143cad986ed14f103de9fd85f124720e8491181530b9603dc2278a7d287625dc53f402d805a494a013c153162a048c58b82211636059c58c865d244607cc2968aff0d7e144c01382371622101c4858aef03470e3c1fc867f2642067e2748442804f059c58c922304422c6c0f98123162e054c5408b150a5a2bfc28995dd178e3cd4564800f0d6216e4ba78b11162648e401386cf0cf201d6b03807482cf088458d81670a5a2bfa0b3cb1502462c5c3568a81022e067c447929112422b22091cb151502048c10a8b1a8247048c9d7839482472a0458a815305822bbc0b3866909ce1d5c5648117163206a415b84831a361ad4359800f16220e8491c81bf09a254cc09181a285832a0458a804d1622088458d875700be2b2458c81a90d663c3c45388ab10be1da4af697b116260d6c1ae82c10fc1088658a8a81042b047456441f78c0a1b720d4c33b068a577458c419fa6fa0f9c2f893fb1621054e0a985550352067c1108b1a8353) (q (ReplayFast.packedGroup 6 0x29fa06fc0dd184a0cfc54040dd86860cf400740d7962a047454040cf82c22b0a062cc952bb23a2205ecaeb1586047453d40bb8bf21d9205cd56d1ab902c621392448137017c057805d106d023e058809b16ba002c15b8537011e2ebc24387612aee184c99c9277222502c602f800b01362d7415b8537011e2ebc24383430a9602940ce899d103615445b98bc1178e0174340847706264ce47ba409b8016067402f8537011e2ebc24383550162006419f973721ba026c3b080fd2a8e4c1cab840b1905618a204dc00b033a5cdc85d876105624c1c5b9408facde15540474099a24a074459d408f96ba488c3b0808f0106002c15b85372bba2f1c22c408f8cba07cc396408d8a8e0574a078a3481130a7cabb40738c962caa038cc0b192501b6109836280cb1a049414063a17a43140c78fd680c3123c1774033ae3e055200ac06d002a0ebc07140158112018485a806d01ba0054315863705723f8c07090c504020b3a00ac08900e208ac03090b500da00cc891806500c6037407a90c501c23f8c047969f00e6035cb5e84050862108410d824d220a111c87d82e721c60e048568393002a16d4403880b0f7e0eb40dc85cb05aa5dbc86a408980e2018485a806d043202247f180e101764312044c299062a5a7a038c061216a01b40388fe301c2431410080bb12e901c6b3d806c80c301847f180e1218a01c416480611fc60384862806d00e2022413e90ef1e16438c019876b215a037404690d505aa08ac12c82470f6e172c734843b224a0c543a18684811b0834167408980e201847f180e1218a01b406e843300e201847f180e1218a01b4019912301ba42b448e87c30f72022487d85b527ce06dc11582d30596290c04693be811342b448e87cb10261f0c3dc80611fc60384862806d085603fc06e806d1096111c1f1842b215a01847f180e1218a00cc032808924de441473483ad06fe170c1d14089817a140c11583850b6606d2038c08921aa026413680611fc60384862806d00c603740388683109643ec0ec87cb108e026cc879116813701b401991230dc202c409890ac811301847f180e1218a01b407a80611fc60384862820d013209b403680332246037431586830d02217404d91051b9e212c87d80892b0606940d390ad04a25c22044c7cb1026022426980cf0265026e34180dd07b9026601980dd1cd201c423083dc80e301847f180e1218a03d4036406180c200cc0828e6880c301b4b1f806100da023c06e817d00c201b431e87a080c301b4019912300c2018c06e862b0c6e11a415c826d051e1a0433e90c528aa566424b8eb907ba373c87d82bd080a445c8828071078e435426984d9026641d43ea84d080e31b840a1831680db01b4354806d00663e1406f80e7221e01c404c81572f6a02e4369845d08d212748718243224655549b3811b213a1d8c0b592a102d101b67c280df01ce443c038810502ae026c36380b908ba11a4aaa8243093a0a2c03682692e1a565a05cc4970cc203ba04dcf8501be039c887807102ae068432f809b0e5a02e422e94d72e1a59bcaa340b9892e55cc20f83ce8137197c12284032cde125a04ccf8501be055c06e80c480e33e1406f807101360374073910f08ba035c136862f02ae18d404c90b5006601940318105092e44147348405083a43ec1c083912a8a201a038c15705923e14073910f01be055c1368287051e0a0c1e790b526723e1406f80e7221e041488281570066448c20284290cb243ec1c080b907d2445c03888070f92560c0d281a72bee42b205ccf8501be039c8878105220a00cc73481572246018c0ee84472da65a02019c0b9006643140ab80e12cf63f8a019c0b9033200ca05cc03301723f8c070814f218902ee14480f4817302e40ab963f0172055c04780dd024a103c05d4125806602e4092815682fb0c5405d40b9806602e4330817d08060c020bec0332d1205f205cc03302fa5a2424c845d08d202e410783eb1456111414382fa8067443c0738f85050a0a5473280e3051e13ec12a825904a20a0c04780dd0066348214ac0e3221e039cb3d8f84850b443c0738f851cca083c94b40e3a21e038c7f1415982b21bfcb5740e98c6e325c1b98723052a03a41428336852b0dcc31b8c970e465782142c3730e861d8436683c128d60dcc64b87230a760c6424784250d9a634c18482970bbe5c7c645427f8dde1bf446a42798a7a0fcc333865080871a0c021427586225de4909426f89ca1b3427f8706844f054c2ab421586de437a109ce551fee09d480041ff949a35442af8d5683af18f4114822703ad07e6106862483e3178c2a08007033a002c1c4833f223a1d7439190e2805b07c40ce92270e521cac1eb87eb13e600b43a341f18b1618fc00341b399ee35946b8800b0ac2057419d81b303e2351c2fd83551b1107c66b8800b19ee15840ae819d0a82488c0f8889f260214cc25191250bee001a0f8cd890daa35c20d9c33b18860d6409792231a8d04be2b085c70f5247fa081ccf7244e5cbc6bc92331886072c1a4836c8017002c5cd40478366017a005c0470a1e2e4c057800b172200242528ba10d8604bc350400b83e2011c08180af0a1e2e4c290800b173a57745c6853d320614b45d041f1808e040c05781f1171e143c2ac81f90a42002c3cf8b9d2bba2e645c685f915c6121c4ab88870ede) (ReplayFast.packedGroup 6 0xb46ac87ef31cd031e16980b9033a002c03a80c701bd030e16980b9033a002c03a9223018635c46b38d3f1ab215e4a8382e5020e30e42c580c5014a06c40148f908187488c0ce800b0186351c063c56d0fde4492061c00b0a9606cc4df89a901b902e605c84ab279a05dc0ed40b9a4462b0c08b807515ae2b242af8ac716ae1b0c42188b726222b4203ac00b001a01d451e8ad11ad6357c3ab86a5187a0d2409792231a8101d600680750a6e0b942cb82a080eb0674005800d05a601d405c856101862b4c0038541135244742aa8d4281871d5c9d786a500ea02ec737873b054102ee3528757275e1b9205ccd491ac21cec3ab82a080eb0674005800d0ad6120c03a8d610eae1a949d782c9194e365406390c5217e5c547eb4075888e003403a8ad331ba033a03ac3f5090600140054059a4720e6c03a400d80b21b6c3b0800d022e1b6c169805901630674003809b8fd6449202cc6db001a03f2022c23521890036006852d00890036058809b001a011405c80590176144c35f85672426142c44a8897113211f42438483270e1dbc3b4945701ce14ecc0a80c306765b7c4d99143071e29f453d865d2641030e022800d013602c405c80590176144c2b386bf0a16121c2419815242622643b480e70ea609d4061865d03ee29f205dc045302a02ec35e86b90136016405c80b1001a011453f8b050c92039c4cd86790ff21b741ae87908177016405c80b1001a0114c0a86b105a629fc15b86490b72039c05d8b030fee2c1442686790d9e4874c3140e7867a0adc1be40598172026c00680450d62039c32e85552bba040c28986bf0ace1b9c446880f15924c64093826106ce065475996bf00b201ac28f82031279040e0068ac681cf003456380b90162026c00686b10a261afc2b386e7112e1dbc70885a08173026c0068311158e159c35f8513008a1b6c18680b10d6220b456480b9111a203c98c81271d6502e6ae286e32b822b32058c0450a5a026c05c8311001a011458a8b070616484c29d83751132620c32e95dd0ed20cec1be82350e06098434080b081730034568409b80be003602286db05a6001c05c976d001a0674c0a89c32ea20b94164816f0e46288404d40b9808a0034005833f0622067436d82d3000e039c86c854108c62f6a006c00d0ace15ac2b086db05a6001c05c804481cf0c4419f8102801b00340ce86db05a6001c022911d0db6001c4e187232ea100360ce86db05a6001c022853b0a82039c17b9883001a5c7c1b38d1104c2195cba9928d05b1039e022856b0ace150436d82d3000e02e6bc682e51ba101163f586db017214ec02280e705a6001c0829845310615040ce82f70656003426b89a68173039c0ce86db05a6001c05c87eb223902e6073819d02361fac05c411b823601146b2411b820a0114073819d0db60b4c0038561223a155405c8d4705ca171c6ab93011f3902e636d82d3067e0e2439180b8820b0114073819d0db60b4c0038ba103a60cfc5f0854102060b945e98a2113de144c88b41038eee4362073c0450db60b4c0ce8ad70622039c3b090d881cf1b6c02f819d05ca288458685130ace162c88b40df8366040a05cc00721c5011605c86db05a60674082804481bb0b946a84045808a03741888ac881bb1aec35880b90ada037439988b3109a1b9c289804504e5037602286750dba5ea405c856d31de2b22022c0b90db60b4c0ce80e7008a198c336867501ba1fbc0ce86dd06ca028406f40dd8ada001c2a0852b0b5a447486a871f24a21554b2584d51d75011607386db017215b40ce86bb0d620b4c3c788b3116e21343b786e70a1e011400385410a5616b42cf911d21aa1c7c928847d0aaa592c75d80e909a9011635d80e70d621e3c459884d0dce144c11680b90ada1e3c459811b0aaa039c35886bb109a1b9c092851311624b2416998ef01ba0b9453f804502b6128208dc6bb01ce1ac442686e70a261b6c05c856d0235049628986db0ada14ec08dd845067663bc11640e78db602e40ce831101ce1e3c45892c902360b945ab8e0b1585046e05c86db05a6041600380ff8ec214aa073c19d0ada0b4c331866d0cea037c003852b0b5a4b1438f8723084e438c4d682d72081037e36e899b159d02e636d80df0172017a06fc00b01be60c436d822b05a62dac00686570605037e36d805f067e26e405c8b5306aa5dd45b540b985a607c2006c0b901ce1cbc006835501be03fc08b821100be286c459884d242609ca07fc355067e1d84b9b40df8a6e2c5c003833f033a2cec871400d81ce02e406f853718e22c5c003819d17ba0034050836519a5037e05c80e701be03fc35d83110e5e04142ac89ef0292046c1b0856d2a461e7c710411b86222d4ca0f95af300a2f62082c9b9062263bc5a9941f030d03fe71683110bda63bc5eb40e781ce38a407ec197022d039e05c80e71c6238ec3b08e390b72541c63940e78172605407380072f1a11b4ba8819d059203d614885b10e4620dc8628bc70f31039e5888b17150216e458a40b98172039c61b40ef8e323522073c355043a197c19b95dd039102e66ad8d611ab202e46b282e51aa207fc28995211abd02e66ad8d610172357c0738281194d039ec828d5e8173193c6ac976d0172357ca418809270e220444a98a707ce35242c28d50817317c42fa80b881c7539c14840e1823a)))) (q (q (ReplayFast.packedGroup 6 0x11401480030eae012c00a811709a6021c53d8ae515ce0adc004800d0a26460c007981b0591012e08b855b280a14f4980884f0092515c51e404981aa045a001c11700060124a028843047e035459f4049810e02a2001c045022e156c05686c30e6e22e43b495dd06760de404380ad022e000c202855b017a005426982350cba045c3028587237e43bc2cc92fb019a2832001c0ad0d8600a408b855b0e6e22e43b484a5047e20cc024876f080a1d84022801509a6021c26e83a5002e0474aee804b0676137c0748235056a0acc2d083c926aa111c00185872b3246ec37c8f6681d31ff439b40ad8052011408b855b002a134c0438b3f151e0adc0568b3f0cba1d8407491872306161c37c821723122cc42f98f7f167103a6aee808702a6197408b82c90c2649dc07481230b0e1a0c22497ac81d3021c164865d01bf181474140ad810e2a3c0228b3f056e197408b855b002a134c287815301720b2430992770d3a18142c34029a44602b404380a9008a02b400a8117010e5014421823f167e2a3c24382b7005246e2056c087074d011600a811709a62b440228ac3105a5014421823f0c662b5a022c0131e722aaa00ac117010e0114056823f1086501400a801315562b0c32e8153290d013e00b8a7a8097021c461811d11d50126027804b09c5005602286c3022e159439b88b90ed202b411f8843280a20cc3b7872f09a600542878511009202f6397808702a602a605e8ae4809306742c5912500be045c64b813306761c84195837906ee42740af80a91fc601242e240a985260a6a00ac72f022e1594361819d09a6162c8929425002a017c25286a12632137427091170b4214ec094812b0792037c37e86f921aa448c0fe8ead0152410426290fa81bf2b9c0b395dc815b01140438220808b02b458d80df06d6045c0ce805f0ace011489240df815a2c6c06f808706d60b2206fc7451592021c5409577056e2c52056c0ad15ae021c54783650dba0aac08b855b09a60b2405cc19d09710116043874505920112056c1170ab6021c1b4819d059208d4923408785ca60541aa80ad022e02e42c795dd010d02e63a88b0c810f02e421a80ad0dba045c07b9815010e2c6c58a8add0d860ac424386471175021e05c8435015a1b7408b80f7310614ec250815b302a129430380df010e2baa05cc0ad0942056cc0a82e515862b1c5648ad70fd22b42056c0ad001602b41aa98830a7610d4250815b302a02e4079856f196635f465340b9b02a0b9407480ad31060d54a83822b1aa2355caee80b881e76054056801301e603fc1638cea81ff03a405680f7310614ec1aa84a102b6605451a8843260222dc427991d0b3e57746a384871b0903a605698830a7610d4250815b302a0b940578d71195235641338d52815b0d540ce80f701e6605417280ad015e162c871833f058e620c29d84350942056cc0a82e51932347c6868d1306ba24b2056c355033a03dca8384a1302a03cc17280e90b1603fc0568a51012211c40b140ffb02a0b942c5819d01ee541c21a84a10ce2494c75f8eba81d30d540ce843501fe5c3433881f901d20154aa3849503b903fe25082e506aa541c07998150b1603dc32f80ad28ca2944048805709c903a625082e506aa541c079827f302a162c0ce80f7086a197c0fc929713e60424074805081fb27bc66e40f786aa0602079d50709421d841aa972f2a0e197c187947481cf159c2b08e0281c3004c67840df822e2c542598b3e81bb302c0068954811f023c51e40cf81e62d1cab48f7c81970b240389576818f2c1c58680e1158d03163f8811902dd030e1c189c106a609fc09940bb8ec255da052c54d0e3501d6c6e87570d8e004c19e822b01ee13c405d822b0b6216bc097816e80534ce4abb4013801a0b4c03a80130a6e361c56980070016067407f40138052004c56880a50aaa033a052c029002601d456b8ac915a20b4c29d8667022e15545618e1104f20fcc32381ef159a1e2ca1a838f10be2b1c75088350a4212ac4b983bb159d00a603a87ef047a004c03a8ad715922b44169815b310600a46be8205158d00a60098a792e3e067408b807515ae2b242af82d315c63ccc56681cb036242b2009c07505a6002c0ce8029005a004c05280c305ee4474b8f8ae331063ccc78181cb2159030e03a87ee814b06742a0815d223a426c2c5858d0d960f040b19385012202940618ec52dbe25cc045811281870cac0b684f70311029632e975f08ca109a009c0750fde004c391853b00ea002c014802d033a438c1a480a5018630dc6af966f1a7a26fc06e40c380ea004c014800b033a1c8c01690e3069202942aa80b9801600b4391853b018626a405c8c308187002c6a085c7108622dca75856e81730bcc4d482091a7102960058d651b0a310c4d4966f1a8d00b62b0856d1ac900a601482e51aa500a60058d5902ba01d46b58d710cce1fa40658d7d253e34fc30f83f50a76216c43e865d2cde352c61c8f7f1f1a35a44d88d66802701d43f780b905a6031c009802d001635640ae85792a0e30e4a18853b0cae067491182e51a7e00a42e683f3014a19547b988412e3e206420c974a805b489c16980750365004ea8380b905a606740168d6b1aea002c03a8d850ada004c61e81b104f642b40628106802750340098d40805b0b4c05c819d001601d406180c70fd6) (q (ReplayFast.packedGroup 6 0x30e0018d6e8183000c54640bf80062b5205ec003167902ee0018bde8173000c60440b380062fea058c00319b502b60018c008153000c66440a78006386a050c0031bf502660018ce68127000c73b408f8006360a044c0031c6d021e0018d628107000c735407f80062e2203ec003176101ee0018c1e80eb000c5af407180062fd2025c0030aad0126276826a808b2d6c5c281c317e100ee001835880631df40c4402d90ae53aa00dc3f52966229c44f92990e11006633999132e8d004e29f9875114e217c41186450aba120c64d928f0d46241a006c19d0b1627bc0d08003801a0d4c00189ff06660cdc096816d0e7e38cc3b04003803206740068003138218fc0614003805a006c00c800d010e000c1a980130f4e067417289ef0eea12ec01680190f8d00b600c87ee80370064006835330de0cc4a9a819f0ec100660068353003218c43948003002604b40b6873d24860cbc114863d010e4c1c164852d0f4e067496389ad0296031200cc00d06a64d02009cf39001b000c00d8007001a004c21b87608027000c00d800700620034016819d010e004c05d82dd0bae2802009c0030036001c0cb8049147a00640e880128037006c3ab803b00361b1c085801b0d8e1d5c1e5941926bd006e006802d00060674022801b0e461fbc17289ef17f9006e001802d033a003400d4045801a00b4001819d008a006e00d89730fde27544f78c3a808b0114006802d0652000a022c03b0676067429d87470d9627bc2c583048077000c006802d18d500c604382c90bae0036043803b008a012c038808300760114bb6803b008a012c043803100e200ec00180450096065c0ce8075001a01ec1958485217a03845c2835d193901ee01d8003008a012c0cb802d033a1fc48bd92532bba264c00e40758006067402290c50076012c0cb80870032023c009833f01ce158485d80f506565a9a038c03b008a012c0439317009220a2025c7570e92501c19583bc808b00ec0018007008a0cac31f8632808b00ec00180070eae5c8a01dc7ef000600ec3b080b080775c7c016819d010e00ec92992511bce01fc30989ef038a43147c290d5215a1f8c11990e3187e011201dc19d0136000c016819d010e3aec4f781490d960f040b180970076010c164804b0e461fc40b782390ada05d2025c087059200b4001819d0e5a17940b9816e807700b4001819d10d900b60ce80872cf600b4025971f258e5d14bb580912df25b645148037080a34240b1807d00f61e1c08881c5007601c43b084710c7613fc1e080a703ea27bc2c5968d1fc6443c8918a15220a112ca5a4071810e000c02596d900f65c7c01687572c96001c0e3404b805a021cb3d807109d201d43b08089017e041c2eb80990096155404940998b1a162c1fc84f508e9024e0438003005a01d43b0807109d2067464b85210dde022c4f78e58811301c4044802d0006067404980b30e421c7c0674089810e0304916865d012501d6038802d00061d5c0038d108063037401840718c6e00b419b8723032900c60098070805b00b401882e50b160d9c319404b815e021cb3d819d02ea0b248628fd71b42061401b9090806300b4001819d010e00c43a49409280e0b24315872906560a7485085b102ba05ba018c19d013500b6001819d000e00b451e80190a6e0264009402d8006001c0ce800d005a20340578d13224a15e468f402d8006001c024800d0006001c043967b033a44940a4802d184e00c434184e91f3211da018c03104ba1032024c00d010e4c5c065402d805a002a022c0870026308a001c0030a5a0122001c0450006021c53f40458092012c007800d00060b940228b088097012c001823b022e01d400182e515fe0d4cc0d95dd0dba10e4583853d03c6017a03ac0030459012e39780498006021c17280c6808b01d408b4031810e1d8444840298592022200acefd2ea9002624585ff0d11000e26981170012004c555800315ae2b44c6d88b125922d5c79c8ac28007000c00480131556045c26980870eae2b44569882d0d7e144c32e8153046e2b34c55890b03462b12001c00900262aac001835b30dd0026014800309a600241ad819d0f8a4492004c0090052000c1ad811709a6021c00a819d0b16017c05c80a1151e0adc59f401580520054004800309a6021c3ab8a3d162e2a2c02482b715ce19741ad819d073a431436e949f083500a608b856700bd0056001801506b61c846984015801a003c1a994250e5a005425a8260802b045c00180090a26067410a90c08013134c00a800900061d841ad86cd010e0b24bba81070446175c390923f0512077c03582f8802b0024001835b09a6021c3ab82c90c261b4cc0d85d7265a5e4a004c00306b60024ac284d31416162c043861324ee4492004c0870c2649dc164800306b6045c26986810cfa1a0cb83828f0b0e3a0c1e1844d00620ec45778afd15ee056c34f4003810e000c564800901ae2c6a004c0031592021c5408015022e134c58a8009056e00a43ab8b170a2602b48c1402989a6000c58a8009022e00540438291237a142428986c7162d000e00a84d3010e011401480030eae012c05480bd147a003400781532db902f63ab8117010e002405e8ad902a60adc06f819d2179037e32e80870592184c93b80df107902f604380ad23060adc02740ad810e184c93b90ea8153) (ReplayFast.packedGroup 6 0x31404480ad0196029c2ad80bd033a04b484e81332135032e0ae80bc81931cbc005806f008d01f6369807c818f4e04b128438817741fc13b8fcc817305f405c407f80fe2fca05cc851021d02ce6af835d19a101fea63807f09ee17da03fc6c70a124d0c03ed6bf0ecd01de4e58587235d01d62068e3902c2300a038cded2e023382023c0230171010e0799576804701c4021800b01fe008c42f80ad019619ac057989900fa011c04d84832b821a42023c0470086002c07f802310be02b4065866b31321c6403e404780e2010c00580ff0046217c05680cb0cd6626403e86590fa601d44c485f10b8606bc023807680e302ec021800b01fe008c42f87db0fa602b4065866b00e2190c3b6868b0d1e02cc2f897b5039e02bcc4c848300fa026ca78871900ea21dcb93835b08a601fa05dc0f30176200408e40bb8176008c42f8043001603fc056869101e655dcb8680c710d619fc33c84f3013602cc9bc8151089640a205dc0f329f5008e05780ad0046121c03e848301361fe40218719024601d402f800b033a057c16480f3008e1b7c1be90bb06b60c345e3803b2d4e54ecbfa84532d7e383a011c0c900be156405680bb0aba008a064d5130262017a021c0af008601f405682e501ae035405d404380860b9406b404389a61b4ca578589081e010c02f814b000d010e369836925a65e54021409b8192002c067809b00de2efc68e889f26020b945da80af176e162429f97c32c4d03265df809b019e02bc5db853f30ea227c9058bc5029213ac3c080c902b62f041ad82c281372efc06786ad17821ad45be863f176a1acc5dd81c3169e02bc02f854d069e25fc5e2800b033a2edc2c482b70ab65db42db403d8d8e55f401e8a290a4a2644363803d097e05b201ed57d0d021b1caaa83c10fc200f418d87892786291201ec03d28d6530201ec62b05fe051a01ad71f009600d4369955502061f84abe94af0c5618d41e081630122149401e82ff087d00f63c4831b27861d9a01ac0e70135002600482e5001900262968009007a318c01a806f054a312c63b80d3113e4c041ab801681a719144bd8016807b01bc01a80090ac205ac428804f0079025642288ab06bd013e36992d30087052c079403d808614b401e867f006a002429f95e90592013c04a80d18da605b433b94fb06ce0784381831d054e266428f817711e5025601d81e0809f03cc01485131051010e296978d007b1b4c00480350b1252bc021835d18263044252803d1835010e0048589006a14fcaf4850f0ac2167c1b3819d1a9900962a3804e801302bc004806f16b603ccb9b804316c20e6402f400981a22d3404a8b5100de00249d989b327f6517c02685f116b22d3c466937701a500265ad804316c200d444f9301012a2d440698b4f015e14fc43d83f70c4603445a6804d13661acc2ad88a90ede0094a6a88ab0ed2229c42f938711fe01bc07e813900123194ad38d2d16b217c43b9830d03021a1c1be418180862d8401a809516a202bc2ad806f1a6504e6246859e81fb1acc15d86012a79034e04a8b5100862d84069803481a302545a8804316c200d4037814d015d0256021852d16c1010e5a9805f02720b945a84035806a03cc07140358086309435a80fd11561da4453886b16a61b4c0378c6f0ea63054340836b2eda139c1308c6f05ca0b6425784ad18c216240e781e503be00d4636822501a21b1433282a30bb237cc1d2838c80871b4c130831d01c6060460a836b0e260ee4bb6985518ea0bf43f6911909ee5ce4c6985e70b120bbc2de8095008616fc168418196a60d74540806f03021fe43fa886b25224ecc7b589b3189201349fd945f0a5a31642f88c6d119a31820c0c6c700de0de415485b106d2088c3408489054605ce1e0938481fb01bc68e8c6e80df06041a28347067603f408b81130096061c5408a8b14f6529444f9301280a29fc0c286d300de05cc02f4185830203f4089804b0309061e19d97c1030b03a4671417382b605ca07ec181068e06140c3818b01d2063c0ce86d901f9063e0c580e902da067425580fc83171984bca86d30e3206b4079805f033a15dc3a59124830f0d141a38016830b0d041a3800e83030d1c1a0800f06761b3418e83d511aa1c141b380e682fb14fc9649291318622820bbc0f30e8a18c40bb8331009612f401d8659136905de08380f280e7191403940c1874217240cd84c8809f2a040608543009d05ce1f9970482d74b24948835e82d30674025910c823f321c08f811901ea16c4ae8962682cf1534013c0270225054e0a99415067100a60798028826b04d418341618ac23942072c0e51c463b34704415f81ea1b920abc18b1fb9054e1119476804f045c29f8026829f012c25784ad0cc2004417c40038006089a09ec0030279011e00180468297000c0fd41438006093a011c0030045014e00180528267000c131413180063f22097c003185904b60018e8081b3000c06c412b80060fba094c003188104960018a0281d7000c07541238006641a08ec00303d9046e0018e188233000c3c2411380060cd2084c0031cb5041600197a48207000cc2440ff80065e6a07bc003191d03d600193e481e7000c3b140e980061d62073c0030ebd03860018d4481bf000c66a40dd800632c206bc00317a1033e0018bc28197000c5ba40c780063012062c0031c9d))) (q (ReplayFast.packedGroup 6 0x15846b5401181060d3c1a680210036057403780031b0a33c400886d3038605b46ba84a32ff9000e00c801b0106008400181c1147a05742a385790ee2215c421932f03050066010801b0006057404185470af200b2001c021003615e4041800315ca2b4400c92ab31924c345834003800600660418b2b0d6601cc010801b0af22b44037801910c21c5c57b8b33113e1e3490594eb0db900960018231010500861728083003602bc29f8bcf0ab6017c0108c0314ea010435a86b3069e0112010cbcf015e020c00d853f0ab61294064814d175a000c5f898c7113e4c040f5853280370b9470080831abe01bc0128e230042229444f88a91062213490587ad003634549098a3d020e128c0148e39094e1b0c326983f064a3342014c1071c46056c0418d5f00de0d9c0f08b15007604b40bc8bdb033a491443281150ace025c04f802701664eec13d90ee804f1a0424e88e08037380400d8a3d01e6020c6af806f1c460084b9b88a90ede0d440b380e3312638e200dc0831abe01bc012815b1c46008445487ad063a2c540968179022a0bb41a8832b18de26d4900801a804b1c0c0418d5f1c4601bc7008e390042227c905930d17b5008604193b310c638ac00dc0031b5d005e041864b1b96000c71f40118106002461e40038cb248e49fd83a1319200940268003037a005c00d84af095a015c0338011016a10fc1f58987019a127c07889e723b60cac2c48034803700949fd83a1099a006c379816c80374fec1d08025099a0fb402698c901ca48e474a895902da1b3c0144017a47206f40cd959a80074fec2f898c90042013402a80590112039431a92390416071401581ab004a0e8432c800309a20fb474a82db003659ecadc96a90f9a005cb8f85891cb1005e00b808280370714041843d130e033407887cd005e005e00b8af7162a009c00d86dc805f5c7c27e400381ca00bc001839700a21624117405980aa48e49fd820b00420714017802b009a0094c6485f1074219640a2853b00060394b8f858900b20e7c02d967b2d5248b403c81370a5e2f3c5df8bdb03ce2fda02dc43f019a059202cc6590e721c741f5942280ab4fec02698c900420e6cb9092390416071401780250742196420280830b9630bc0498a3d0b0e272c07491e123a60f1c02a86350bb605140b684b50f7a20ec8924055880a0e84049858727f60e6cb9089cb23c2172c8e983c70d7e419491c820b035617c402c84231ea614747e0850f0a76000c0b88a4a809b0fe4010923927f6082c026813b0cf60732026d8c9009a009491c93fb0416015404086190cf610ba02ad239037a4fec10583a10cb25abc0a0838b016a607a026c02524724fec10583a10cb2517c1cf804d037a01542948f9709a20e2c10f85a5010a01e4034405580aa050405b981e804b009403b804d24724fec105805b05b612ec0604077804a4fec91c820b00ee186433d83f9004210bc0e64077804a00841d093fb2472196404083eb0c16607c09d825b0496494c19b4025804263249fd83a124720094047809901020fb41f583e1018212f4045897324a6042c050858300ee1b4c2c3407781ca28f4369833901d21ef41df84b100ed028612d824b066d02669fd92390416009430c808f037a008404c810b011617740aa4099a7f648e410587d6811f6324012802124724fec1059607011e186436b838702da12f40a240938d9e19e402c408fa4724fec105802112850096c6480e531924feca2f930f0042009404586cd0215022e91c81bd07420a347c0817e8113022c04140258042020c01280f7002e0d2c0074025a7f6517cc6485f1010602246378c8918ba319c01281e6811300849fd945f319217c404180890117343c68a8d291a0e079c2a3800e8113020c329923927f60084b03945f022a63240d786b501120c343f382e081134c3c2f880890116161cacc80830d6a194c91b916923c2229c44f85d10b9e21ac9058a93011e3872045c6d3011625e2044c0830d6a194c2f884ff0112128c43388b1012611e404740938106376470495d31c01023e041808f1bfa03b46fa408f919a4ae473640898d6a57fa014c0e90b0e4492010c0210d9a0084a2f98c927f648ec026930f247206fc1d086590cee05b403381d705f200a41718145010b12d470a80e70e821d0c01e8338805348e40df802128be63249fd923b009a4c3c33b81d50742075c033816d0cb2036c1988091088605fc0018621097a03ec07285890ee90086c6493fb0cb2008430580290bc249a42ee83b502d900a601098c9147a48e40df923b27f617c41d08659010600a404281212a66056417640858106196491c83a127f617c4c64923b037e28f4010802900ce075c0ea808505f20cdc33c85db012205b4221817f03d2164425e80030c4203ec4f9402986760ba4079808900ce075c17c86790cfa0e5444882910f5600a2044c6772a661ae428e850f0a76292a010d8c924764fec09d80e50b120084079912481070b9404480ad0106032c04780bd2e3e028404983670cfe5e340a1819d025a04cc876835d01325dd40a583230802095c04e40a1811e02b405e80a7094a032c0ad8361018a049425940838196056c05380a10106024c2bd89f90111020e04480a1014e03142b180bd06ce15047d1883f2602213ca2b8a3d00fe6344287826f05e2020c2c487e08197) (q (ReplayFast.packedGroup 6 0x26a436e4009800a00041b4868129ce5db400e833b009e0b14003849d01d60904790800b033a00c4244810d133100161b3820706ce056c00086d30006007419d804b001205b40848111033a001433f96a70226058c04e811f21850016369816d022200049c2811300360012004c001003e002c00780030da60f049c2801b0dba32a465389a9194100063698001091200240b9801a80130004244819d00120004a7380f306d2007419d976d0d020054369816d07824e14008815500d600ec309841b04be4f0c0bb8031001500461b496be801300041b4801d29ce03cc111852d000e00ec19c86132786330a000c015001e1cbc36e80050cfe10bc1fc819d0592000406e80df008e02c40af807b01ea15840ae8343218642ec86280112121000600a80050cfe10bc164819d001e0fe436e86d30006005c0008009194e0a442d8806f01e6209c85d835b00760344aaa4001802a001433f842f07f2005c164819d001e1b743698003001605bc021882721860d6c0b696bf00020b32004c017000a0674007867f0dba15840ae8009181a0d3ca798095113e1ebc980817b02f20d5c0518115194a5a9c2c2877480130b240ce806f0012004cabb909121860044862401780060b24002819d001e19fc36e8019195202bc0958c1702ea0574009825d2122430c1958035002305dc28f4005801e1b740018005002e00640578021108622a40088ca88043003c36e82eb198100660078cce802f000c322800f002e329c65f806f090626ec2b58b6a802f000c322800f002e02e46514017800601bc00b8011113e4c04007809b06ae14b465e40178c8a120c2ae8d32800b003c36e80b1001e037c05483f50e5e000c2418005008d005600a80f329ce005a00ac015002e19fc217814a802f003c36e811b01620064667401586ce1b4c29685890eaa00f4a7b4007803e5afcbca800f0da6005c01086dd002a001c000c01d00fe000401e4021af2a005c38c868129ce5db401980f30b1211c40104015af2a003c36986dd000e0074bca80172d7e198438c821d00062f1c0118eb308f20054086803724f206a4ab98492804701fcb5f847109ca0c7c0aa893d05b1007e00e979500062f1c19d800f0da61cbc00b804b0226008c3a7875501e615640ce801f20e6445454d813f0df611c4928911f270a058c4cc903f07b2009c0188091093a092401c810116d602bc0238b6300e2495c01f87948047044c00780030cfe1a0424b89eb02d1007e08680f9133212744794007800e040a00ed72303c203ca009c19d059242ec004c00301ea0adc004400f801e09b41648013153d005e1b3810480270d9c007826d0a1a0b24338801304ae005c3f0807d05ca4f0a00bc6d30e82147c1e089988027003c13697c10591003e0ce83670da6007c3aa95550006003c15682b10a1a09b400b817501ea30dc619864500261a64ae9833b07fd005e001800f0562005c00f801d0da61d5431b862b2aaa09b421b8153006e09945c1803504e1007e00b800f01f2008cbe08003055a0ac461b826d01ea05d4005848f10d20bb4097815d1846007cb0796a71865008e19d80030562002c2868559024e0abc156826d004605d407a8119186e185c0b5889f10a24c040878c330b0a30d41ab823480470cec005979500460b9408b8ced018635646a986b50c8a0232011d6bf00161d043698023017e021c4d480e10cee0552011c01d0ab2185c454876f00462b249a4982f090603bc69e4023803a185c45487ad0ede227c3d8930100161d042ac80232d4e00944d4815d02f606440558192804b043c5624023803a002c2ac8589085e031c0ae8b6e803f000c07a8645023d005e00b8003001e0ac400540178006003c158850d002e03cc00f96bf15361434079851b04da11c4bb787e10cf209840b18999003a109c0c4814f02ed007e00b801f2d7e143400b800f0176009403680030562146c369801d0312012c00083c112cd00063a080f30da60cb41cb85f705fe0004257806b087e05540bb401d81b2014c08b40178da605cc103400f8a1a1b4c011800f002e1d140ce885902e606ea00bc19d001e008c286826d0da65e8c6d094151be2555419580f321765f0400b812b04fe0072007c02304da067400783672f1a054c031400f8a1a1d143a0819d04da00a407c804908f200b400797c106e204a485d400f820a04344cc848f005600ec0078033009614642f2402d80c2094cbfa84530c122632015c48f05a6041401d810d133209243ce402981e61432011c50d0046000c33586d3015e017c2a6800301e60324005819d00522f1c85d402980de004427788ab0be21da49818706804b06340ab40218db204d200dc36900c9005e097813c802301bc30b40038036020c0018011167e151c01080e700ea0674671827b2249004600880210036020c00c8017022e1c0c2b0815b0052210c45493b30e36009459540298da61bdc00d40178106006c00c8021002e00440ae8561012a1ebc0bd80a302f204540b588510b3a143c0ce83672d7e1c0c014911d2242438402e874104de0c8c25184270a66190442188a90149005e041801b00320044010801705ca1c6c704889f26020d5a014c021003605740ce827b213a1dd401a40198a7e151c08b40118036020c0088547003100460088083003301bc56840118022020c03780210036) (ReplayFast.packedGroup 0 0x2e5001a0d9c0028009059200040078003000e32a46508ca70016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40964 : (runProg 6 (evenMask 217) (s40964,get4 s40964 0) p40964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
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
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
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
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h64 h78 h79 h91 h93 h96 h106 h109 h112 h120 h122
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u93 Z3149 93) 117) 121)
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have good : Claims4 f s40964 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,Z6979,(R u1 Z5 1)⟩,⟨(R u68 Z1002 68),(R (R Z4636 u109 109) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1913 117),(R (R Z5052 u79 79) u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2679,(R (R Z5792 u109 109) u120 120),Z2679,Z2679⟩⟩,⟨⟨(R u68 Z172 68),Z3828,Z7242,(R u68 Z172 68)⟩,⟨Z1153,(R (R Z4760 u78 78) u109 109),Z1153,Z1153⟩,⟨Z2033,(R Z5179 u120 120),Z2033,Z2033⟩,⟨(R u117 Z2847 117),Z5982,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4052 u79 79),(R Z7468 u16 16),(R u1 Z389 1)⟩,⟨(R u91 Z1387 91),(R (R Z4869 u78 78) u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2235,Z5360,Z2235,Z2235⟩,⟨(R Z3099 u122 122),Z6442,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z718,Z4290,Z7654,Z718⟩,⟨(R u1 Z1663 1),(R (R Z4945 u79 79) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2421,(R (R Z5647 u96 96) u120 120),Z2421,Z2421⟩,⟨Z3372,(R Z6788 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3683,(R Z7030 u64 64),(R u65 Z24 65)⟩,⟨(R u117 Z1062 117),(R Z4678 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1954,Z5072,Z1954,Z1954⟩,⟨(R u53 Z2725 53),(R (R Z5818 u109 109) u112 112),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z225,Z3874,(R (R Z7306 u16 16) u64 64),Z225⟩,⟨Z1178,(R Z4779 u78 78),Z1178,Z1178⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5235 u96 96),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 Z2922 57),Z6126,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4106 u79 79) u120 120),(R (R Z7485 u16 16) u64 64),(R u106 Z476 106)⟩,⟨(R u91 Z1430 91),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u106 Z2271 106),Z5403,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3199,Z6494,Z3199,Z3199⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z4458 u96 96),Z7679,(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u106 Z1755 106),(R (R Z4990 u79 79) u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2479 u16 16) u64 64),Z5675,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3425,Z6826,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3738,(R Z7079 u16 16),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1102,(R Z4713 u120 120),Z1102,Z1102⟩,⟨Z1974,(R Z5125 u96 96),Z1974,Z1974⟩,⟨Z2753,(R Z5840 u112 112),Z2753,Z2753⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z3976 u78 78) u79 79),(R Z7429 u16 16),(R Z280 u78 78)⟩,⟨Z1205,(R Z4798 u78 78),Z1205,Z1205⟩,⟨(R u106 Z2173 106),(R Z5261 u112 112),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z3010 57),(R Z6234 u16 16),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4164 u112 112),Z7525,(R u4 Z560 4)⟩,⟨Z1513,(R Z4901 u78 78),Z1513,Z1513⟩,⟨Z2352,(R (R Z5594 u96 96) u120 120),Z2352,Z2352⟩,⟨Z3245,Z6657,Z3245,Z3245⟩⟩,⟨⟨Z901,Z4506,(R Z7795 u64 64),Z901⟩,⟨Z1815,(R Z5009 u79 79),Z1815,Z1815⟩,⟨(R Z2607 u122 122),Z5693,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3498,(R Z6882 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3780,Z7152,(R u4 Z152 4)⟩,⟨Z1123,(R (R Z4740 u78 78) u79 79),Z1123,Z1123⟩,⟨Z2009,(R Z5157 u109 109),Z2009,Z2009⟩,⟨(R u117 Z2789 117),(R Z5858 u120 120),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4022 u78 78) u112 112),(R Z7449 u16 16),(R u4 Z340 4)⟩,⟨Z1314,(R Z4843 u78 78),Z1314,Z1314⟩,⟨Z2213,Z5305,Z2213,Z2213⟩,⟨Z3072,Z6354,Z3072,Z3072⟩⟩,⟨⟨(R Z620 u29 29),Z4218,Z7602,(R Z620 u29 29)⟩,⟨Z1563,(R Z4920 u79 79),Z1563,Z1563⟩,⟨Z2405,(R (R Z5629 u96 96) u109 109),Z2405,Z2405⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z6710 u64 64),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z956,(R Z4594 u112 112),(R Z7831 u64 64),Z956⟩,⟨(R u68 Z1854 68),(R (R Z5035 u79 79) u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2647,(R (R Z5728 u109 109) u120 120),Z2647,Z2647⟩,⟨Z3550,(R Z6942 u16 16),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3641,(R Z6991 u64 64),(R u1 Z11 1)⟩,⟨(R u68 Z1010 68),(R Z4648 u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1935,(R Z5056 u79 79),Z1935,Z1935⟩,⟨Z2694,(R (R Z5798 u112 112) u120 120),Z2694,Z2694⟩⟩,⟨⟨(R u1 Z176 1),Z3832,Z7280,(R u1 Z176 1)⟩,⟨Z1162,(R (R Z4764 u78 78) u120 120),Z1162,Z1162⟩,⟨Z2045,(R Z5183 u120 120),Z2045,Z2045⟩,⟨(R Z2880 u64 64),Z6010,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4060 u79 79),(R (R Z7473 u16 16) u64 64),(R u65 Z418 65)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R Z4873 u78 78),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨Z2239,Z5370,Z2239,Z2239⟩,⟨(R Z3104 u122 122),Z6454,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z722,Z4303,Z7658,Z722⟩,⟨(R u65 Z1700 65),(R Z4950 u79 79),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2449 u79 79) u109 109) u112 112),(R Z5652 u96 96),(R (R (R Z2449 u79 79) u109 109) u112 112),(R (R (R Z2449 u79 79) u109 109) u112 112)⟩,⟨Z3380,(R (R Z6792 u16 16) u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3690,(R Z7036 u64 64),(R u65 Z28 65)⟩,⟨(R u117 (R u93 Z1069 93) 117),Z4686,(R u117 (R u93 Z1069 93) 117),(R u117 (R u93 Z1069 93) 117)⟩,⟨Z1962,(R Z5084 u120 120),Z1962,Z1962⟩,⟨(R u53 Z2736 53),(R (R Z5822 u109 109) u112 112),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z250,Z3878,(R Z7400 u16 16),Z250⟩,⟨Z1182,(R Z4783 u78 78),Z1182,Z1182⟩,⟨(R u57 Z2102 57),(R (R Z5240 u96 96) u112 112),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2942 121),(R Z6166 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z500,(R Z4118 u79 79),Z7495,Z500⟩,⟨(R u93 Z1475 93),(R Z4889 u78 78),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u106 Z2284 106),(R Z5408 u120 120),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R (R Z3206 u122 122) u125 125),Z6562,(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4466 u96 96),Z7688,(R u65 Z840 65)⟩,⟨Z1782,(R (R Z4995 u79 79) u112 112),Z1782,Z1782⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5679,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3451,Z6839,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3746,Z7089,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1107,(R Z4718 u120 120),Z1107,Z1107⟩,⟨Z1982,(R Z5130 u109 109),Z1982,Z1982⟩,⟨(R u53 Z2757 53),(R Z5844 u112 112),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z302,(R Z3980 u78 78),(R (R Z7433 u16 16) u64 64),Z302⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R Z4830 u78 78) u96 96) u109 109),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R (R u106 Z2183 106) u122 122),Z5266,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u121 Z3027 121),(R Z6306 u16 16),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4176 u120 120),Z7546,(R u68 Z577 68)⟩,⟨Z1517,(R Z4905 u79 79),Z1517,Z1517⟩,⟨Z2362,(R (R Z5600 u96 96) u109 109),Z2362,Z2362⟩,⟨Z3256,(R Z6669 u64 64),Z3256,Z3256⟩⟩,⟨⟨Z914,(R Z4526 u112 112),Z7805,Z914⟩,⟨(R u4 Z1825 4),(R (R Z5022 u79 79) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2611 u122 122),Z5699,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3505,(R Z6900 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3787,(R Z7173 u16 16),(R u68 Z160 68)⟩,⟨Z1127,(R (R Z4745 u78 78) u79 79),Z1127,Z1127⟩,⟨Z2013,(R (R Z5165 u109 109) u112 112),Z2013,Z2013⟩,⟨(R u53 Z2809 53),(R Z5863 u120 120),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4032 u78 78),(R Z7455 u16 16),(R u4 Z353 4)⟩,⟨Z1331,(R Z4847 u78 78),Z1331,Z1331⟩,⟨Z2220,(R Z5309 u120 120),Z2220,Z2220⟩,⟨(R Z3077 u64 64),Z6370,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z659,Z4230,(R Z7631 u64 64),Z659⟩,⟨(R u93 Z1594 93),(R Z4928 u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2409,(R (R Z5633 u96 96) u112 112),Z2409,Z2409⟩,⟨Z3326,Z6734,Z3326,Z3326⟩⟩,⟨⟨Z970,Z4604,(R Z7836 u64 64),Z970⟩,⟨(R u68 Z1862 68),(R (R Z5039 u79 79) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2660,(R (R Z5734 u112 112) u120 120),Z2660,Z2660⟩,⟨Z3581,Z6947,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3649,(R Z7008 u64 64),(R u1 Z15 1)⟩,⟨(R u68 Z1016 68),(R (R Z4658 u112 112) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1945,Z5062,Z1945,Z1945⟩,⟨(R Z2713 u120 120),Z5804,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u65 Z206 65),Z3860,(R Z7295 u16 16),(R u65 Z206 65)⟩,⟨Z1167,(R Z4768 u78 78),Z1167,Z1167⟩,⟨Z2053,(R Z5189 u120 120),Z2053,Z2053⟩,⟨(R Z2884 u64 64),Z6034,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4076 u79 79),(R Z7477 u16 16),(R u65 Z431 65)⟩,⟨Z1407,(R (R Z4877 u78 78) u109 109),Z1407,Z1407⟩,⟨Z2247,Z5387,Z2247,Z2247⟩,⟨Z3158,Z6470,Z3158,Z3158⟩⟩,⟨⟨(R Z727 u16 16),(R Z4426 u96 96),Z7665,(R Z727 u16 16)⟩,⟨(R Z1734 u42 42),(R (R Z4982 u79 79) u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2453 u79 79) u109 109),Z5657,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3386,Z6803,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R Z7070 u16 16),(R u65 Z32 65)⟩,⟨Z1087,(R Z4694 u120 120),Z1087,Z1087⟩,⟨Z1966,(R Z5115 u96 96),Z1966,Z1966⟩,⟨(R u117 Z2741 117),(R Z5827 u109 109),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z257,Z3882,(R Z7411 u16 16),Z257⟩,⟨Z1191,(R Z4790 u78 78),Z1191,Z1191⟩,⟨(R u121 Z2123 121),(R Z5245 u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2950 57),Z6186,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z517 u27 27),Z4126,Z7506,(R Z517 u27 27)⟩,⟨(R (R u93 (R Z1495 u89 89) 93) u125 125),(R Z4893 u78 78),(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R u93 (R Z1495 u89 89) 93) u125 125)⟩,⟨Z2316,(R Z5413 u120 120),Z2316,Z2316⟩,⟨Z3230,(R Z6626 u64 64),Z3230,Z3230⟩⟩,⟨⟨Z882,Z4478,Z7754,Z882⟩,⟨Z1790,(R Z5000 u79 79),Z1790,Z1790⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5685 u109 109),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3460,Z6850,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3759,Z7108,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1114,Z4726,Z1114,Z1114⟩,⟨Z1998,(R Z5134 u120 120),Z1998,Z1998⟩,⟨(R u53 Z2761 53),(R (R Z5849 u112 112) u120 120),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z323,(R Z3988 u78 78),(R Z7439 u16 16),Z323⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z4834 u78 78) u96 96) u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R (R u106 Z2188 106) u122 122),(R (R Z5288 u109 109) u120 120),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u121 Z3037 121),(R Z6322 u16 16),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4190,Z7567,(R u68 Z586 68)⟩,⟨(R u93 Z1531 93),(R Z4912 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2370 u42 42),(R (R Z5617 u96 96) u109 109),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R Z3260 u125 125),Z6678,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z924,(R Z4538 u120 120),(R Z7814 u64 64),Z924⟩,⟨(R u4 Z1833 4),(R Z5027 u79 79),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2633,(R Z5717 u109 109),Z2633,Z2633⟩,⟨Z3530,(R Z6916 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3800,(R Z7196 u16 16),(R u68 Z164 68)⟩,⟨Z1131,(R (R Z4749 u78 78) u79 79),Z1131,Z1131⟩,⟨Z2024,(R Z5169 u109 109),Z2024,Z2024⟩,⟨(R u53 Z2819 53),Z5867,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4037 u78 78),(R Z7459 u16 16),(R u68 Z367 68)⟩,⟨(R (R Z1339 u89 89) u122 122),(R (R Z4852 u78 78) u112 112),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨Z2224,(R (R Z5348 u96 96) u120 120),Z2224,Z2224⟩,⟨Z3085,Z6386,Z3085,Z3085⟩⟩,⟨⟨Z669,Z4242,Z7641,Z669⟩,⟨Z1611,(R (R Z4933 u79 79) u120 120),Z1611,Z1611⟩,⟨Z2413,(R (R Z5637 u96 96) u112 112),Z2413,Z2413⟩,⟨Z3339,(R Z6764 u16 16),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z980 4),Z4620,Z7843,(R u4 Z980 4)⟩,⟨(R u53 Z1874 53),(R (R Z5043 u79 79) u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2666,(R Z5739 u120 120),Z2666,Z2666⟩,⟨Z3613,Z6964,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R Z7015 u64 64),(R u65 Z20 65)⟩,⟨(R u117 Z1053 117),(R Z4668 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1949,Z5067,Z1949,Z1949⟩,⟨(R Z2717 u120 120),(R Z5811 u120 120),(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u65 Z213 65),Z3864,(R Z7301 u16 16),(R u65 Z213 65)⟩,⟨Z1174,(R Z4775 u78 78),Z1174,Z1174⟩,⟨(R Z2078 u112 112),(R Z5201 u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2917 57),Z6094,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4094 u79 79) u112 112),(R Z7481 u16 16),(R Z462 u42 42)⟩,⟨Z1420,(R (R Z4881 u78 78) u109 109),Z1420,Z1420⟩,⟨(R Z2264 u42 42),(R Z5397 u112 112),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3181 u64 64),Z6482,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z4442 u96 96) u112 112),Z7674,(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u106 Z1743 106),(R (R Z4986 u79 79) u96 96),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2465,Z5662,Z2465,Z2465⟩,⟨Z3417,Z6820,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3732,(R Z7074 u16 16),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1097,Z4706,Z1097,Z1097⟩,⟨Z1970,(R (R Z5120 u96 96) u112 112),Z1970,Z1970⟩,⟨(R u117 Z2747 117),(R (R Z5834 u109 109) u120 120),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3886,(R Z7423 u16 16),(R Z275 u78 78)⟩,⟨Z1198,(R Z4794 u78 78),Z1198,Z1198⟩,⟨(R u106 Z2166 106),(R Z5251 u112 112),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2999,Z6214,Z2999,Z2999⟩⟩,⟨⟨Z546,Z4144,(R Z7511 u64 64),Z546⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R Z4897 u78 78),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨Z2321,(R Z5587 u96 96),Z2321,Z2321⟩,⟨(R Z3235 u64 64),Z6642,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z890,(R Z4488 u112 112),(R Z7786 u64 64),Z890⟩,⟨Z1805,(R (R Z5005 u79 79) u112 112),Z1805,Z1805⟩,⟨Z2582,(R (R Z5689 u112 112) u120 120),Z2582,Z2582⟩,⟨Z3489,Z6863,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3763,Z7122,(R u4 Z144 4)⟩,⟨Z1118,(R (R Z4734 u78 78) u79 79),Z1118,Z1118⟩,⟨Z2004,(R Z5140 u109 109),Z2004,Z2004⟩,⟨(R u117 Z2785 117),(R Z5853 u120 120),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4008 u78 78),(R (R Z7443 u16 16) u64 64),(R Z332 u79 79)⟩,⟨Z1302,(R Z4838 u78 78),Z1302,Z1302⟩,⟨Z2198,(R Z5295 u112 112),Z2198,Z2198⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6338 u16 16),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4209,(R Z7577 u64 64),(R u68 Z592 68)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z4916 u79 79),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2401,(R (R (R Z5625 u96 96) u109 109) u112 112),Z2401,Z2401⟩,⟨(R (R Z3311 u112 112) u120 120),Z6694,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨(R Z942 u27 27),Z4546,(R Z7822 u64 64),(R Z942 u27 27)⟩,⟨(R u4 Z1838 4),(R (R Z5031 u79 79) u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2639,(R Z5721 u120 120),Z2639,Z2639⟩,⟨Z3536,(R Z6935 u16 16),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3809,(R (R Z7201 u16 16) u64 64),(R u68 Z168 68)⟩,⟨Z1137,(R (R Z4755 u78 78) u96 96),Z1137,Z1137⟩,⟨Z2028,(R Z5175 u112 112),Z2028,Z2028⟩,⟨(R u117 Z2843 117),Z5958,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4044 u78 78),(R Z7464 u16 16),(R u68 Z377 68)⟩,⟨(R u91 Z1375 91),(R Z4856 u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2230,Z5352,Z2230,Z2230⟩,⟨Z3095,Z6418,Z3095,Z3095⟩⟩,⟨⟨(R Z675 u16 16),(R Z4262 u96 96),Z7648,(R Z675 u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z4939 u79 79) u96 96),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2417,(R Z5642 u96 96),Z2417,Z2417⟩,⟨Z3353,(R Z6783 u16 16),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z987 4),(R Z4630 u109 109),(R Z7852 u64 64),(R u4 Z987 4)⟩,⟨(R u117 Z1900 117),(R Z5048 u79 79),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2671,(R Z5747 u120 120),Z2671,Z2671⟩,⟨Z3617,(R Z6970 u64 64),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3633,Z6980,(R u1 Z7 1)⟩,⟨(R u68 Z1004 68),(R Z4638 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1919 u109 109),(R (R Z5053 u79 79) u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2690,(R Z5793 u109 109),Z2690,Z2690⟩⟩,⟨⟨(R u68 Z173 68),Z3829,Z7272,(R u68 Z173 68)⟩,⟨Z1158,(R (R Z4761 u78 78) u112 112),Z1158,Z1158⟩,⟨Z2038,Z5180,Z2038,Z2038⟩,⟨(R u117 Z2848 117),Z5986,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4054 u79 79),(R Z7469 u16 16),(R u1 Z392 1)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z4870 u78 78),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z2236,Z5362,Z2236,Z2236⟩,⟨(R Z3100 u122 122),(R Z6446 u64 64),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z719,Z4291,Z7655,Z719⟩,⟨(R u65 Z1689 65),(R Z4947 u79 79),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2425,(R (R Z5648 u96 96) u120 120),Z2425,Z2425⟩,⟨Z3373,(R Z6789 u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3684,Z7031,(R u65 Z25 65)⟩,⟨(R u117 (R u93 Z1064 93) 117),(R Z4679 u120 120),(R u117 (R u93 Z1064 93) 117),(R u117 (R u93 Z1064 93) 117)⟩,⟨Z1957,(R Z5075 u96 96),Z1957,Z1957⟩,⟨(R u53 Z2728 53),(R (R (R Z5819 u109 109) u112 112) u120 120),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z228,Z3875,(R Z7342 u64 64),Z228⟩,⟨Z1179,(R (R Z4780 u78 78) u120 120),Z1179,Z1179⟩,⟨Z2083,(R Z5236 u96 96),Z2083,Z2083⟩,⟨(R u57 Z2926 57),Z6130,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4108 u79 79) u120 120),(R Z7486 u16 16),(R u106 Z482 106)⟩,⟨Z1435,(R (R Z4886 u78 78) u112 112),Z1435,Z1435⟩,⟨(R u106 Z2272 106),(R Z5404 u120 120),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3200,Z6509,Z3200,Z3200⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4459 u96 96),Z7682,(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1761,(R Z4991 u79 79),Z1761,Z1761⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z5676 u120 120),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3427,Z6827,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3739,(R Z7080 u16 16),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1103,(R Z4714 u120 120),Z1103,Z1103⟩,⟨Z1975,(R Z5126 u96 96),Z1975,Z1975⟩,⟨(R u53 Z2754 53),(R Z5841 u112 112),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z281,(R Z3977 u78 78),(R Z7430 u16 16),Z281⟩,⟨Z1208,(R (R Z4826 u78 78) u96 96),Z1208,Z1208⟩,⟨(R u106 Z2175 106),Z5262,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z3011 57),(R Z6294 u16 16),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4166,Z7528,(R u4 Z561 4)⟩,⟨Z1514,(R Z4902 u78 78),Z1514,Z1514⟩,⟨Z2356,(R Z5595 u96 96),Z2356,Z2356⟩,⟨Z3246,Z6658,Z3246,Z3246⟩⟩,⟨⟨Z908,Z4510,Z7797,Z908⟩,⟨Z1816,(R Z5010 u79 79),Z1816,Z1816⟩,⟨(R Z2608 u122 122),Z5695,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3500,(R Z6883 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3783,Z7160,(R u4 Z153 4)⟩,⟨Z1124,(R (R Z4742 u78 78) u79 79),Z1124,Z1124⟩,⟨Z2010,(R Z5158 u112 112),Z2010,Z2010⟩,⟨Z2806,(R Z5859 u120 120),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4024 u78 78) u112 112),(R Z7450 u16 16),(R u4 Z341 4)⟩,⟨Z1325,(R Z4844 u78 78),Z1325,Z1325⟩,⟨Z2215,Z5306,Z2215,Z2215⟩,⟨(R Z3073 u64 64),Z6358,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4222 u109 109),(R Z7604 u64 64),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1573,(R Z4921 u79 79),Z1573,Z1573⟩,⟨Z2406,(R (R Z5630 u96 96) u109 109),Z2406,Z2406⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z6716 u16 16),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u91 Z958 91),(R Z4596 u112 112),Z7833,(R u91 Z958 91)⟩,⟨(R u68 Z1857 68),(R (R Z5036 u79 79) u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2649,(R Z5730 u109 109),Z2649,Z2649⟩,⟨Z3566,(R Z6943 u16 16),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,Z7003,(R u1 Z12 1)⟩,⟨(R u68 Z1012 68),(R Z4650 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1937,Z5057,Z1937,Z1937⟩,⟨Z2695,(R Z5799 u112 112),Z2695,Z2695⟩⟩,⟨⟨(R u1 Z180 1),Z3854,(R Z7289 u64 64),(R u1 Z180 1)⟩,⟨Z1163,(R Z4765 u78 78),Z1163,Z1163⟩,⟨Z2047,Z5186,Z2047,Z2047⟩,⟨(R Z2881 u64 64),Z6014,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4070 u79 79) u96 96),(R Z7474 u16 16),(R u65 Z422 65)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R Z4874 u78 78),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2240,Z5372,Z2240,Z2240⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6462,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z723,Z4306,(R Z7659 u64 64),Z723⟩,⟨(R u65 Z1703 65),(R Z4951 u79 79),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u112 112),Z5654,(R (R (R Z2450 u79 79) u109 109) u112 112),(R (R (R Z2450 u79 79) u109 109) u112 112)⟩,⟨Z3382,Z6794,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,(R Z7038 u16 16),(R u65 Z29 65)⟩,⟨Z1076,Z4690,Z1076,Z1076⟩,⟨Z1963,Z5085,Z1963,Z1963⟩,⟨(R u117 Z2737 117),(R (R Z5824 u109 109) u120 120),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z251,Z3879,(R Z7401 u16 16),Z251⟩,⟨Z1184,(R (R Z4786 u78 78) u96 96),Z1184,Z1184⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5241 u96 96),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),(R Z6174 u16 16),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨Z506,(R Z4120 u79 79),Z7501,Z506⟩,⟨(R u93 Z1476 93),(R (R Z4890 u78 78) u120 120),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R Z2293 u112 112),Z5409,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R (R Z3207 u122 122) u125 125),Z6577,(R (R Z3207 u122 122) u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4467 u96 96),Z7691,(R u65 Z843 65)⟩,⟨Z1787,(R Z4997 u79 79),Z1787,Z1787⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5680 u109 109) u112 112),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3452,Z6844,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3754,Z7091,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1108,(R Z4719 u120 120),Z1108,Z1108⟩,⟨Z1984,(R Z5131 u112 112),Z1984,Z1984⟩,⟨(R u53 Z2758 53),(R Z5846 u112 112),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z303,(R Z3982 u78 78),(R Z7434 u16 16),Z303⟩,⟨(R Z1231 u120 120),(R (R (R Z4831 u78 78) u96 96) u112 112),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z5277 u109 109),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u121 Z3028 121),(R Z6310 u16 16),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4178,Z7554,(R u68 Z580 68)⟩,⟨Z1518,(R (R Z4908 u79 79) u96 96),Z1518,Z1518⟩,⟨Z2363,(R (R Z5601 u96 96) u112 112),Z2363,Z2363⟩,⟨Z3257,(R Z6670 u64 64),Z3257,Z3257⟩⟩,⟨⟨Z915,(R Z4528 u112 112),Z7806,Z915⟩,⟨(R u4 Z1827 4),(R Z5023 u79 79),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2613,Z5701,Z2613,Z2613⟩,⟨Z3506,(R Z6902 u16 16),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3789,(R Z7190 u16 16),(R u68 Z161 68)⟩,⟨Z1128,(R (R Z4746 u78 78) u79 79),Z1128,Z1128⟩,⟨Z2018,(R Z5166 u109 109),Z2018,Z2018⟩,⟨(R u53 Z2810 53),(R Z5864 u120 120),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4033 u78 78) u120 120),(R Z7456 u16 16),(R u68 Z361 68)⟩,⟨(R (R Z1336 u89 89) u122 122),(R Z4848 u78 78),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨Z2221,(R (R Z5344 u96 96) u109 109),Z2221,Z2221⟩,⟨(R Z3078 u64 64),Z6374,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z660,Z4234,Z7633,Z660⟩,⟨(R u91 Z1597 91),(R (R Z4929 u79 79) u109 109),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2410,(R (R (R Z5634 u96 96) u112 112) u120 120),Z2410,Z2410⟩,⟨Z3327,Z6740,Z3327,Z3327⟩⟩,⟨⟨(R u4 Z973 4),(R Z4606 u120 120),Z7837,(R u4 Z973 4)⟩,⟨(R u68 Z1863 68),(R (R Z5040 u79 79) u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2661,(R Z5735 u112 112),Z2661,Z2661⟩,⟨Z3585,Z6953,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3651,Z7009,(R u1 Z16 1)⟩,⟨(R u53 Z1027 53),(R (R Z4660 u112 112) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1946,Z5064,Z1946,Z1946⟩,⟨(R Z2714 u120 120),Z5806,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u65 Z207 65),Z3861,(R Z7297 u16 16),(R u65 Z207 65)⟩,⟨Z1169,(R (R Z4771 u78 78) u96 96),Z1169,Z1169⟩,⟨Z2056,(R Z5195 u96 96),Z2056,Z2056⟩,⟨(R Z2885 u64 64),(R Z6042 u16 16),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z436 u89 89),(R Z4080 u79 79),(R (R Z7478 u16 16) u64 64),(R Z436 u89 89)⟩,⟨(R Z1415 u27 27),(R (R Z4878 u78 78) u109 109),(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨Z2248,(R (R Z5390 u109 109) u112 112),Z2248,Z2248⟩,⟨Z3175,Z6471,Z3175,Z3175⟩⟩,⟨⟨(R Z728 u16 16),(R Z4434 u96 96),(R Z7666 u64 64),(R Z728 u16 16)⟩,⟨Z1735,(R (R (R Z4983 u79 79) u96 96) u109 109),Z1735,Z1735⟩,⟨Z2455,(R Z5659 u120 120),Z2455,Z2455⟩,⟨Z3412,(R Z6805 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3722,(R Z7071 u16 16),(R u65 Z33 65)⟩,⟨Z1088,(R Z4695 u120 120),Z1088,Z1088⟩,⟨Z1967,(R Z5116 u96 96),Z1967,Z1967⟩,⟨(R u117 Z2742 117),(R (R Z5828 u109 109) u120 120),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z258,Z3883,(R Z7417 u16 16),Z258⟩,⟨Z1193,(R (R Z4791 u78 78) u109 109),Z1193,Z1193⟩,⟨(R u121 Z2125 121),(R Z5246 u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2951 57),Z6194,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4138 u96 96),Z7508,(R u91 Z529 91)⟩,⟨(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R Z4894 u78 78) u120 120),(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R u93 (R Z1496 u89 89) 93) u125 125)⟩,⟨Z2318,(R Z5414 u120 120),Z2318,Z2318⟩,⟨(R Z3232 u64 64),Z6630,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z885,(R Z4482 u109 109),(R Z7758 u64 64),Z885⟩,⟨Z1797,(R Z5001 u79 79),Z1797,Z1797⟩,⟨Z2560,(R Z5686 u109 109),Z2560,Z2560⟩,⟨Z3465,Z6852,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3760,Z7109,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1115,Z4727,Z1115,Z1115⟩,⟨Z2000,Z5135,Z2000,Z2000⟩,⟨(R u53 Z2762 53),(R Z5850 u112 112),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z3998 u78 78) u96 96),(R Z7440 u16 16),(R Z328 u79 79)⟩,⟨Z1288,(R (R Z4835 u78 78) u96 96),Z1288,Z1288⟩,⟨Z2189,(R Z5289 u109 109),Z2189,Z2189⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6326 u16 16),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4202 u96 96),Z7574,(R u68 Z587 68)⟩,⟨(R u93 Z1533 93),(R (R Z4913 u79 79) u109 109),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2374 u42 42),(R (R Z5618 u96 96) u112 112),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R Z3261 u125 125),Z6682,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R Z938 u27 27),(R Z4540 u120 120),(R Z7816 u64 64),(R Z938 u27 27)⟩,⟨(R u4 Z1834 4),(R Z5028 u79 79),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2634,(R Z5718 u112 112),Z2634,Z2634⟩,⟨Z3531,(R Z6917 u16 16),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3801,(R Z7198 u16 16),(R u68 Z165 68)⟩,⟨Z1132,(R (R Z4750 u78 78) u79 79),Z1132,Z1132⟩,⟨Z2025,(R Z5171 u109 109),Z2025,Z2025⟩,⟨(R u53 Z2820 53),(R Z5869 u120 120),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4038 u78 78),(R (R Z7460 u16 16) u64 64),(R u68 Z371 68)⟩,⟨(R u91 Z1372 91),(R Z4853 u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2225,(R Z5349 u96 96),Z2225,Z2225⟩,⟨Z3086,Z6394,Z3086,Z3086⟩⟩,⟨⟨Z670,Z4243,(R Z7642 u64 64),Z670⟩,⟨Z1617,(R Z4934 u79 79),Z1617,Z1617⟩,⟨Z2414,(R Z5638 u96 96),Z2414,Z2414⟩,⟨Z3341,Z6776,Z3341,Z3341⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4622 u109 109) u112 112),(R Z7845 u64 64),(R u4 Z982 4)⟩,⟨(R u53 Z1879 53),(R Z5044 u79 79),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2667,Z5742,Z2667,Z2667⟩,⟨Z3614,Z6965,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R Z7021 u64 64),(R u65 Z21 65)⟩,⟨(R u117 Z1056 117),(R Z4670 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1950,(R Z5069 u120 120),Z1950,Z1950⟩,⟨(R Z2718 u120 120),(R Z5812 u120 120),(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u65 Z214 65),Z3866,(R Z7303 u16 16),(R u65 Z214 65)⟩,⟨Z1175,(R (R Z4776 u78 78) u109 109),Z1175,Z1175⟩,⟨(R Z2079 u120 120),Z5202,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2919 57),(R Z6098 u64 64),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4096 u79 79) u112 112),(R (R Z7482 u16 16) u64 64),(R Z464 u42 42)⟩,⟨(R u91 Z1422 91),(R (R Z4882 u78 78) u109 109),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2266 u42 42),(R (R Z5399 u112 112) u120 120),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3182 u64 64),Z6486,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R Z4446 u96 96),Z7675,(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1744,(R (R (R Z4987 u79 79) u96 96) u120 120),Z1744,Z1744⟩,⟨(R Z2475 u64 64),(R Z5672 u109 109),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3418,Z6821,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3733,(R Z7076 u16 16),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1098,Z4708,Z1098,Z1098⟩,⟨Z1971,(R Z5121 u96 96),Z1971,Z1971⟩,⟨(R u117 Z2748 117),(R Z5836 u109 109),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z3958 u120 120),(R Z7424 u16 16),(R Z276 u78 78)⟩,⟨Z1200,(R (R Z4795 u78 78) u120 120),Z1200,Z1200⟩,⟨(R u106 Z2167 106),(R Z5254 u120 120),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z3000 57),Z6218,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4146,Z7516,(R u4 Z548 4)⟩,⟨Z1500,(R (R Z4898 u78 78) u120 120),Z1500,Z1500⟩,⟨Z2348,(R Z5589 u96 96),Z2348,Z2348⟩,⟨Z3237,Z6646,Z3237,Z3237⟩⟩,⟨⟨Z895,Z4490,Z7788,Z895⟩,⟨Z1808,(R Z5006 u79 79),Z1808,Z1808⟩,⟨Z2585,(R Z5690 u112 112),Z2585,Z2585⟩,⟨Z3491,Z6871,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3775,Z7131,(R u4 Z145 4)⟩,⟨Z1119,(R (R Z4735 u78 78) u79 79),Z1119,Z1119⟩,⟨Z2005,Z5142,Z2005,Z2005⟩,⟨(R u117 Z2786 117),Z5855,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4014 u78 78),(R Z7444 u16 16),(R Z333 u79 79)⟩,⟨Z1305,(R Z4840 u78 78),Z1305,Z1305⟩,⟨Z2207,(R Z5296 u112 112),Z2207,Z2207⟩,⟨Z3052,(R Z6342 u16 16),Z3052,Z3052⟩⟩,⟨⟨Z599,Z4210,Z7586,Z599⟩,⟨Z1553,(R (R Z4917 u79 79) u120 120),Z1553,Z1553⟩,⟨Z2402,(R (R Z5626 u96 96) u109 109),Z2402,Z2402⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z6698 u64 64),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R u91 Z948 91),Z4548,Z7824,(R u91 Z948 91)⟩,⟨(R u68 Z1848 68),(R (R (R Z5032 u79 79) u109 109) u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2644,Z5723,Z2644,Z2644⟩,⟨Z3540,(R Z6936 u16 16),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3823,Z7209,(R u68 Z169 68)⟩,⟨Z1141,(R Z4756 u78 78),Z1141,Z1141⟩,⟨Z2029,(R Z5176 u112 112),Z2029,Z2029⟩,⟨(R u117 Z2844 117),(R Z5970 u16 16),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4046 u78 78),(R Z7465 u16 16),(R u68 Z378 68)⟩,⟨(R u91 Z1377 91),(R Z4857 u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2232,Z5354,Z2232,Z2232⟩,⟨Z3096,Z6422,Z3096,Z3096⟩⟩,⟨⟨(R Z676 u16 16),Z4266,Z7649,(R Z676 u16 16)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z4940 u79 79),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2418,(R (R Z5643 u96 96) u120 120),Z2418,Z2418⟩,⟨Z3355,(R Z6784 u16 16),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z4633 u109 109) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1903 117),(R Z5049 u79 79),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2675,(R Z5748 u120 120),Z2675,Z2675⟩,⟨Z3618,Z6973,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3635,(R Z6981 u64 64),(R u1 Z8 1)⟩,⟨(R u68 Z1006 68),(R Z4639 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1924,(R Z5054 u79 79),Z1924,Z1924⟩,⟨Z2691,(R Z5795 u109 109),Z2691,Z2691⟩⟩,⟨⟨(R u68 Z174 68),Z3830,Z7275,(R u68 Z174 68)⟩,⟨Z1160,(R Z4762 u78 78),Z1160,Z1160⟩,⟨Z2039,Z5181,Z2039,Z2039⟩,⟨(R Z2857 u120 120),Z5990,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4056 u79 79),(R Z7471 u16 16),(R u1 Z398 1)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R Z4871 u78 78),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨Z2237,(R Z5366 u112 112),Z2237,Z2237⟩,⟨(R Z3101 u122 122),Z6450,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z720,(R Z4298 u120 120),Z7656,Z720⟩,⟨(R u65 Z1692 65),(R (R Z4948 u79 79) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2444,(R (R Z5649 u96 96) u120 120),Z2444,Z2444⟩,⟨Z3375,(R Z6790 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3686,(R Z7033 u64 64),(R u65 Z26 65)⟩,⟨(R u117 Z1065 117),Z4682,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1959,(R Z5080 u109 109),Z1959,Z1959⟩,⟨(R u53 Z2729 53),(R (R Z5820 u109 109) u112 112),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z248,Z3876,(R Z7376 u64 64),Z248⟩,⟨Z1180,(R Z4781 u78 78),Z1180,Z1180⟩,⟨(R u57 Z2095 57),(R Z5238 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2936 121),Z6145,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4114 u79 79),(R (R Z7487 u16 16) u64 64),(R Z487 u78 78)⟩,⟨Z1436,(R (R Z4887 u78 78) u112 112),Z1436,Z1436⟩,⟨Z2278,Z5405,Z2278,Z2278⟩,⟨Z3204,(R Z6530 u64 64),Z3204,Z3204⟩⟩,⟨⟨Z811,(R Z4462 u96 96),Z7683,Z811⟩,⟨Z1765,(R Z4993 u79 79),Z1765,Z1765⟩,⟨Z2507,Z5677,Z2507,Z2507⟩,⟨Z3430,(R Z6828 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3741,(R (R Z7081 u16 16) u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1104,(R Z4715 u120 120),Z1104,Z1104⟩,⟨Z1976,Z5127,Z1976,Z1976⟩,⟨(R u53 Z2755 53),(R Z5842 u112 112),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z291,(R Z3978 u78 78),(R Z7431 u16 16),Z291⟩,⟨Z1211,(R (R Z4827 u78 78) u96 96),Z1211,Z1211⟩,⟨(R u106 Z2177 106),(R Z5264 u120 120),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3013 57),(R Z6298 u16 16),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4174 u120 120),(R Z7530 u64 64),(R u4 Z566 4)⟩,⟨Z1515,(R Z4903 u78 78),Z1515,Z1515⟩,⟨Z2357,(R Z5596 u96 96),Z2357,Z2357⟩,⟨Z3247,Z6662,Z3247,Z3247⟩⟩,⟨⟨Z911,Z4520,Z7800,Z911⟩,⟨Z1818,(R Z5011 u79 79),Z1818,Z1818⟩,⟨Z2609,Z5697,Z2609,Z2609⟩,⟨Z3501,(R Z6886 u16 16),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3784,(R Z7171 u64 64),(R u4 Z154 4)⟩,⟨Z1125,(R (R (R Z4743 u78 78) u79 79) u109 109),Z1125,Z1125⟩,⟨Z2011,Z5159,Z2011,Z2011⟩,⟨(R u53 Z2807 53),Z5860,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4026 u78 78),(R Z7451 u16 16),(R u4 Z346 4)⟩,⟨Z1326,(R (R Z4845 u78 78) u120 120),Z1326,Z1326⟩,⟨Z2216,(R Z5307 u120 120),Z2216,Z2216⟩,⟨(R Z3074 u64 64),Z6362,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z657,(R Z4226 u112 112),Z7606,Z657⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R Z4924 u79 79) u96 96),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨Z2407,(R (R Z5631 u96 96) u109 109),Z2407,Z2407⟩,⟨Z3319,Z6725,Z3319,Z3319⟩⟩,⟨⟨(R u91 Z961 91),Z4598,Z7834,(R u91 Z961 91)⟩,⟨(R u68 Z1859 68),(R (R Z5037 u79 79) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2658,(R Z5731 u109 109),Z2658,Z2658⟩,⟨Z3568,(R Z6944 u16 16),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3645,Z7005,(R u1 Z13 1)⟩,⟨(R u68 Z1013 68),(R Z4654 u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1939,(R Z5060 u96 96),Z1939,Z1939⟩,⟨Z2706,(R Z5801 u112 112),Z2706,Z2706⟩⟩,⟨⟨(R u1 Z186 1),Z3858,(R Z7291 u64 64),(R u1 Z186 1)⟩,⟨Z1164,(R Z4766 u78 78),Z1164,Z1164⟩,⟨Z2050,(R Z5187 u120 120),Z2050,Z2050⟩,⟨Z2882,Z6022,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4072 u79 79) u96 96),(R Z7475 u16 16),(R u65 Z424 65)⟩,⟨Z1394,(R Z4875 u78 78),Z1394,Z1394⟩,⟨Z2241,(R Z5383 u112 112),Z2241,Z2241⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6466,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z724,Z4310,Z7661,Z724⟩,⟨Z1706,(R (R Z4979 u79 79) u96 96),Z1706,Z1706⟩,⟨(R (R (R Z2451 u79 79) u109 109) u112 112),(R Z5655 u109 109),(R (R (R Z2451 u79 79) u109 109) u112 112),(R (R (R Z2451 u79 79) u109 109) u112 112)⟩,⟨Z3384,Z6796,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,(R Z7053 u16 16),(R u65 Z30 65)⟩,⟨Z1079,Z4692,Z1079,Z1079⟩,⟨Z1964,Z5086,Z1964,Z1964⟩,⟨(R u117 Z2738 117),(R Z5825 u109 109),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z253,Z3880,(R Z7408 u16 16),Z253⟩,⟨Z1186,(R Z4787 u78 78),Z1186,Z1186⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5243 u96 96) u120 120),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2947 57),Z6178,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z514 u27 27),Z4122,Z7502,(R Z514 u27 27)⟩,⟨(R u93 Z1481 93),(R Z4891 u78 78),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2299,Z5411,Z2299,Z2299⟩,⟨(R (R Z3209 u122 122) u125 125),Z6602,(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨(R Z859 u89 89),Z4470,Z7706,(R Z859 u89 89)⟩,⟨Z1788,(R (R Z4998 u79 79) u120 120),Z1788,Z1788⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5681 u109 109),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3456,Z6845,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3756,Z7092,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1110,(R Z4720 u120 120),Z1110,Z1110⟩,⟨Z1986,Z5132,Z1986,Z1986⟩,⟨(R u53 Z2759 53),(R (R Z5847 u112 112) u120 120),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z304,(R Z3984 u78 78),(R Z7435 u16 16),Z304⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z4832 u78 78) u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z5281 u120 120),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6314 u16 16),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4182,(R Z7556 u64 64),(R u68 Z581 68)⟩,⟨Z1519,(R Z4909 u79 79),Z1519,Z1519⟩,⟨Z2364,(R (R Z5604 u96 96) u120 120),Z2364,Z2364⟩,⟨(R Z3258 u125 125),(R Z6671 u64 64),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z916,Z4530,(R Z7807 u64 64),Z916⟩,⟨(R u4 Z1828 4),(R Z5024 u79 79),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2623,(R Z5702 u120 120),Z2623,Z2623⟩,⟨Z3527,Z6908,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3791,(R Z7191 u16 16),(R u68 Z162 68)⟩,⟨Z1129,(R (R (R Z4747 u78 78) u79 79) u120 120),Z1129,Z1129⟩,⟨Z2021,(R Z5167 u109 109),Z2021,Z2021⟩,⟨(R u53 Z2817 53),(R Z5865 u120 120),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4034 u78 78) u120 120),(R Z7457 u16 16),(R u68 Z365 68)⟩,⟨(R (R Z1337 u89 89) u122 122),(R Z4850 u78 78),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨Z2222,(R (R Z5345 u96 96) u112 112),Z2222,Z2222⟩,⟨Z3083,Z6377,Z3083,Z3083⟩⟩,⟨⟨Z661,(R Z4238 u120 120),Z7637,Z661⟩,⟨Z1607,(R (R Z4930 u79 79) u112 112),Z1607,Z1607⟩,⟨Z2411,(R (R Z5635 u96 96) u112 112),Z2411,Z2411⟩,⟨Z3331,Z6742,Z3331,Z3331⟩⟩,⟨⟨(R u4 Z976 4),Z4610,(R Z7839 u64 64),(R u4 Z976 4)⟩,⟨(R u68 Z1864 68),(R (R Z5041 u79 79) u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2663,(R Z5736 u112 112),Z2663,Z2663⟩,⟨Z3586,Z6956,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3671,Z7010,(R u1 Z17 1)⟩,⟨(R u53 Z1030 53),(R Z4662 u112 112),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1947,(R Z5065 u109 109),Z1947,Z1947⟩,⟨(R Z2715 u120 120),Z5808,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u65 Z208 65),Z3862,(R Z7298 u16 16),(R u65 Z208 65)⟩,⟨Z1172,(R Z4772 u78 78),Z1172,Z1172⟩,⟨Z2060,Z5196,Z2060,Z2060⟩,⟨(R u57 Z2914 57),Z6077,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z440,(R Z4088 u79 79),(R Z7479 u16 16),Z440⟩,⟨(R Z1418 u27 27),(R (R (R Z4879 u78 78) u109 109) u120 120),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2249,(R (R Z5393 u109 109) u120 120),Z2249,Z2249⟩,⟨(R Z3179 u64 64),Z6474,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z729 u16 16),(R (R Z4438 u96 96) u109 109),(R Z7672 u64 64),(R Z729 u16 16)⟩,⟨(R Z1736 u42 42),(R (R (R Z4984 u79 79) u96 96) u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2456,Z5660,Z2456,Z2456⟩,⟨Z3413,Z6812,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3727,(R Z7072 u16 16),(R u65 Z34 65)⟩,⟨Z1090,Z4698,Z1090,Z1090⟩,⟨Z1968,(R Z5118 u96 96),Z1968,Z1968⟩,⟨(R u117 Z2744 117),(R (R Z5832 u109 109) u120 120),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z264,Z3884,(R Z7420 u16 16),Z264⟩,⟨Z1196,(R (R Z4792 u78 78) u112 112),Z1196,Z1196⟩,⟨(R u106 Z2163 106),Z5247,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2953 57),Z6206,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4140 u96 96),Z7509,(R u91 Z535 91)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z4895 u78 78),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2319,Z5415,Z2319,Z2319⟩,⟨(R Z3233 u64 64),Z6634,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z887,(R Z4484 u109 109),Z7759,Z887⟩,⟨Z1802,(R Z5003 u79 79),Z1802,Z1802⟩,⟨Z2576,(R Z5687 u112 112),Z2576,Z2576⟩,⟨Z3467,Z6860,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3761,Z7112,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1116,Z4730,Z1116,Z1116⟩,⟨Z2001,Z5136,Z2001,Z2001⟩,⟨(R u53 Z2763 53),(R Z5851 u112 112),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4000 u78 78) u96 96),(R Z7441 u16 16),(R Z329 u79 79)⟩,⟨Z1299,(R (R Z4836 u78 78) u96 96),Z1299,Z1299⟩,⟨Z2194,(R Z5290 u109 109),Z2194,Z2194⟩,⟨(R u121 Z3039 121),(R Z6330 u16 16),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4204 u96 96),Z7575,(R u68 Z589 68)⟩,⟨(R u93 Z1535 93),(R (R Z4914 u79 79) u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u106 Z2391 106),(R (R Z5621 u96 96) u120 120),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3263 u125 125),(R Z6686 u64 64),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z940,Z4542,Z7819,Z940⟩,⟨(R u4 Z1836 4),(R (R (R Z5029 u79 79) u109 109) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2635,Z5719,Z2635,Z2635⟩,⟨Z3533,(R Z6933 u16 16),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3803,(R Z7199 u16 16),(R u68 Z166 68)⟩,⟨Z1134,(R Z4751 u78 78),Z1134,Z1134⟩,⟨Z2026,(R Z5172 u112 112),Z2026,Z2026⟩,⟨(R u53 Z2821 53),(R Z5870 u120 120),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4039 u78 78),(R Z7461 u16 16),(R u68 Z372 68)⟩,⟨(R u91 Z1373 91),(R Z4854 u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2226,(R Z5350 u96 96),Z2226,Z2226⟩,⟨Z3087,(R Z6398 u64 64),Z3087,Z3087⟩⟩,⟨⟨Z671,Z4246,Z7643,Z671⟩,⟨(R Z1628 u64 64),(R Z4935 u79 79),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2415,(R (R Z5639 u96 96) u120 120),Z2415,Z2415⟩,⟨Z3351,(R Z6781 u16 16),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4624 u109 109) u112 112),(R Z7847 u64 64),(R u4 Z984 4)⟩,⟨(R u53 Z1885 53),(R Z5045 u79 79),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2668,(R Z5743 u120 120),Z2668,Z2668⟩,⟨Z3615,Z6967,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R Z7026 u64 64),(R u65 Z22 65)⟩,⟨(R u117 (R u93 Z1058 93) 117),(R Z4672 u112 112),(R u117 (R u93 Z1058 93) 117),(R u117 (R u93 Z1058 93) 117)⟩,⟨Z1951,Z5070,Z1951,Z1951⟩,⟨(R u53 Z2721 53),(R Z5813 u120 120),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3868,(R Z7304 u16 16),(R u65 Z218 65)⟩,⟨Z1176,(R (R Z4777 u78 78) u112 112),Z1176,Z1176⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5204 u120 120),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 Z2920 57),(R Z6110 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4098 u79 79),(R Z7483 u16 16),(R Z466 u42 42)⟩,⟨(R u91 Z1424 91),(R (R Z4883 u78 78) u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2268 u42 42),(R Z5400 u112 112),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3183,(R Z6489 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R Z4454 u96 96) u120 120),Z7676,(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,⟨(R u106 Z1749 106),(R (R Z4988 u79 79) u96 96),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z5673 u112 112),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3422,Z6823,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3735,(R Z7077 u16 16),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1100,(R Z4710 u120 120),Z1100,Z1100⟩,⟨Z1972,(R (R Z5123 u96 96) u120 120),Z1972,Z1972⟩,⟨(R u117 Z2751 117),(R Z5838 u112 112),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z277,(R (R Z3973 u78 78) u79 79),(R Z7425 u16 16),Z277⟩,⟨Z1202,(R Z4796 u78 78),Z1202,Z1202⟩,⟨(R u106 Z2169 106),Z5259,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z3001 57),Z6222,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4154,Z7518,(R u4 Z554 4)⟩,⟨Z1511,(R (R Z4899 u78 78) u120 120),Z1511,Z1511⟩,⟨Z2350,(R (R Z5590 u96 96) u109 109),Z2350,Z2350⟩,⟨Z3243,(R Z6650 u64 64),Z3243,Z3243⟩⟩,⟨⟨Z897,(R Z4498 u120 120),(R Z7790 u64 64),Z897⟩,⟨Z1813,(R Z5007 u79 79),Z1813,Z1813⟩,⟨Z2599,(R Z5691 u112 112),Z2599,Z2599⟩,⟨Z3493,(R Z6873 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3776,Z7146,(R u4 Z146 4)⟩,⟨Z1120,(R (R (R Z4738 u78 78) u79 79) u96 96),Z1120,Z1120⟩,⟨Z2007,(R Z5144 u120 120),Z2007,Z2007⟩,⟨(R u117 Z2787 117),Z5856,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z334,(R (R Z4018 u78 78) u109 109),(R Z7447 u16 16),Z334⟩,⟨Z1308,(R (R Z4841 u78 78) u109 109),Z1308,Z1308⟩,⟨Z2210,(R Z5297 u112 112),Z2210,Z2210⟩,⟨Z3066,(R (R Z6346 u16 16) u64 64),Z3066,Z3066⟩⟩,⟨⟨Z603,Z4211,(R Z7587 u64 64),Z603⟩,⟨Z1561,(R Z4918 u79 79),Z1561,Z1561⟩,⟨Z2403,(R (R Z5627 u96 96) u109 109),Z2403,Z2403⟩,⟨(R (R Z3313 u96 96) u112 112),Z6702,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R u91 Z952 91),Z4552,Z7827,(R u91 Z952 91)⟩,⟨(R u68 Z1851 68),(R (R Z5033 u79 79) u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2645,Z5724,Z2645,Z2645⟩,⟨Z3543,(R Z6937 u16 16),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3826,Z7212,(R u68 Z170 68)⟩,⟨Z1146,(R Z4757 u78 78),Z1146,Z1146⟩,⟨Z2030,(R Z5177 u112 112),Z2030,Z2030⟩,⟨(R u117 Z2845 117),Z5974,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4048 u78 78),(R Z7466 u16 16),(R u68 Z379 68)⟩,⟨(R u91 Z1384 91),(R Z4858 u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2233,(R Z5356 u112 112),Z2233,Z2233⟩,⟨Z3097,Z6425,Z3097,Z3097⟩⟩,⟨⟨Z716,Z4278,Z7650,Z716⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z4941 u79 79),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2419,(R Z5644 u96 96),Z2419,Z2419⟩,⟨Z3357,(R Z6785 u16 16),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z4634 u109 109) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1907 117),(R Z5050 u79 79),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2677,(R Z5749 u120 120),Z2677,Z2677⟩,⟨Z3619,Z6976,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3639,Z6986,(R u1 Z9 1)⟩,⟨(R u68 Z1008 68),(R Z4646 u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1931,(R Z5055 u79 79),Z1931,Z1931⟩,⟨Z2692,(R Z5797 u112 112),Z2692,Z2692⟩⟩,⟨⟨Z175,Z3831,Z7279,Z175⟩,⟨Z1161,(R Z4763 u78 78),Z1161,Z1161⟩,⟨Z2044,Z5182,Z2044,Z2044⟩,⟨Z2878,Z6006,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z415 65),(R Z4058 u79 79),(R Z7472 u16 16),(R u65 Z415 65)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R (R Z4872 u78 78) u120 120),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2238,(R Z5369 u120 120),Z2238,Z2238⟩,⟨(R Z3102 u122 122),Z6453,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨Z721,Z4302,Z7657,Z721⟩,⟨(R u65 Z1698 65),(R Z4949 u79 79),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z5651 u96 96),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3376,(R Z6791 u16 16),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3689,(R Z7035 u64 64),(R u65 Z27 65)⟩,⟨(R u117 (R u93 Z1067 93) 117),Z4683,(R u117 (R u93 Z1067 93) 117),(R u117 (R u93 Z1067 93) 117)⟩,⟨Z1961,(R Z5081 u112 112),Z1961,Z1961⟩,⟨(R u53 Z2735 53),(R (R Z5821 u109 109) u112 112),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z249,Z3877,(R Z7399 u16 16),Z249⟩,⟨Z1181,(R Z4782 u78 78),Z1181,Z1181⟩,⟨(R u57 Z2100 57),(R (R Z5239 u96 96) u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2937 121),Z6162,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z493,(R Z4116 u79 79),(R (R Z7488 u16 16) u64 64),Z493⟩,⟨(R Z1446 u96 96),(R (R Z4888 u78 78) u112 112),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u106 Z2282 106),Z5407,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R Z3205 u122 122) u125 125),Z6554,(R (R Z3205 u122 122) u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4465 u96 96),(R Z7687 u64 64),(R u1 Z814 1)⟩,⟨Z1770,(R (R Z4994 u79 79) u109 109),Z1770,Z1770⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5678,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3446,Z6833,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z88,Z3743,Z7087,Z88⟩,⟨Z1105,(R Z4717 u120 120),Z1105,Z1105⟩,⟨Z1977,Z5129,Z1977,Z1977⟩,⟨(R u53 Z2756 53),(R (R Z5843 u112 112) u120 120),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z301,(R Z3979 u78 78),(R Z7432 u16 16),Z301⟩,⟨(R Z1229 u96 96),(R (R Z4829 u78 78) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 Z2180 106),Z5265,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z3026 121),(R Z6302 u16 16),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4175 u120 120),Z7540,(R u68 Z574 68)⟩,⟨Z1516,(R Z4904 u79 79),Z1516,Z1516⟩,⟨Z2358,(R Z5597 u96 96),Z2358,Z2358⟩,⟨Z3254,Z6666,Z3254,Z3254⟩⟩,⟨⟨Z913,(R Z4524 u109 109),Z7803,Z913⟩,⟨(R u4 Z1822 4),(R (R Z5021 u79 79) u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2610 u122 122),(R Z5698 u120 120),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3503,Z6895,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3786,(R Z7172 u64 64),(R u4 Z158 4)⟩,⟨Z1126,(R (R (R Z4744 u78 78) u79 79) u112 112),Z1126,Z1126⟩,⟨Z2012,(R Z5161 u120 120),Z2012,Z2012⟩,⟨(R u53 Z2808 53),Z5861,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4028 u78 78),(R (R Z7452 u16 16) u64 64),(R u4 Z347 4)⟩,⟨Z1328,(R Z4846 u78 78),Z1328,Z1328⟩,⟨Z2219,(R Z5308 u120 120),Z2219,Z2219⟩,⟨(R Z3075 u64 64),Z6366,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z658,(R Z4228 u112 112),Z7620,Z658⟩,⟨(R u93 (R u91 Z1592 91) 93),(R Z4926 u79 79),(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨Z2408,(R (R Z5632 u96 96) u112 112),Z2408,Z2408⟩,⟨Z3323,(R Z6733 u16 16),Z3323,Z3323⟩⟩,⟨⟨Z966,Z4602,Z7835,Z966⟩,⟨(R u68 Z1860 68),(R (R (R Z5038 u79 79) u112 112) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2659,(R Z5733 u112 112),Z2659,Z2659⟩,⟨Z3570,(R (R Z6945 u16 16) u64 64),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3647,Z7006,(R u1 Z14 1)⟩,⟨(R u68 Z1015 68),(R Z4656 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1942,Z5061,Z1942,Z1942⟩,⟨Z2707,Z5802,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z202 65),Z3859,(R Z7292 u64 64),(R u65 Z202 65)⟩,⟨Z1165,(R Z4767 u78 78),Z1165,Z1165⟩,⟨Z2052,(R Z5188 u120 120),Z2052,Z2052⟩,⟨(R Z2883 u64 64),(R Z6026 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4074 u79 79),(R Z7476 u16 16),(R u65 Z428 65)⟩,⟨Z1405,(R (R (R Z4876 u78 78) u109 109) u112 112),Z1405,Z1405⟩,⟨Z2242,(R Z5386 u120 120),Z2242,Z2242⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6469,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z725,(R Z4422 u96 96),Z7663,Z725⟩,⟨Z1712,(R (R Z4980 u79 79) u96 96),Z1712,Z1712⟩,⟨(R (R Z2452 u79 79) u112 112),(R Z5656 u112 112),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3385,Z6800,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,(R Z7068 u16 16),(R u65 Z31 65)⟩,⟨Z1084,(R Z4693 u120 120),Z1084,Z1084⟩,⟨Z1965,Z5087,Z1965,Z1965⟩,⟨(R u117 Z2740 117),(R Z5826 u109 109),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z254,Z3881,(R (R Z7410 u16 16) u64 64),Z254⟩,⟨Z1189,(R Z4788 u78 78),Z1189,Z1189⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5244 u96 96),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2948 57),Z6182,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z515,Z4124,Z7504,Z515⟩,⟨(R u93 Z1487 93),(R Z4892 u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2304,(R Z5412 u120 120),Z2304,Z2304⟩,⟨Z3211,Z6614,Z3211,Z3211⟩⟩,⟨⟨Z864,Z4472,(R Z7731 u64 64),Z864⟩,⟨Z1789,(R Z4999 u79 79),Z1789,Z1789⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5683 u109 109) u120 120),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3458,(R Z6847 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3758,(R Z7106 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1113,Z4722,Z1113,Z1113⟩,⟨Z1995,Z5133,Z1995,Z1995⟩,⟨(R u53 Z2760 53),(R (R Z5848 u112 112) u120 120),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z311,(R Z3986 u78 78),(R Z7438 u16 16),Z311⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z4833 u78 78) u96 96),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R (R u106 Z2187 106) u122 122),(R (R Z5285 u109 109) u112 112),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u121 Z3036 121),(R Z6318 u16 16),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4186,Z7561,(R u68 Z583 68)⟩,⟨Z1520,(R Z4910 u79 79),Z1520,Z1520⟩,⟨Z2368,(R Z5607 u96 96),Z2368,Z2368⟩,⟨(R Z3259 u125 125),Z6674,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z917,Z4536,Z7810,Z917⟩,⟨(R u4 Z1831 4),(R (R Z5025 u79 79) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2632,(R Z5704 u120 120),Z2632,Z2632⟩,⟨Z3528,Z6914,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3799,(R Z7193 u16 16),(R u68 Z163 68)⟩,⟨Z1130,(R (R Z4748 u78 78) u79 79),Z1130,Z1130⟩,⟨Z2023,(R (R Z5168 u109 109) u120 120),Z2023,Z2023⟩,⟨(R u53 Z2818 53),Z5866,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4036 u78 78) u120 120),(R Z7458 u16 16),(R u68 Z366 68)⟩,⟨(R (R Z1338 u89 89) u122 122),(R (R Z4851 u78 78) u109 109),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨Z2223,(R Z5346 u96 96),Z2223,Z2223⟩,⟨Z3084,Z6382,Z3084,Z3084⟩⟩,⟨⟨Z662,(R Z4240 u120 120),Z7639,Z662⟩,⟨Z1608,(R Z4932 u79 79),Z1608,Z1608⟩,⟨Z2412,(R (R Z5636 u96 96) u112 112),Z2412,Z2412⟩,⟨Z3337,(R Z6749 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z978 4),Z4618,(R Z7841 u64 64),(R u4 Z978 4)⟩,⟨Z1871,(R Z5042 u79 79),Z1871,Z1871⟩,⟨Z2665,(R Z5737 u112 112),Z2665,Z2665⟩,⟨Z3587,(R Z6958 u64 64),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3672,Z7013,(R u1 Z18 1)⟩,⟨(R u53 Z1033 53),(R Z4664 u112 112),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1948,(R Z5066 u112 112),Z1948,Z1948⟩,⟨Z2716,Z5809,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z212 65),Z3863,(R Z7299 u16 16),(R u65 Z212 65)⟩,⟨Z1173,(R Z4773 u78 78),Z1173,Z1173⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5200 u109 109),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 Z2916 57),Z6090,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z461,(R (R Z4092 u79 79) u109 109),(R Z7480 u16 16),Z461⟩,⟨(R Z1419 u27 27),(R (R Z4880 u78 78) u109 109),(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨Z2259,(R Z5394 u109 109),Z2259,Z2259⟩,⟨(R Z3180 u64 64),Z6478,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z730 u16 16),(R (R Z4441 u96 96) u112 112),Z7673,(R Z730 u16 16)⟩,⟨(R Z1738 u42 42),(R (R Z4985 u79 79) u96 96),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2459,Z5661,Z2459,Z2459⟩,⟨Z3415,Z6819,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3729,(R Z7073 u16 16),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1093,Z4704,Z1093,Z1093⟩,⟨Z1969,(R (R Z5119 u96 96) u109 109),Z1969,Z1969⟩,⟨(R u117 Z2745 117),(R (R Z5833 u109 109) u120 120),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z270,Z3885,(R (R Z7422 u16 16) u64 64),Z270⟩,⟨Z1197,(R Z4793 u78 78),Z1197,Z1197⟩,⟨(R u106 Z2164 106),Z5249,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2955 57),Z6210,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4142,Z7510,(R Z541 u79 79)⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),(R Z4896 u78 78),(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩,⟨Z2320,Z5416,Z2320,Z2320⟩,⟨(R Z3234 u64 64),Z6638,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z888,(R Z4486 u112 112),Z7784,Z888⟩,⟨Z1803,(R (R Z5004 u79 79) u109 109),Z1803,Z1803⟩,⟨Z2581,(R Z5688 u112 112),Z2581,Z2581⟩,⟨Z3488,(R Z6862 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3762,(R Z7117 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1117,(R (R Z4733 u78 78) u79 79),Z1117,Z1117⟩,⟨Z2003,Z5137,Z2003,Z2003⟩,⟨(R u117 Z2784 117),(R Z5852 u112 112),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z330,(R Z4004 u78 78),(R Z7442 u16 16),Z330⟩,⟨Z1300,(R (R Z4837 u78 78) u96 96),Z1300,Z1300⟩,⟨Z2196,(R (R Z5294 u112 112) u120 120),Z2196,Z2196⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6334 u16 16),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4206,Z7576,(R u68 Z590 68)⟩,⟨Z1544,(R Z4915 u79 79),Z1544,Z1544⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z5624 u96 96),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3291,Z6690,Z3291,Z3291⟩⟩,⟨⟨(R Z941 u27 27),Z4544,Z7820,(R Z941 u27 27)⟩,⟨(R u4 Z1837 4),(R (R Z5030 u79 79) u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2636,Z5720,Z2636,Z2636⟩,⟨Z3534,(R Z6934 u16 16),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3806,(R Z7200 u16 16),(R u68 Z167 68)⟩,⟨Z1135,(R Z4752 u78 78),Z1135,Z1135⟩,⟨Z2027,(R (R Z5174 u112 112) u120 120),Z2027,Z2027⟩,⟨(R u53 Z2822 53),(R Z5871 u120 120),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4040 u78 78),(R Z7462 u16 16),(R u68 Z373 68)⟩,⟨(R u91 Z1374 91),(R (R Z4855 u78 78) u120 120),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2228,(R Z5351 u96 96),Z2228,Z2228⟩,⟨Z3088,Z6402,Z3088,Z3088⟩⟩,⟨⟨Z672,Z4250,Z7644,Z672⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z4936 u79 79),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2416,(R Z5640 u96 96),Z2416,Z2416⟩,⟨Z3352,(R Z6782 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z986 4),(R Z4626 u109 109),(R Z7850 u64 64),(R u4 Z986 4)⟩,⟨(R u53 Z1888 53),(R (R Z5047 u79 79) u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2670,Z5746,Z2670,Z2670⟩,⟨Z3616,Z6968,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3682,Z7028,(R u65 Z23 65)⟩,⟨(R u117 Z1059 117),Z4676,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1952,Z5071,Z1952,Z1952⟩,⟨(R u53 Z2724 53),(R (R Z5817 u109 109) u112 112),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3873,(R Z7305 u16 16),(R u65 Z219 65)⟩,⟨Z1177,(R Z4778 u78 78),Z1177,Z1177⟩,⟨(R (R Z2081 u112 112) u120 120),Z5205,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 Z2921 57),Z6114,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4104 u79 79),(R Z7484 u16 16),(R u106 Z470 106)⟩,⟨(R u91 Z1429 91),(R (R Z4884 u78 78) u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u106 Z2270 106),(R Z5402 u112 112),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3198,(R Z6490 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R Z4456 u96 96) u120 120),(R Z7677 u64 64),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,⟨Z1750,(R (R Z4989 u79 79) u96 96),Z1750,Z1750⟩,⟨(R (R Z2478 u16 16) u64 64),Z5674,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3424,Z6825,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3737,(R Z7078 u16 16),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1101,(R Z4712 u120 120),Z1101,Z1101⟩,⟨Z1973,(R Z5124 u96 96),Z1973,Z1973⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z5839 u112 112) u120 120),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z3975 u78 78) u79 79),(R Z7428 u16 16),(R Z279 u78 78)⟩,⟨Z1203,(R Z4797 u78 78),Z1203,Z1203⟩,⟨(R u106 Z2171 106),(R Z5260 u109 109),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z3002 57),Z6226,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4162 u112 112),Z7520,(R u4 Z555 4)⟩,⟨Z1512,(R (R Z4900 u78 78) u120 120),Z1512,Z1512⟩,⟨Z2351,(R (R Z5591 u96 96) u112 112),Z2351,Z2351⟩,⟨Z3244,Z6654,Z3244,Z3244⟩⟩,⟨⟨Z899,Z4502,Z7791,Z899⟩,⟨Z1814,(R (R Z5008 u79 79) u120 120),Z1814,Z1814⟩,⟨Z2602,(R Z5692 u112 112),Z2602,Z2602⟩,⟨Z3495,(R Z6880 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3778,(R Z7151 u64 64),(R u4 Z147 4)⟩,⟨Z1122,(R (R Z4739 u78 78) u79 79),Z1122,Z1122⟩,⟨Z2008,Z5147,Z2008,Z2008⟩,⟨(R u117 Z2788 117),(R Z5857 u120 120),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4020 u78 78) u109 109),(R Z7448 u16 16),(R u4 Z335 4)⟩,⟨Z1310,(R (R Z4842 u78 78) u112 112),Z1310,Z1310⟩,⟨Z2212,(R Z5303 u120 120),Z2212,Z2212⟩,⟨Z3068,Z6350,Z3068,Z3068⟩⟩,⟨⟨Z612,Z4212,Z7601,Z612⟩,⟨Z1562,(R Z4919 u79 79),Z1562,Z1562⟩,⟨Z2404,(R (R (R Z5628 u96 96) u109 109) u120 120),Z2404,Z2404⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z6705 u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u91 Z954 91),(R Z4590 u109 109),(R Z7829 u64 64),(R u91 Z954 91)⟩,⟨(R u68 Z1853 68),(R (R Z5034 u79 79) u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2646,(R (R Z5725 u109 109) u112 112),Z2646,Z2646⟩,⟨Z3546,(R Z6940 u16 16),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3827,Z7218,(R u68 Z171 68)⟩,⟨Z1151,(R Z4759 u78 78),Z1151,Z1151⟩,⟨Z2032,Z5178,Z2032,Z2032⟩,⟨(R u117 Z2846 117),Z5981,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z387,(R Z4051 u79 79),(R (R Z7467 u16 16) u64 64),Z387⟩,⟨(R u91 Z1386 91),(R (R Z4868 u78 78) u109 109),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2234,(R Z5359 u120 120),Z2234,Z2234⟩,⟨Z3098,Z6426,Z3098,Z3098⟩⟩,⟨⟨Z717,(R Z4286 u112 112),(R Z7651 u64 64),Z717⟩,⟨Z1659,(R Z4943 u79 79),Z1659,Z1659⟩,⟨Z2420,(R Z5646 u96 96),Z2420,Z2420⟩,⟨Z3359,(R Z6787 u16 16),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z4635 u109 109) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1909 117),(R (R Z5051 u79 79) u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2678,(R (R Z5789 u109 109) u112 112),Z2678,Z2678⟩,⟨Z3620,Z6978,Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40964 ok40964)
