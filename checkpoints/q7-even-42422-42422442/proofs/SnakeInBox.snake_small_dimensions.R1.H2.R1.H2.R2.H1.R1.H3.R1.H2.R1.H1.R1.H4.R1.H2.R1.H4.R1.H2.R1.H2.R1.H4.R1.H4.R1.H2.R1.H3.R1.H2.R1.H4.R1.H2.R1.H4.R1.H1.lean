import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s32863 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277077) (lf 1071960076145508412) (lf 57349)) (node (lf 352291) (lf 900825489529700416) (lf 352291) (lf 352291)) (node (lf 4362592313) (lf 1116987273641295912) (lf 4362592313) (lf 4362592313)) (node (lf 1876163) (lf 950360687585460262) (lf 1876163) (lf 1876163))) (node (node (lf 79791760605869320014209030) (lf 3457353) (lf 7010555472807673069606) (lf 79791760605869320014209030)) (node (lf 33538124898341) (lf 837748699420753936) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595131529) (lf 7822257251347178405932) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 846764700003172360) (lf 7449976939) (lf 7449976939))) (node (node (lf 114909770817679) (lf 3187075) (lf 7674728336952530599984) (lf 114909770817679)) (node (lf 16443187349) (lf 9297870665461944008728) (lf 16443187349) (lf 16443187349)) (node (lf 114912858317001) (lf 9297996782744185028662) (lf 114912858317001) (lf 114912858317001)) (node (lf 7852679219) (lf 9003056017858387312648) (lf 7852679219) (lf 7852679219))) (node (node (lf 119309428007049) (lf 1597480) (lf 119309428007049) (lf 119309428007049)) (node (lf 34638576115755) (lf 9150539907251877609496) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885013) (lf 9298086864632337252424) (lf 16711885013) (lf 16711885013)) (node (lf 16980599019) (lf 8560136008302017871892) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1204363) (lf 3260709) (lf 6789149506826970382372) (lf 1204363)) (node (lf 10846928731713944436742) (lf 927851487487967304) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 869299194305118368) (lf 927843783054671912) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7047258149) (lf 950357389721616432) (lf 7047258149) (lf 7047258149))) (node (node (lf 1269899) (lf 3539285) (lf 8560226090190170095654) (lf 1269899)) (node (lf 15906250925) (lf 9297933711458680799248) (lf 15906250925) (lf 15906250925)) (node (lf 13893197963) (lf 8265096202707324796972) (lf 13893197963) (lf 13893197963)) (node (lf 68726792478765) (lf 8707601867903835865096) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7748434236364146507923) (lf 878301992559493136) (lf 7231979464182001549372) (lf 7748434236364146507923)) (node (lf 105015777091763) (lf 7379472332187444281368) (lf 105015777091763) (lf 105015777091763)) (node (lf 8265082710607389065360) (lf 9150593966940080570422) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16980549875) (lf 1062937482520002574) (lf 16980549875) (lf 16980549875))) (node (node (lf 12550627475) (lf 878304193461829676) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026797) (lf 7379472335485979164702) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810635) (lf 9298167936022699835476) (lf 1810635) (lf 1810635)) (node (lf 1139548161054703836) (lf 801732003874881574) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13221568645) (lf 3162419) (lf 9002776810074652622884) (lf 13221568645)) (node (lf 26940786663433) (lf 1135023667417153620) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111478853765) (lf 1135017065582231592) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 1044951124375568440) (lf 15369543845) (lf 15369543845))) (node (node (lf 1417349) (lf 3162467) (lf 7674692304856976687146) (lf 1417349)) (node (lf 11879686289) (lf 8264979093723850162192) (lf 11879686289) (lf 11879686289)) (node (lf 15906611405) (lf 123157785346106) (lf 15906611405) (lf 15906611405)) (node (lf 15906480301) (lf 8560054936911655288840) (lf 15906480301) (lf 15906480301))) (node (node (lf 1745045) (lf 1135014318145765392) (lf 9003074060844199149628) (lf 1745045)) (node (lf 9076653869361651826838) (lf 7379517368183718068248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9002984002601856041108) (lf 7822347331036307374138) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130803) (lf 6936804512115580141582) (lf 16712130803) (lf 16712130803))) (node (node (lf 10551960982613777399830) (lf 13087801408) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 139100906021037) (lf 7084387480700872769566) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101305045) (lf 950360685974847502) (lf 15101305045) (lf 15101305045)) (node (lf 8389402689) (lf 1044928582776586282) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 10134610055) (lf 3350935) (lf 8707709969688055742500) (lf 10134610055)) (node (lf 10994520700901422022666) (lf 7822104113566684741648) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1646665) (lf 105564659515436) (lf 1646665) (lf 1646665)) (node (lf 66527500755017) (lf 720654014831771656) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1187857) (lf 3211631) (lf 7231952435987167510576) (lf 1187857)) (node (lf 8929061901273685835922) (lf 9150503874056812068880) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 936862535504150670) (lf 116561923440716) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16040960177) (lf 8560136001704948105224) (lf 16040960177) (lf 16040960177))) (node (node (lf 13745439023113) (lf 1135014318682636312) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526455) (lf 7600923333064909127704) (lf 12953526455) (lf 12953526455)) (node (lf 1630359) (lf 9298077853035035983936) (lf 1630359) (lf 1630359)) (node (lf 113643491687329514818043960) (lf 765699907515662356) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 106113677910169) (lf 1008913531129298998) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691405495) (lf 9298059819944828796958) (lf 106115691405495) (lf 106115691405495)) (node (lf 123709890896033) (lf 90170691674148) (lf 123709890896033) (lf 123709890896033)) (node (lf 3383707) (lf 882803394237464626) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 155655) (lf 3408153) (lf 1062953976402378814) (lf 155655)) (node (lf 1400995) (lf 918841539252813888) (lf 1400995) (lf 1400995)) (node (lf 4362575921) (lf 13825065000) (lf 4362575921) (lf 4362575921)) (node (lf 1892547) (lf 1098994318696153126) (lf 1892547) (lf 1892547))) (node (node (lf 110511187370117) (lf 3457357) (lf 6936804525309719674918) (lf 110511187370117)) (node (lf 59926672416805) (lf 927820693310341136) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668906121) (lf 7527172396562072010796) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 1044923083607834632) (lf 16040960235) (lf 16040960235))) (node (node (lf 11879587985) (lf 3383707) (lf 7231970451485188653106) (lf 11879587985)) (node (lf 16443023509) (lf 837753097467265048) (lf 16443023509) (lf 16443023509)) (node (lf 15101206735) (lf 7822284278442500816950) (lf 15101206735) (lf 15101206735)) (node (lf 16577880243) (lf 6493920524759159963662) (lf 16577880243) (lf 16577880243))) (node (node (lf 7969822186296669536392) (lf 105564055535656) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015911276699) (lf 9298275989428408090648) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272217) (lf 9298167929425630068808) (lf 15101272217) (lf 15101272217)) (node (lf 2056379) (lf 801730904363253796) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1597587) (lf 3211559) (lf 8560036937906308562980) (lf 1597587)) (node (lf 10847144912192639614982) (lf 1135017068199903304) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1614019) (lf 900825483422728232) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 1062965522348212272) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624270987) (lf 3473751) (lf 7010555475006696325162) (lf 13624270987)) (node (lf 1450033) (lf 109960827043856) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114947140) (lf 9298167914032467279916) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429788191944845590572) (lf 6789149491433807593480) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10182981044251920580612) (lf 878307490117713936) (lf 9002866895261339729980) (lf 10182981044251920580612)) (node (lf 105015777091735) (lf 8264916047727113371672) (lf 105015777091735) (lf 105015777091735)) (node (lf 1990867) (lf 7527136375461634375738) (lf 1990867) (lf 1990867)) (node (lf 16980582645) (lf 8707601871202370748430) (lf 16980582645) (lf 16980582645))) (node (node (lf 1269909) (lf 918841537910636588) (lf 1269909) (lf 1269909)) (node (lf 1423172670715281452) (lf 8264916051025648255006) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 2056403) (lf 950352988990685192) (lf 2056403) (lf 2056403)) (node (lf 9335178535360133824700) (lf 936839992696242214) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11074183301) (lf 3326259) (lf 7674638258362913259556) (lf 11074183301)) (node (lf 57727112241161) (lf 1135030264486920288) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412634141899923931268) (lf 1135019264605519912) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986815079) (lf 950373883201585212) (lf 7986815079) (lf 7986815079))) (node (node (lf 1171471) (lf 3211625) (lf 9002857878166480322602) (lf 1171471)) (node (lf 32439284424723) (lf 7527136352371890192400) (lf 32439284424723) (lf 32439284424723)) (node (lf 44535523106831) (lf 112163071557696) (lf 44535523106831) (lf 44535523106831)) (node (lf 1648378493627318350) (lf 7674638242969750470664) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 3691241495) (lf 878296495538143256) (lf 8707800055974254477374) (lf 3691241495)) (node (lf 35737953558553) (lf 9150404799263056248856) (lf 35737953558553) (lf 35737953558553)) (node (lf 680007) (lf 9298113878533520130106) (lf 680007) (lf 680007)) (node (lf 2023667) (lf 7674692289463813898254) (lf 2023667) (lf 2023667))) (node (node (lf 105014166282391) (lf 13825761358) (lf 105014166282391) (lf 105014166282391)) (node (lf 16980123837) (lf 8264979101420431556638) (lf 16980123837) (lf 16980123837)) (node (lf 14832804045) (lf 1098994317085540366) (lf 14832804045) (lf 14832804045)) (node (lf 3162371) (lf 828759099197292592) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7305658333200028598407) (lf 3473729) (lf 8560145024297365651492) (lf 7305658333200028598407)) (node (lf 10994736881380117200906) (lf 711647908646338576) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 57729796874249) (lf 116559775957036) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282128667113555558440) (lf 7674485120582419595272) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 44533509398537) (lf 3482023) (lf 9002839867066505691184) (lf 44533509398537)) (node (lf 16443187379) (lf 9298086833846011674640) (lf 16443187379) (lf 16443187379)) (node (lf 1712209) (lf 123159127523406) (lf 1712209) (lf 1712209)) (node (lf 15906709713) (lf 7231979435594699227144) (lf 15906709713) (lf 15906709713))) (node (node (lf 10330573028832560988180) (lf 13087522846) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 136901614297241) (lf 7527172385566955733016) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510288981) (lf 9298086860234290741312) (lf 6510288981) (lf 6510288981)) (node (lf 136905641107641) (lf 846764700808478740) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10805780625) (lf 864793393975787578) (lf 10805780625) (lf 10805780625)) (node (lf 12953575607) (lf 9298086841542593069086) (lf 12953575607) (lf 12953575607)) (node (lf 123709823844512) (lf 116010826072120) (lf 123709823844512) (lf 123709823844512)) (node (lf 3260681) (lf 846777895753318456) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138821) (lf 3408159) (lf 1098986071956291652) (lf 1138821)) (node (lf 10773348923201055662114) (lf 954870336271843392) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 106115691421873) (lf 16912449576) (lf 106115691421873) (lf 106115691421873)) (node (lf 1925283) (lf 950362886877184042) (lf 1925283) (lf 1925283))) (node (node (lf 900799099506311300) (lf 3440975) (lf 7231970444888118886438) (lf 900799099506311300)) (node (lf 11879686315) (lf 1134986279256391696) (lf 11879686315) (lf 11879686315)) (node (lf 8560262138234951729288) (lf 9150485875051465343020) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846282987) (lf 6125057697579801018376) (lf 16846282987) (lf 16846282987))) (node (node (lf 114909770817673) (lf 878285499884830736) (lf 8560136028093227171896) (lf 114909770817673)) (node (lf 1098981675118133396) (lf 927825091356852248) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 14027432137) (lf 8265042165009354391606) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867093) (lf 792721504877281294) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3959676955) (lf 116561319460904) (lf 3959676955) (lf 3959676955)) (node (lf 102816351084699) (lf 900806791724859422) (lf 102816351084699) (lf 102816351084699)) (node (lf 9150593986187708924056) (lf 9298086866831360507980) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 8389566573) (lf 882795697656070180) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 2483101701) (lf 3162411) (lf 6789167521225479897124) (lf 2483101701)) (node (lf 126455045701766) (lf 1117004870861127756) (lf 126455045701766) (lf 126455045701766)) (node (lf 46734412161093) (lf 1008911876090232872) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 950367285460631602) (lf 16443580645) (lf 16443580645))) (node (node (lf 11611021451) (lf 3440987) (lf 8707655929791062081578) (lf 11611021451)) (node (lf 35737416572945) (lf 136349106503696) (lf 35737416572945) (lf 35737416572945)) (node (lf 14027432139) (lf 113261912113206) (lf 14027432139) (lf 14027432139)) (node (lf 16980484331) (lf 8560036922513145774088) (lf 16980484331) (lf 16980484331))) (node (node (lf 1220755) (lf 927831143100301328) (lf 8781532987974186729532) (lf 1220755)) (node (lf 105015642841255) (lf 102264782405656) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135043605) (lf 9298023806540972556346) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461525) (lf 7010528438015769264142) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1810593) (lf 1008900885470511148) (lf 1810593) (lf 1810593)) (node (lf 1423205656265465900) (lf 109961766567966) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 2056347) (lf 936823494854443016) (lf 2056347) (lf 2056347)) (node (lf 16577847487) (lf 1098969579281874982) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 1006706695) (lf 3211577) (lf 7674674287159932289060) (lf 1006706695)) (node (lf 31338833158153) (lf 6346364587667236257808) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302198343) (lf 1135020364117164072) (lf 5302198343) (lf 5302198343)) (node (lf 16577798375) (lf 1098994320172548156) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961593089371192508422) (lf 3342697) (lf 8707718980185845383210) (lf 9961593089371192508422)) (node (lf 11289920813158002606098) (lf 9298023783451228373008) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 100948774286038799349235726) (lf 136352327729216) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943823) (lf 7674647250169005228040) (lf 16040943823) (lf 16040943823))) (node (node (lf 12282175639) (lf 864780748853870616) (lf 12282175639) (lf 12282175639)) (node (lf 66524279136281) (lf 7527109335172172431384) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777875) (lf 7527172407557188288576) (lf 1777875) (lf 1777875)) (node (lf 2039929) (lf 9002857862773317533710) (lf 2039929) (lf 2039929))) (node (node (lf 855771900802187406) (lf 16644333688) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1548461) (lf 7527136360068471586846) (lf 1548461) (lf 1548461)) (node (lf 1810637) (lf 950357387842568212) (lf 1810637) (lf 1810637)) (node (lf 3252619) (lf 936845490254381104) (lf 3252619) (lf 3252619)))) (node (node (node (lf 22541666230281) (lf 3195205) (lf 8707908128071660404772) (lf 22541666230281)) (node (lf 1053944578930204834) (lf 7084261372214724771856) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 99135754527527676485861384) (lf 7084369473998944649260) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257865) (lf 6936642379230459625480) (lf 15638257865) (lf 15638257865))) (node (node (lf 1225023082331250696) (lf 3277173) (lf 8560136023695180660784) (lf 1225023082331250696)) (node (lf 12013838485) (lf 9298275985030361579536) (lf 12013838485) (lf 12013838485)) (node (lf 53331750412361) (lf 138552693194836) (lf 53331750412361) (lf 53331750412361)) (node (lf 130857723298000) (lf 8560172030501967134728) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 84122774184073) (lf 878307491057238046) (lf 84122774184073) (lf 84122774184073)) (node (lf 136902151184537) (lf 9150485864056349065240) (lf 136902151184537) (lf 136902151184537)) (node (lf 6510288969) (lf 9150593972437638709312) (lf 6510288969) (lf 6510288969)) (node (lf 1121531563521802424) (lf 1062937482922655764) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 15100813457) (lf 918841538850160698) (lf 15100813457) (lf 15100813457)) (node (lf 12819325087) (lf 9150593953745941037086) (lf 12819325087) (lf 12819325087)) (node (lf 876645) (lf 129756533358700) (lf 876645) (lf 876645)) (node (lf 3326223) (lf 1044936279357980728) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1138823) (lf 3522847) (lf 1071986464424575084) (lf 1138823)) (node (lf 11611185285) (lf 1135012670153392192) (lf 11611185285) (lf 11611185285)) (node (lf 106115557171377) (lf 1116992771199516712) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876069) (lf 1044951123436044330) (lf 1876069) (lf 1876069))) (node (node (lf 1138699) (lf 3375445) (lf 8781496947082539794470) (lf 1138699)) (node (lf 15906218155) (lf 7379472327789397770256) (lf 15906218155) (lf 15906218155)) (node (lf 5302231115) (lf 8265060173910305767468) (lf 5302231115) (lf 5302231115)) (node (lf 15772246187) (lf 6936714436824497684488) (lf 15772246187) (lf 15772246187))) (node (node (lf 10134659219) (lf 878296495001272336) (lf 7674728341350577111096) (lf 10134659219)) (node (lf 34638441930791) (lf 1134990677302902808) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101206729) (lf 8265069186607118663734) (lf 15101206729) (lf 15101206729)) (node (lf 13724936103172250566740) (lf 855771899660582926) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1269899) (lf 138549404860456) (lf 1269899) (lf 1269899)) (node (lf 9224227824150620029082) (lf 1116979577059868702) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 680011) (lf 9150539936938691559502) (lf 680011) (lf 680011)) (node (lf 68727329366077) (lf 1071946882005975076) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4630814725) (lf 3326251) (lf 7674611236765148987428) (lf 4630814725)) (node (lf 31338833174565) (lf 1135020368882270286) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115943859833552900) (lf 927851479636181032) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 1098994319501459506) (lf 15906676933) (lf 15906676933))) (node (node (lf 11611021445) (lf 3440993) (lf 8707691958588081111082) (lf 11611021445)) (node (lf 1369129474381414416) (lf 7084387473004291375120) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14027432133) (lf 138550679928886) (lf 14027432133) (lf 14027432133)) (node (lf 15906676941) (lf 6789167505832317108232) (lf 15906676941) (lf 15906676941))) (node (node (lf 14295441557) (lf 1116971880478433296) (lf 8707908141265799938108) (lf 14295441557)) (node (lf 7010591510958326464662) (lf 123155503644696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 9150485882748046737466) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618513108) (lf 6936768483318561112078) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 990895282853200020) (lf 13087719478) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 139101174472891) (lf 136350046027806) (lf 139101174472891) (lf 139101174472891)) (node (lf 8389402717) (lf 1098994316682887176) (lf 8389402717) (lf 8389402717)) (node (lf 16510730430) (lf 846770199171924010) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 9597689991) (lf 3195197) (lf 7010609514903689986084) (lf 9597689991)) (node (lf 57728186064937) (lf 7084234350616960499728) (lf 57728186064937) (lf 57728186064937)) (node (lf 15503843527) (lf 1135030259721961512) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 1098994321514725456) (lf 16577781927) (lf 16577781927))) (node (node (lf 7600770206283894702214) (lf 3260781) (lf 8781713122063677227050) (lf 7600770206283894702214)) (node (lf 12282388627) (lf 8265042144118633463824) (lf 12282388627) (lf 12282388627)) (node (lf 114912858267791) (lf 123158724870216) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943823) (lf 8707691939896383438856) (lf 16040943823) (lf 16040943823))) (node (node (lf 12282224791) (lf 1008895936929988632) (lf 12282224791) (lf 12282224791)) (node (lf 66524279021593) (lf 9150422813661565763608) (lf 66524279021593) (lf 66524279021593)) (node (lf 1728711) (lf 9298059838636526469184) (lf 1728711) (lf 1728711)) (node (lf 8121131113) (lf 8560226076996030562318) (lf 8121131113) (lf 8121131113))) (node (node (lf 10805829777) (lf 837769597188259894) (lf 10805829777) (lf 10805829777)) (node (lf 35738356244535) (lf 9298023791147809767454) (lf 35738356244535) (lf 35738356244535)) (node (lf 778271) (lf 1062965520469164052) (lf 778271) (lf 778271)) (node (lf 3326211) (lf 1098975076840013872) (lf 3326211) (lf 3326211)))) (node (node (node (lf 79790579942186610048679940) (lf 3342661) (lf 6494019617145101828134) (lf 79790579942186610048679940)) (node (lf 1417261) (lf 8264852992934283558928) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 9150404810258172526636) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899593) (lf 765699906710355976) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14026940559) (lf 3375481) (lf 7231979457584931782704) (lf 14026940559)) (node (lf 12685090965) (lf 7379409281792660979736) (lf 12685090965) (lf 12685090965)) (node (lf 44535388905489) (lf 7084387493895012302902) (lf 44535388905489) (lf 44535388905489)) (node (lf 130857454665904) (lf 8781587002582412951560) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 101715094446217) (lf 1008913529518686238) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638710399019) (lf 9298077831044803428376) (lf 34638710399019) (lf 34638710399019)) (node (lf 5973286937) (lf 9150503904843137646664) (lf 5973286937) (lf 5973286937)) (node (lf 2056315) (lf 6936723450620822208532) (lf 2056315) (lf 2056315))) (node (node (lf 123708011454609) (lf 1116994973108994106) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738356260921) (lf 819749693805658152) (lf 35738356260921) (lf 35738356260921)) (node (lf 106994141370981130044981282) (lf 950362886474530852) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522833) (lf 882808891795603516) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 90117) (lf 3293461) (lf 1098981673909780540) (lf 90117)) (node (lf 417827) (lf 900825483422752832) (lf 417827) (lf 417827)) (node (lf 4362592305) (lf 12885426216) (lf 4362592305) (lf 4362592305)) (node (lf 1876131) (lf 950362886608748582) (lf 1876131) (lf 1876131))) (node (node (lf 79791760605869320014209028) (lf 3375437) (lf 7674638259462424887334) (lf 79791760605869320014209028)) (node (lf 59926403964965) (lf 864770297587630096) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668971721) (lf 8264979109117012951084) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315742763) (lf 855771899257929736) (lf 7315742763) (lf 7315742763))) (node (node (lf 10805715081) (lf 3219847) (lf 8560226095687728234544) (lf 10805715081)) (node (lf 12684927125) (lf 774702701744554008) (lf 12684927125) (lf 12684927125)) (node (lf 123709085573325) (lf 7379562420672666271798) (lf 123709085573325) (lf 123709085573325)) (node (lf 16846332147) (lf 9003074032256896827400) (lf 16846332147) (lf 16846332147))) (node (node (lf 6789122479188201341064) (lf 100066497314856) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105016045559987) (lf 9298113859841822457880) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564368537) (lf 9150539933640156676168) (lf 14564368537) (lf 14564368537)) (node (lf 16980598971) (lf 747687708834709540) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1335435) (lf 3309861) (lf 6936723459416915230756) (lf 1335435)) (node (lf 10847144912192706764834) (lf 954873085252239432) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 869299194305052832) (lf 1008908577555300392) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7852630117) (lf 950360688256548912) (lf 7852630117) (lf 7852630117))) (node (node (lf 1400971) (lf 3359063) (lf 8781695105466144456742) (lf 1400971)) (node (lf 12684992677) (lf 100065222246416) (lf 12684992677) (lf 12684992677)) (node (lf 8634004080183119200394) (lf 9150539918246993887276) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 59930162339885) (lf 8781388844198808289288) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1220629) (lf 837759150552727568) (lf 7674701321951836094524) (lf 1220629)) (node (lf 101717107957927) (lf 7527046284777389129752) (lf 101717107957927) (lf 101717107957927)) (node (lf 696403) (lf 9298167919530025418806) (lf 696403) (lf 696403)) (node (lf 16443662549) (lf 1098966279539032078) (lf 16443662549) (lf 16443662549))) (node (node (lf 12550627467) (lf 900814494413422636) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311931) (lf 7527046288075924013086) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056413) (lf 9298276022413756923988) (lf 2056413) (lf 2056413)) (node (lf 1139548161054703804) (lf 828753601639153702) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1220741) (lf 3195187) (lf 6789194542823244169252) (lf 1220741)) (node (lf 57727649128487) (lf 1117015863829921888) (lf 57727649128487) (lf 57727649128487)) (node (lf 125908377247941) (lf 927853678659469352) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041038983332) (lf 1062965522885083192) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1679493) (lf 3228003) (lf 8560136020396645777450) (lf 1679493)) (node (lf 12953460881) (lf 9150422809263519252496) (lf 12953460881) (lf 12953460881)) (node (lf 8707854109071898132676) (lf 136351925076026) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298226494919463764140) (lf 8707628889501600137224) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1237015) (lf 878288798956634136) (lf 7674728344649111994430) (lf 1237015)) (node (lf 9076653868811560468630) (lf 7527091320773662916632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 9150512904345811009594) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2040055) (lf 7010591488410552565774) (lf 2040055) (lf 2040055))) (node (node (lf 10551960982613777399822) (lf 13423370312) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980091067) (lf 7379535385880762466334) (lf 16980091067) (lf 16980091067)) (node (lf 15101305037) (lf 950362884998135822) (lf 15101305037) (lf 15101305037)) (node (lf 8120967233) (lf 1062942981286101034) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 11208351879) (lf 3375425) (lf 8781496945983028166692) (lf 11208351879)) (node (lf 10994736881380184383522) (lf 8264825971336519286800) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 57729796874309) (lf 109962706092076) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500509225) (lf 6124958618387998687240) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 26939175854089) (lf 3244399) (lf 7674674293757002055728) (lf 26939175854089)) (node (lf 12685090995) (lf 9298077826646756917264) (lf 12685090995) (lf 12685090995)) (node (lf 1071971074416656526) (lf 123158993305676) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16040927441) (lf 8707709954294892953608) (lf 16040927441) (lf 16040927441))) (node (node (lf 31337759285257) (lf 107212987236382) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639129) (lf 7822284261949826400280) (lf 12416639129) (lf 12416639129)) (node (lf 2023575) (lf 7822347334334842257472) (lf 2023575) (lf 2023575)) (node (lf 136905775456441) (lf 792721505279934484) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 123705863954585) (lf 1116999922186387510) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691405471) (lf 9150503881753393463326) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709622460577) (lf 116009618112550) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178761) (lf 1044932980823097394) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 155659) (lf 3424537) (lf 936856485370658884) (lf 155659)) (node (lf 1466531) (lf 927847087293972544) (lf 1466531) (lf 1466531)) (node (lf 4362543153) (lf 14227767336) (lf 4362543153) (lf 4362543153)) (node (lf 1892515) (lf 950356289807319082) (lf 1892515) (lf 1892515))) (node (node (lf 110511187435657) (lf 3490125) (lf 7674674288259443916838) (lf 110511187435657)) (node (lf 59927477755949) (lf 954842291477217296) (lf 59927477755949) (lf 59927477755949)) (node (lf 8560262142083443769540) (lf 7600959372857044434988) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846266603) (lf 1062937482117349384) (lf 16846266603) (lf 16846266603))) (node (node (lf 14027071633) (lf 3211649) (lf 8560136024794692288562) (lf 14027071633)) (node (lf 846777896962130068) (lf 864774695634141208) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 123709085573265) (lf 9150449851752004452406) (lf 123709085573265) (lf 123709085573265)) (node (lf 16846315699) (lf 6936642382528994508814) (lf 16846315699) (lf 16846315699))) (node (node (lf 7969822190145161576584) (lf 109962102112296) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138001528610995) (lf 774706000279437342) (lf 138001528610995) (lf 138001528610995)) (node (lf 16711885001) (lf 9298276015816687157320) (lf 16711885001) (lf 16711885001)) (node (lf 16846315707) (lf 828752502127525924) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 7158066364012550996100) (lf 3227943) (lf 8707610890496253411364) (lf 7158066364012550996100)) (node (lf 127005875298439) (lf 1135017070347386952) (lf 127005875298439) (lf 127005875298439)) (node (lf 1630403) (lf 918839882200645672) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 1098994319367241776) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476885643) (lf 3539287) (lf 7231916403891613597738) (lf 11476885643)) (node (lf 35737416605737) (lf 112159850332176) (lf 35737416605737) (lf 35737416605737)) (node (lf 12249052440094493458500) (lf 9298276000423524368428) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 13429720636300764741676) (lf 6936723444023752441864) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1243039678052057092) (lf 900827137522073616) (lf 7674728343549600366652) (lf 1243039678052057092)) (node (lf 135802505339063) (lf 9150359763266782461976) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728659) (lf 7600923351756606799930) (lf 1728659) (lf 1728659)) (node (lf 136905641205973) (lf 6936723447322287325198) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1548443) (lf 927848737165393964) (lf 1548443) (lf 1548443)) (node (lf 11658900736126696767532) (lf 100066161770526) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1728667) (lf 950356287525617672) (lf 1728667) (lf 1728667)) (node (lf 1139544861982818492) (lf 1044926383753330726) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 13221666949) (lf 3359031) (lf 8560081973902582349860) (lf 13221666949)) (node (lf 31339370061861) (lf 1135043456478969976) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412670170696942895236) (lf 954876376337989672) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 1044951124644003900) (lf 7047274535) (lf 7047274535))) (node (node (lf 43431850270727) (lf 3228009) (lf 7231979454286396899370) (lf 43431850270727)) (node (lf 63225878470707) (lf 7600923328666862616592) (lf 63225878470707) (lf 63225878470707)) (node (lf 61028331806735) (lf 113262583201856) (lf 61028331806735) (lf 61028331806735)) (node (lf 201218077835342) (lf 8560081958509419560968) (lf 201218077835342) (lf 201218077835342))) (node (node (lf 10268893331) (lf 13087473688) (lf 8781587032269226901566) (lf 10268893331)) (node (lf 66524816023607) (lf 9297978751853001097240) (lf 66524816023607) (lf 66524816023607)) (node (lf 679959) (lf 9150593969139103825978) (lf 679959) (lf 679959)) (node (lf 16577880247) (lf 8560136005003482988558) (lf 16577880247) (lf 16577880247))) (node (node (lf 105014166282383) (lf 13826023502) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953559213) (lf 9150422816960100646942) (lf 12953559213) (lf 12953559213)) (node (lf 16980353237) (lf 116009215361044) (lf 16980353237) (lf 16980353237)) (node (lf 3187075) (lf 846773497706807344) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3506497) (lf 8707718976887310499876) (lf 1122313)) (node (lf 102815948431499) (lf 6346391609265000529936) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135754527527676485877828) (lf 123156845821996) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282196222757367775272) (lf 8559928836122088685576) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1225023080250851336) (lf 3178869) (lf 7010609521500759752752) (lf 1225023080250851336)) (node (lf 12685041829) (lf 9298113855443775946768) (lf 12685041829) (lf 12685041829)) (node (lf 44535523156041) (lf 136353267253326) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906709681) (lf 7674701293364533772296) (lf 15906709681) (lf 15906709681))) (node (node (lf 84628054252196339615170568) (lf 819744752982736926) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12953526425) (lf 7600959361861928157208) (lf 12953526425) (lf 12953526425)) (node (lf 5973385289) (lf 8265096213702441074752) (lf 5973385289) (lf 5973385289)) (node (lf 136904835801273) (lf 882793497827508244) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12953329817) (lf 878307492936286266) (lf 12953329817) (lf 12953329817)) (node (lf 12953575583) (lf 8265096195010743402526) (lf 12953575583) (lf 12953575583)) (node (lf 123709823778976) (lf 116011094507580) (lf 123709823778976) (lf 123709823778976)) (node (lf 3293449) (lf 855785095008075832) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3440927) (lf 1062963872007028816) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 1008911880586788928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115691389105) (lf 864791188308672552) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990851) (lf 950363986388828202) (lf 1990851) (lf 1990851))) (node (node (lf 900803497552822404) (lf 3457359) (lf 7674692302657953431590) (lf 900803497552822404)) (node (lf 11611234469) (lf 94567664025616) (lf 11611234469) (lf 11611234469)) (node (lf 8560262142083443769480) (lf 9298059827641410191404) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943819) (lf 6272631650169745866760) (lf 16040943819) (lf 16040943819))) (node (node (lf 7674638256168252850312) (lf 89619861667856) (lf 8707709980683172020280) (lf 7674638256168252850312)) (node (lf 1098981675520786580) (lf 954846689523728408) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 15101206733) (lf 9298059833138968330294) (lf 15101206733) (lf 15101206733)) (node (lf 13724936103172250681444) (lf 801728704132038670) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3959644171) (lf 123156241842216) (lf 3959644171) (lf 3959644171)) (node (lf 138001260109995) (lf 918821190502776862) (lf 138001260109995) (lf 138001260109995)) (node (lf 761939) (lf 9150593979034708475980) (lf 761939) (lf 761939)) (node (lf 8389566525) (lf 936838893184614436) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 4630585349) (lf 3195179) (lf 6936741473815424745508) (lf 4630585349)) (node (lf 1035927981061849222) (lf 1135019267223158860) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 55531042086981) (lf 1116998268757737512) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241477) (lf 950373882530496562) (lf 15638241477) (lf 15638241477))) (node (node (lf 1417355) (lf 3318163) (lf 9002803834970951778346) (lf 1417355)) (node (lf 11215908654132547092496) (lf 138548129792016) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 13758980293) (lf 116560447045686) (lf 13758980293) (lf 13758980293)) (node (lf 15906726093) (lf 8707610875103090622472) (lf 15906726093) (lf 15906726093))) (node (node (lf 14295408787) (lf 927848735286345744) (lf 8560226102284798001212) (lf 14295408787)) (node (lf 105015642841239) (lf 105563317338136) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632900) (lf 7527172404258653405242) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980549861) (lf 7231889366900686536718) (lf 16980549861) (lf 16980549861))) (node (node (lf 1548437) (lf 1008913530458210348) (lf 1548437) (lf 1548437)) (node (lf 12953559227) (lf 112160789856286) (lf 12953559227) (lf 12953559227)) (node (lf 1126020867216195738) (lf 950373879711924232) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 16779231470) (lf 792727003643379754) (lf 16779231470) (lf 16779231470)))) (node (node (node (lf 2617319431) (lf 3227961) (lf 8560118002699601379364) (lf 2617319431)) (node (lf 57728185999397) (lf 83572547584016) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893181639) (lf 1117009263874179112) (lf 13893181639) (lf 13893181639)) (node (lf 15638257863) (lf 950373883335802942) (lf 15638257863) (lf 15638257863))) (node (node (lf 87420906365063) (lf 3178861) (lf 8707800044979138199594) (lf 87420906365063)) (node (lf 11289920815357025861650) (lf 7527172381168909221904) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 100949364644900102929465358) (lf 138551351017536) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958119) (lf 6936804508817045258248) (lf 1958119) (lf 1958119))) (node (node (lf 10671546515) (lf 878307490654584856) (lf 10671546515) (lf 10671546515)) (node (lf 35737953443865) (lf 7600896311467144855576) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777863) (lf 7600959383852160712768) (lf 1777863) (lf 1777863)) (node (lf 8121147509) (lf 7674701296663068655630) (lf 8121147509) (lf 8121147509))) (node (node (lf 855771900802154638) (lf 16644595832) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 2072765) (lf 7600923336363444011038) (lf 2072765) (lf 2072765)) (node (lf 2072797) (lf 950360686377500692) (lf 2072797) (lf 2072797)) (node (lf 3260675) (lf 1044931881311469616) (lf 3260675) (lf 3260675)))) (node (node (node (lf 40133852274697) (lf 3227973) (lf 8781695104366632828964) (lf 40133852274697)) (node (lf 1053936882281627786) (lf 7379409277394614468624) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128106595147973) (lf 7379517379178834346028) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915977) (lf 7674512142180183867400) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9731956873) (lf 3309941) (lf 8707709976285125509168) (lf 9731956873)) (node (lf 16443138213) (lf 6346391613663047041048) (lf 16443138213) (lf 16443138213)) (node (lf 44535523123217) (lf 136354475212896) (lf 44535523123217) (lf 44535523123217)) (node (lf 130857723297968) (lf 8707745983091911983112) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 88520954929289) (lf 900809546275553310) (lf 88520954929289) (lf 88520954929289)) (node (lf 1116998273120780440) (lf 9298059816646293913624) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 8120967257) (lf 9298167925027583557696) (lf 8120967257) (lf 8120967257)) (node (lf 9187586568371679461560) (lf 1071944682177413140) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 15101075617) (lf 954870335869190202) (lf 15101075617) (lf 15101075617)) (node (lf 12819292319) (lf 9298167906335885885470) (lf 12819292319) (lf 12819292319)) (node (lf 876647) (lf 134154579869812) (lf 876647) (lf 876647)) (node (lf 3375377) (lf 1062950677867495480) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 1099008062188847212) (lf 1204359)) (node (lf 15369347237) (lf 1135014321366990912) (lf 15369347237) (lf 15369347237)) (node (lf 106115288670369) (lf 1135007169977434152) (lf 106115288670369) (lf 106115288670369)) (node (lf 7315726437) (lf 1062965521945559082) (lf 7315726437) (lf 7315726437))) (node (node (lf 2885804043) (lf 3391829) (lf 9002857875967457067046) (lf 2885804043)) (node (lf 11879686309) (lf 7600833256674315042832) (lf 11879686309) (lf 11879686309)) (node (lf 13893214411) (lf 9150503889449974857772) (lf 13893214411) (lf 13893214411)) (node (lf 9224444023324234301610) (lf 7010501413119470108680) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013707411) (lf 10939924496) (lf 8560226100085774745656) (lf 12013707411)) (node (lf 34638307680295) (lf 94568200896536) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085524113) (lf 9150512902146787754038) (lf 123709085524113) (lf 123709085524113)) (node (lf 139104933028083) (lf 882793497424855054) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1532059) (lf 138551552344104) (lf 1532059) (lf 1532059)) (node (lf 9224227824150619963546) (lf 1134993975837786142) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 614427) (lf 9298113889528636407886) (lf 614427) (lf 614427)) (node (lf 114852565098911132447113276) (lf 1098968479770247204) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1122437) (lf 3178801) (lf 8560054952304818077732) (lf 1122437)) (node (lf 22542605918217) (lf 1008922877850550356) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747322053) (lf 954873077803057192) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 950362887816708152) (lf 15906676901) (lf 15906676901))) (node (node (lf 1417361) (lf 3473761) (lf 9002839863767970807850) (lf 1417361)) (node (lf 1369129474381381648) (lf 7379535378184181071888) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 15906513101) (lf 105565599039546) (lf 15906513101) (lf 15906513101)) (node (lf 15906676909) (lf 6936741458422261956616) (lf 15906676909) (lf 15906676909))) (node (node (lf 14295441557) (lf 1116971880478695440) (lf 8781695117560772362300) (lf 14295441557)) (node (lf 9076653869361651925158) (lf 136349643374616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406084) (lf 9298059835337991585850) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023543) (lf 7231916388498450808846) (lf 2023543) (lf 2023543))) (node (node (lf 1302559) (lf 12483584058) (lf 1302559) (lf 1302559)) (node (lf 1548475) (lf 138549069316126) (lf 1548475) (lf 1548475)) (node (lf 6241820749) (lf 950352989393338382) (lf 6241820749) (lf 6241820749)) (node (lf 137455464202430) (lf 855777398426681386) (lf 137455464202430) (lf 137455464202430)))) (node (node (node (lf 10134560903) (lf 3244349) (lf 7231970443788607258660) (lf 10134560903)) (node (lf 57727649128457) (lf 7379382255796850196496) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893165191) (lf 1135043453861691432) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 1062977069569114216) (lf 15503777959) (lf 15503777959))) (node (node (lf 927820697673220230) (lf 3309933) (lf 9003074050948594499626) (lf 927820697673220230)) (node (lf 16308953267) (lf 9150485859658302554128) (lf 16308953267) (lf 16308953267)) (node (lf 131405666967695) (lf 136352864600136) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911055) (lf 7010609499510527197192) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282159239) (lf 1008913529116033048) (lf 12282159239) (lf 12282159239)) (node (lf 11511056563710617518104) (lf 9297996766251510611992) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 2023635) (lf 7600977398250670227520) (lf 2023635) (lf 2023635)) (node (lf 8121131065) (lf 8781695092272004923406) (lf 8121131065) (lf 8121131065))) (node (node (lf 12953329823) (lf 864791194952532022) (lf 12953329823) (lf 12953329823)) (node (lf 35738356244511) (lf 7527172388865490616350) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843297) (lf 1098994317488193556) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 828760198708920370) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760533807327459983364) (lf 3375433) (lf 6936741474914936373286) (lf 79791760533807327459983364)) (node (lf 26941055131685) (lf 9150296708473952649232) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035269) (lf 7379535393577343860780) (lf 128107132035269) (lf 128107132035269)) (node (lf 16712016073) (lf 792721504474628104) (lf 16712016073) (lf 16712016073))) (node (node (lf 88520417992841) (lf 3408249) (lf 7674701315354766327856) (lf 88520417992841)) (node (lf 16443220153) (lf 7526983234382605828120) (lf 16443220153) (lf 16443220153)) (node (lf 53331750395921) (lf 7379535399074901999670) (lf 53331750395921) (lf 53331750395921)) (node (lf 129757943038128) (lf 9002947931467330224136) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 101715631349897) (lf 1116999920575774750) (lf 101715631349897) (lf 101715631349897)) (node (lf 33539064487979) (lf 9150512885654113337368) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901657) (lf 9298077857433082495048) (lf 8120901657) (lf 8120901657)) (node (lf 8389615675) (lf 6936768486617095995412) (lf 8389615675) (lf 8389615675))) (node (node (lf 8265006124671624741008) (lf 1135009371618508858) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738356260913) (lf 837764092583575592) (lf 35738356260913) (lf 35738356260913)) (node (lf 1892581) (lf 1062965521542905892) (lf 1892581) (lf 1892581)) (node (lf 3178773) (lf 936852087324147772) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155653) (lf 3326229) (lf 882809991307231294) (lf 155653)) (node (lf 1351843) (lf 900827140743299136) (lf 1351843) (lf 1351843)) (node (lf 35738222010417) (lf 13422362664) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925351) (lf 1044951123167608870) (lf 1925351) (lf 1925351))) (node (node (lf 110510650499207) (lf 3391821) (lf 8560081975002093977638) (lf 110510650499207)) (node (lf 59927477723179) (lf 900799095143464976) (lf 59927477723179) (lf 59927477723179)) (node (lf 119311039013001) (lf 9150422824656682041388) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449960491) (lf 882793497022201864) (lf 7449960491) (lf 7449960491))) (node (node (lf 11879456905) (lf 3416479) (lf 8707908134668730171440) (lf 11879456905)) (node (lf 16443220133) (lf 10200875032) (lf 16443220133) (lf 16443220133)) (node (lf 14027448525) (lf 7527136373262611120182) (lf 14027448525) (lf 14027448525)) (node (lf 16443662515) (lf 720657313769357326) (lf 16443662515) (lf 16443662515))) (node (node (lf 7969714099905612644488) (lf 107214597963816) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103916399648939) (lf 9150593950447406153752) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101272265) (lf 9298113886230101524552) (lf 15101272265) (lf 15101272265)) (node (lf 2056435) (lf 765702107344224292) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1597579) (lf 3326245) (lf 7010510435711887654948) (lf 1597579)) (node (lf 10847144904496058220550) (lf 1008916280780783688) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 869298094524989600) (lf 1116994970222805032) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7315693637) (lf 950362887279837232) (lf 7315693637) (lf 7315693637))) (node (node (lf 1663115) (lf 3408215) (lf 6789194546121779052586) (lf 1663115)) (node (lf 15906218149) (lf 102264245534736) (lf 15906218149) (lf 15906218149)) (node (lf 1679437) (lf 9298113870836938735660) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 6272640657369000624136) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1243006692703223812) (lf 878304191582781456) (lf 8707718990081450033212) (lf 1243006692703223812)) (node (lf 135802102669491) (lf 7600833261072361553944) (lf 135802102669491) (lf 135802102669491)) (node (lf 1745107) (lf 9298276005921082507318) (lf 1745107) (lf 1745107)) (node (lf 139104933028069) (lf 6272631653468280750094) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1319067) (lf 900827139401121836) (lf 1319067) (lf 1319067)) (node (lf 68723570860077) (lf 7600833264370896437278) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810587) (lf 9298276029010826690656) (lf 1810587) (lf 1810587)) (node (lf 1139548161054572732) (lf 846768000148668454) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1351813) (lf 3227955) (lf 6936768495413189017636) (lf 1351813)) (node (lf 31338833174537) (lf 1117015865977405536) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412670172896167502018) (lf 1008918473160097832) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892455) (lf 1098994319904112696) (lf 1892455) (lf 1892455))) (node (node (lf 1679533) (lf 3342691) (lf 8707709972986590625834) (lf 1679533)) (node (lf 105564995944592) (lf 9297996761853464100880) (lf 105564995944592) (lf 105564995944592)) (node (lf 1695823) (lf 138550948364346) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 6789194527430081380360) (lf 1957999) (lf 1957999))) (node (node (lf 2080579607) (lf 107212584583192) (lf 8560172060188781084734) (lf 2080579607)) (node (lf 1515577) (lf 7822239225953552613400) (lf 1515577) (lf 1515577)) (node (lf 729159) (lf 9298086856935755857978) (lf 729159) (lf 729159)) (node (lf 16712130791) (lf 7674674275065304383502) (lf 16712130791) (lf 16712130791))) (node (node (lf 10551960982613777367054) (lf 13691543628) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953559213) (lf 7527109338470707314718) (lf 12953559213) (lf 12953559213)) (node (lf 16980386013) (lf 1044951121556996110) (lf 16980386013) (lf 16980386013)) (node (lf 211114555015232) (lf 1098971778305130538) (lf 211114555015232) (lf 211114555015232)))) (node (node (node (lf 11208417415) (lf 3408193) (lf 9002857874867945439268) (lf 11208417415)) (node (lf 10994736873683535806474) (lf 9150269686876188377104) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 44535120437257) (lf 112161729380396) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196222757368004680) (lf 6789041405042750504968) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 44531361898505) (lf 3285391) (lf 8560118009296671146032) (lf 44531361898505)) (node (lf 12416606373) (lf 8265069165716397735952) (lf 12416606373) (lf 12416606373)) (node (lf 1071971074416623758) (lf 136353133035596) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16040927409) (lf 8781496930589865377800) (lf 16040927409) (lf 16040927409))) (node (node (lf 10330428896601853558792) (lf 774708756708950046) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16711622839) (lf 9150449835259330035736) (lf 16711622839) (lf 16711622839)) (node (lf 1108004269683425430) (lf 8265069192104676802624) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 136905641238745) (lf 801728704534691860) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 106113677910161) (lf 1135007172595253302) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953575611) (lf 9298077834343338311710) (lf 12953575611) (lf 12953575611)) (node (lf 123709823844560) (lf 116009886548010) (lf 123709823844560) (lf 123709823844560)) (node (lf 3211529) (lf 1062947379332612146) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522841) (lf 1044942876427747396) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 927848738507571264) (lf 1351717) (lf 1351717)) (node (lf 11806208975238779568176) (lf 15033172008) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990891) (lf 950357389318963242) (lf 1990891) (lf 1990891))) (node (node (lf 684626317392527492) (lf 3359055) (lf 8560118003799113007142) (lf 684626317392527492)) (node (lf 59927477723173) (lf 1008885487810969616) (lf 59927477723173) (lf 59927477723173)) (node (lf 7969930299079227113608) (lf 7822320301741961707564) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726091) (lf 1071944681372106760) (lf 15906726091) (lf 15906726091))) (node (node (lf 14027202705) (lf 3342721) (lf 7231970454783723536440) (lf 14027202705)) (node (lf 1098981675520901284) (lf 900803493189976088) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 14027448465) (lf 9298023804341949300790) (lf 14027448465) (lf 14027448465)) (node (lf 9224480056519836713138) (lf 738678309348737038) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7969822190145161560200) (lf 109964249595944) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015911211163) (lf 10603528222) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564270233) (lf 8265069198701746569292) (lf 14564270233) (lf 14564270233)) (node (lf 16846250171) (lf 846766900637040676) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1089541) (lf 3309863) (lf 8781397866791225835556) (lf 1089541)) (node (lf 100066766635142) (lf 927853686511222860) (lf 100066766635142) (lf 100066766635142)) (node (lf 1663171) (lf 927847081589604392) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 950360688390766642) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624500363) (lf 3359067) (lf 7674638261661448142890) (lf 13624500363)) (node (lf 26941055115281) (lf 116557896908816) (lf 26941055115281) (lf 26941055115281)) (node (lf 12249124504285802504266) (lf 102266795671606) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 110016824868412175078228012) (lf 7010510420318724866056) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1243039678253408260) (lf 918823943845543952) (lf 8560172059089269456956) (lf 1243039678253408260)) (node (lf 101717107859607) (lf 9297933715856727310360) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 7822284280641524072506) (lf 1744981) (lf 1744981)) (node (lf 16712114405) (lf 7010510423617259749390) (lf 16712114405) (lf 16712114405))) (node (node (lf 1319061) (lf 954857689941966892) (lf 1319061) (lf 1319061)) (node (lf 1423205656265465914) (lf 102265185058846) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 2056395) (lf 950357387037261832) (lf 2056395) (lf 2056395)) (node (lf 16846348479) (lf 1062940782262845478) (lf 16846348479) (lf 16846348479)))) (node (node (node (lf 13221798021) (lf 3408183) (lf 8707655926492527198244) (lf 13221798021)) (node (lf 26940786647049) (lf 1135043458626453624) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670172895966150788) (lf 1008919572671741992) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 1062965523153518652) (lf 7449927719) (lf 7449927719))) (node (node (lf 43432789811215) (lf 3260777) (lf 7674701312056231444522) (lf 43432789811215)) (node (lf 11289668611578869858322) (lf 8265006115321614434320) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 61028197556239) (lf 116561118134336) (lf 61028197556239) (lf 61028197556239)) (node (lf 201218077802574) (lf 8707655911099364409352) (lf 201218077802574) (lf 201218077802574))) (node (node (lf 10671562903) (lf 837759151089598488) (lf 9003074085033454960744) (lf 10671562903)) (node (lf 31339772715033) (lf 7084387477402337886232) (lf 31339772715033) (lf 31339772715033)) (node (lf 581655) (lf 9298167921729048674362) (lf 581655) (lf 581655)) (node (lf 2023655) (lf 8707709957593427836942) (lf 2023655) (lf 2023655))) (node (node (lf 720663361889681550) (lf 15033720928) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 139101174472877) (lf 9297996769550045495326) (lf 139101174472877) (lf 139101174472877)) (node (lf 1810645) (lf 950352989795991572) (lf 1810645) (lf 1810645)) (node (lf 3219847) (lf 855780696961564720) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13745036271623) (lf 3547567) (lf 8560226089090658467876) (lf 13745036271623)) (node (lf 129205167038635) (lf 86871082516496) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135164195684672269221896) (lf 136350985551916) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282196222757233557544) (lf 8781289765007005958152) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1225023082331250702) (lf 3195253) (lf 7231970450385677025328) (lf 1225023082331250702)) (node (lf 12685041813) (lf 9150593946049359642640) (lf 12685041813) (lf 12685041813)) (node (lf 53331750412365) (lf 138552290541646) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906513073) (lf 8560145008904202862600) (lf 15906513073) (lf 15906513073))) (node (node (lf 10330573028832560988168) (lf 878301993499017246) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 16711688377) (lf 7822320290746845429784) (lf 16711688377) (lf 16711688377)) (node (lf 8120901717) (lf 9150539929242110165056) (lf 8120901717) (lf 8120901717)) (node (lf 1121531563521933528) (lf 936836693356052500) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15100813465) (lf 900822190994817082) (lf 15100813465) (lf 15100813465)) (node (lf 105015911309471) (lf 9150539910550412492830) (lf 105015911309471) (lf 105015911309471)) (node (lf 123709555343520) (lf 116011631378500) (lf 123709555343520) (lf 123709555343520)) (node (lf 3326217) (lf 882806692772347960) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3473695) (lf 1062977066146562152) (lf 1335429)) (node (lf 10773348921001831055364) (lf 1008913531800387648) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 106115691389089) (lf 900819985864507432) (lf 106115691389089) (lf 106115691389089)) (node (lf 1990819) (lf 950367284923760682) (lf 1990819) (lf 1990819))) (node (node (lf 900803498022609030) (lf 3539279) (lf 8560136018197622521894) (lf 900803498022609030)) (node (lf 130303739125925) (lf 6715389541134645952528) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443753096) (lf 7600977387255553949740) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943787) (lf 6493992579054663139336) (lf 16040943787) (lf 16040943787))) (node (node (lf 1204243) (lf 107212047712272) (lf 8781496956978144444472) (lf 1204243)) (node (lf 1499191) (lf 1008889885857480728) (lf 1499191) (lf 1499191)) (node (lf 123709085556881) (lf 9150503894947532996662) (lf 123709085556881) (lf 123709085556881)) (node (lf 13724918087124272316500) (lf 828750301896310798) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1302683) (lf 123158389325864) (lf 1302683) (lf 1302683)) (node (lf 7010609527555859234970) (lf 954849988058611742) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 761931) (lf 9298167931624653324364) (lf 761931) (lf 761931)) (node (lf 8389500989) (lf 1044925284241702948) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 2483200005) (lf 3244331) (lf 7010528450110397169700) (lf 2483200005)) (node (lf 1035927981061849222) (lf 1135019269370642508) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681079912863791333380) (lf 1135012667535654952) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 1044951123972915250) (lf 15638241445) (lf 15638241445))) (node (node (lf 1679499) (lf 3375457) (lf 6936804527508742930474) (lf 1679499)) (node (lf 1369129474381414440) (lf 6863008529720864587792) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 15906480331) (lf 123157516910646) (lf 15906480331) (lf 15906480331)) (node (lf 15906726061) (lf 8781397851398063046664) (lf 15906726061) (lf 15906726061))) (node (node (lf 10268876933) (lf 1008895936393117712) (lf 8707800054874742849596) (lf 10268876933)) (node (lf 135802505322675) (lf 109961363914776) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762089264516544363790356) (lf 7600959380553625829434) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980549845) (lf 8707628892800135020558) (lf 16980549845) (lf 16980549845))) (node (node (lf 1810581) (lf 1116987276527599660) (lf 1810581) (lf 1810581)) (node (lf 106115557187757) (lf 116558836432926) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510321749) (lf 936823495659749384) (lf 6510321749) (lf 6510321749)) (node (lf 16779231422) (lf 801734202898137130) (lf 16779231422) (lf 16779231422)))) (node (node (node (lf 2617368583) (lf 3277113) (lf 8707691955289546227748) (lf 2617368583)) (node (lf 57727112224777) (lf 6715299469142098378768) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503794375) (lf 1135023662652096552) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 1062965523690389572) (lf 15638257831) (lf 15638257831))) (node (node (lf 113810124972175) (lf 3195245) (lf 8707908131370195288106) (lf 113810124972175)) (node (lf 92487031319406406267060242) (lf 7600959357463881646096) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 100949364644900102929432590) (lf 112163608428616) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911055) (lf 7674674271766769500168) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282159251) (lf 900827138058944536) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023593) (lf 7822257240352062128152) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023641) (lf 8265042170506912530496) (lf 2023641) (lf 2023641)) (node (lf 8121147497) (lf 7674728318260832927758) (lf 8121147497) (lf 8121147497))) (node (node (lf 855771350710796430) (lf 16912769148) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16980091053) (lf 7822284265248361283614) (lf 16980091053) (lf 16980091053)) (node (lf 794719) (lf 950362885400789012) (lf 794719) (lf 794719)) (node (lf 3285391) (lf 1062946279820984368) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40134926016521) (lf 3260741) (lf 8781713118765142343716) (lf 40134926016521)) (node (lf 8633913990596238000266) (lf 7526983229984559317008) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107132035271) (lf 7527091331768779194412) (lf 128107132035271) (lf 128107132035271)) (node (lf 16712016101) (lf 738678308946083848) (lf 16712016101) (lf 16712016101))) (node (node (lf 10805715087) (lf 3342709) (lf 8781496952580097933360) (lf 10805715087)) (node (lf 16443138197) (lf 6862900447727854010392) (lf 16443138197) (lf 16443138197)) (node (lf 53331750412305) (lf 138553498501216) (lf 53331750412305) (lf 53331750412305)) (node (lf 1071986469257216176) (lf 8560226073697495678984) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 101715631349911) (lf 900827138461597726) (lf 101715631349911) (lf 101715631349911)) (node (lf 1531963) (lf 7600977376260437671960) (lf 1531963) (lf 1531963)) (node (lf 6510288921) (lf 9298276011418640646208) (lf 6510288921) (lf 6510288921)) (node (lf 1121531562716496056) (lf 1098966279941685268) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 106113677861009) (lf 1008908582051905594) (lf 106113677861009) (lf 106113677861009)) (node (lf 864796144299327646) (lf 9298275992726942973982) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 942183) (lf 950352990869733412) (lf 942183) (lf 942183)) (node (lf 3440913) (lf 1098979474886524984) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 6272640672762163413028) (lf 1335431)) (node (lf 15369281669) (lf 918844288233209928) (lf 15369281669) (lf 15369281669)) (node (lf 7121298999747529801888) (lf 864793387331960872) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7852597349) (lf 1071972721200316458) (lf 7852597349) (lf 7852597349))) (node (node (lf 5033517067) (lf 3424597) (lf 7674701309857208188966) (lf 5033517067)) (node (lf 130304007577765) (lf 7822194185559232315408) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772262603) (lf 7822347323339725979692) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 7674584199774221926408) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 13087408144) (lf 8707908139066776682552) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 6715389545532692463640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14027399313) (lf 9298086854736732602422) (lf 14027399313) (lf 14027399313)) (node (lf 16712114419) (lf 936836692953399310) (lf 16712114419) (lf 16712114419))) (node (node (lf 10671579283) (lf 11544059948) (lf 10671579283) (lf 10671579283)) (node (lf 9224218816401005428890) (lf 94568603549726) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584825608356753915930) (lf 9298276019115222040654) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139105067245805) (lf 765703206855852070) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 10000343173) (lf 3211569) (lf 8707628904894762926116) (lf 10000343173)) (node (lf 57727112241189) (lf 1117009268907638868) (lf 57727112241189) (lf 57727112241189)) (node (lf 125907840344261) (lf 1008916274136809512) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547845) (lf 950367285863284792) (lf 16443547845) (lf 16443547845))) (node (node (lf 1679505) (lf 3514795) (lf 7010609518202224869418) (lf 1679505)) (node (lf 106114751766673) (lf 7527109330774125920272) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832738501) (lf 109963645616186) (lf 14832738501) (lf 14832738501)) (node (lf 16980484301) (lf 7010528434717234380808) (lf 16980484301) (lf 16980484301))) (node (node (lf 1220741) (lf 1116999919636250640) (lf 9003056046445689634876) (lf 1220741)) (node (lf 9076653869361651925142) (lf 138548666662936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8117540287063797563540) (lf 9150503897146556252218) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8121147447) (lf 9002803819577788989454) (lf 8121147447) (lf 8121147447))) (node (node (lf 34636696838159) (lf 13087752250) (lf 34636696838159) (lf 34636696838159)) (node (lf 16980091067) (lf 9150404802561591132190) (lf 16980091067) (lf 16980091067)) (node (lf 8389369941) (lf 950356287928270862) (lf 8389369941) (lf 8389369941)) (node (lf 8389599329) (lf 882798996190953514) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 11208302727) (lf 3277117) (lf 7674692301558441803812) (lf 11208302727)) (node (lf 57728185999369) (lf 7526956208386795044880) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503777927) (lf 100067101294636) (lf 15503777927) (lf 15503777927)) (node (lf 9076870068535266164902) (lf 1099005866588143720) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 927828394321764490) (lf 3342701) (lf 6936777509209513541680) (lf 927828394321764490)) (node (lf 12550824083) (lf 9298059812248247402512) (lf 12550824083) (lf 12550824083)) (node (lf 131405532717199) (lf 138551887888456) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040960233) (lf 7231970428395444469768) (lf 16040960233) (lf 16040960233))) (node (node (lf 6715326495144419672198) (lf 1116999920173121560) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11511308765289750265880) (lf 7379562404179991855128) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1728663) (lf 8265060184905422045248) (lf 1728663) (lf 1728663)) (node (lf 66528306077753) (lf 738678309751390228) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15100813471) (lf 878307492667850806) (lf 15100813471) (lf 15100813471)) (node (lf 35738356211743) (lf 8265042151815214858270) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321745) (lf 90170691575844) (lf 6510321745) (lf 6510321745)) (node (lf 3416479) (lf 846774597218435122) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760605864921497911300) (lf 3408201) (lf 6789194543922755797030) (lf 79791760605864921497911300)) (node (lf 33538393350187) (lf 9297870661063897497616) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912455598217) (lf 7527109346167288709164) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117020816129425608) (lf 801728703729385480) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 114908697059465) (lf 3424633) (lf 8560145030894435418160) (lf 114908697059465)) (node (lf 12416491669) (lf 7822131139562495524888) (lf 12416491669) (lf 12416491669)) (node (lf 53331750363153) (lf 7527109351664846848054) (lf 53331750363153) (lf 53331750363153)) (node (lf 1990771) (lf 8707908112678497615880) (lf 1990771) (lf 1990771))) (node (node (lf 119307817394313) (lf 1135014319085289502) (lf 119307817394313) (lf 119307817394313)) (node (lf 33539064422427) (lf 9298086838244058185752) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101272277) (lf 8265069196502723313736) (lf 15101272277) (lf 15101272277)) (node (lf 2072827) (lf 7010609506107596963860) (lf 2072827) (lf 2072827))) (node (node (lf 303139) (lf 1135014320964337722) (lf 303139) (lf 303139)) (node (lf 4362592317) (lf 864785690750451752) (lf 4362592317) (lf 4362592317)) (node (lf 1925349) (lf 950352991003951142) (lf 1925349) (lf 1925349)) (node (lf 3195157) (lf 1044938478381236284) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 90119) (lf 3375385) (lf 1044939577892864062) (lf 90119)) (node (lf 1368227) (lf 918839888039215168) (lf 1368227) (lf 1368227)) (node (lf 4362575929) (lf 13690830888) (lf 4362575929) (lf 4362575929)) (node (lf 1990887) (lf 1062965521677123622) (lf 1990887) (lf 1990887))) (node (node (lf 110511187370119) (lf 3440973) (lf 6936777503711955402790) (lf 110511187370119)) (node (lf 33538393350181) (lf 918813493921382416) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107132035209) (lf 9297996777246626889772) (lf 128107132035209) (lf 128107132035209)) (node (lf 7181262891) (lf 936836692550746120) (lf 7181262891) (lf 7181262891))) (node (node (lf 14026940553) (lf 3506557) (lf 9003074054247129382960) (lf 14026940553)) (node (lf 16443220117) (lf 819738698689347608) (lf 16443220117) (lf 16443220117)) (node (lf 14027448521) (lf 7600923349557583544374) (lf 14027448521) (lf 14027448521)) (node (lf 16846348531) (lf 6272559595874242691086) (lf 16846348531) (lf 16846348531))) (node (node (lf 7969822190145161576596) (lf 102265520603176) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015911276715) (lf 9298167903037351002136) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711950553) (lf 9150593976835685220424) (lf 16711950553) (lf 16711950553)) (node (lf 2056427) (lf 792723705108496420) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1335443) (lf 3162407) (lf 7674593222366639472676) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 1117002671837872200) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 565315) (lf 1135009369000722472) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 950367285326413872) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476787339) (lf 3424599) (lf 6936768498711723900970) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 105562780467216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162629) (lf 9150593961442522431532) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429788191944845590604) (lf 6494001586253917896712) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10182981044251920580612) (lf 864780748316999696) (lf 8781505966376422457404) (lf 10182981044251920580612)) (node (lf 105015777091751) (lf 7822194189957278826520) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728707) (lf 7379562422871689527354) (lf 1728707) (lf 1728707)) (node (lf 139104933028053) (lf 6936714440123032567822) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12684894363) (lf 918828892922937388) (lf 12684894363) (lf 12684894363)) (node (lf 68723839311917) (lf 7822194193255813709854) (lf 68723839311917) (lf 68723839311917)) (node (lf 1728715) (lf 87970057707528) (lf 1728715) (lf 1728715)) (node (lf 1139548160517701820) (lf 882796797167697958) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1613957) (lf 3309875) (lf 7010555471708161441828) (lf 1613957)) (node (lf 57728185999399) (lf 1135030262339436640) (lf 57728185999399) (lf 57728185999399)) (node (lf 7822338331541218279556) (lf 1117004865827602472) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449944167) (lf 950367286131720252) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828891648376964) (lf 3178857) (lf 8781496949281563050026) (lf 918828891648376964)) (node (lf 1466419) (lf 7379562399781945344016) (lf 1466419) (lf 1466419)) (node (lf 44535523139655) (lf 109964048269376) (lf 44535523139655) (lf 44535523139655)) (node (lf 201218077835366) (lf 6936768480020026228744) (lf 201218077835366) (lf 201218077835366))) (node (node (lf 3691192343) (lf 774708756306296856) (lf 8560226103384309628990) (lf 3691192343)) (node (lf 35737953558569) (lf 8264961083723387158552) (lf 35737953558569) (lf 35737953558569)) (node (lf 729111) (lf 9150539925943575281722) (lf 729111) (lf 729111)) (node (lf 16712130743) (lf 7231970431693979353102) (lf 16712130743) (lf 16712130743))) (node (node (lf 86441664369572064459407374) (lf 13691805772) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581245) (lf 7822257243650597011486) (lf 1581245) (lf 1581245)) (node (lf 1843421) (lf 1062965520066510862) (lf 1843421) (lf 1843421)) (node (lf 211114554818624) (lf 801737501433020464) (lf 211114554818624) (lf 211114554818624)))) (node (node (node (lf 13356032135) (lf 3440961) (lf 7674701308757696561188) (lf 13356032135)) (node (lf 90068884532266470469812234) (lf 9297843639466133225488) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57729259970569) (lf 113261241024556) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757368004648) (lf 6936615357632695353352) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 44533509398543) (lf 3342703) (lf 8707691961886615994416) (lf 44533509398543)) (node (lf 12416606357) (lf 9150512881256066826256) (lf 12416606357) (lf 12416606357)) (node (lf 1071970524325265550) (lf 138552156323916) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040730801) (lf 9002857859474782650376) (lf 16040730801) (lf 16040730801))) (node (node (lf 10330573011789929414664) (lf 878296495940796446) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 136902151184567) (lf 9298023787849274884120) (lf 136902151184567) (lf 136902151184567)) (node (lf 1777753) (lf 9150512907644345892928) (lf 1777753) (lf 1777753)) (node (lf 136905641238713) (lf 828750302298963988) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 123708011454623) (lf 1135014320695902262) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691372703) (lf 9150512888952648220702) (lf 106115691372703) (lf 106115691372703)) (node (lf 1013430876934635680) (lf 116010289201200) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3227913) (lf 1098976176351641650) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 1062957274937262148) (lf 1106053)) (node (lf 10773096719422698307588) (lf 954868685058244672) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 106115691421881) (lf 16643981352) (lf 106115691421881) (lf 106115691421881)) (node (lf 1925315) (lf 950360687853895722) (lf 1925315) (lf 1925315))) (node (node (lf 7379382255801213173892) (lf 3408207) (lf 7010609516003201613862) (lf 7379382255801213173892)) (node (lf 97318390292645) (lf 1116971880478474256) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560226109437932765320) (lf 8265042159511796252716) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 1098966279136378888) (lf 15906726059) (lf 15906726059))) (node (node (lf 97317584773257) (lf 734170311808974864) (lf 7674692312553558081592) (lf 97317584773257)) (node (lf 1098981675520901268) (lf 918817891967893528) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 123709085556937) (lf 7527172402059630149686) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007157) (lf 765699907113009166) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 112163272884264) (lf 1269787) (lf 1269787)) (node (lf 138001528610987) (lf 837756396002148382) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711884953) (lf 9150512914241415659596) (lf 16711884953) (lf 16711884953)) (node (lf 2072701) (lf 855774099891798052) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409359877) (lf 3326247) (lf 6494019616045590200356) (lf 1409359877)) (node (lf 126456052375714) (lf 1008918479804039244) (lf 126456052375714) (lf 126456052375714)) (node (lf 1613893) (lf 954868679756480552) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 950362887414054962) (lf 15906709733) (lf 15906709733))) (node (node (lf 1187979) (lf 3391835) (lf 8560081977201117233194) (lf 1187979)) (node (lf 35737416605713) (lf 123154966773776) (lf 35737416605713) (lf 35737416605713)) (node (lf 12249124504285802504260) (lf 105565330604086) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 13429788191944442740780) (lf 7674593206973476683784) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 10268876947) (lf 918841536031588368) (lf 8707746011679214305340) (lf 10268876947)) (node (lf 135802102669479) (lf 100065759117336) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327672045589) (lf 9150449853951027707962) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712114389) (lf 6936741461720796839950) (lf 16712114389) (lf 16712114389))) (node (node (lf 1548449) (lf 954870334929666092) (lf 1548449) (lf 1548449)) (node (lf 1423205656064114732) (lf 105563719991326) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1663131) (lf 950362884595482632) (lf 1663131) (lf 1663131)) (node (lf 16846282943) (lf 1071947981517602854) (lf 16846282943) (lf 16846282943)))) (node (node (node (lf 1105927) (lf 3424567) (lf 6936804524210208047140) (lf 1105927)) (node (lf 57727649128485) (lf 684626310882066448) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630279) (lf 1117005965339246632) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 1071972722408276028) (lf 16040927463) (lf 16040927463))) (node (node (lf 9961376916589078724614) (lf 3309929) (lf 8560145027595900534826) (lf 9961376916589078724614)) (node (lf 11289920815357227327522) (lf 9150449830861283524624) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 100949364644900102929465414) (lf 123158187999296) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958123) (lf 6936777487219280986120) (lf 1958123) (lf 1958123))) (node (node (lf 10268893319) (lf 878304192119652376) (lf 10268893319) (lf 10268893319)) (node (lf 66524279136297) (lf 7379535382582227583000) (lf 66524279136297) (lf 66524279136297)) (node (lf 103367511432038938879508502) (lf 9298276008120105762874) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2023607) (lf 8781496933888400261134) (lf 2023607) (lf 2023607))) (node (node (lf 855771900802187414) (lf 15033983072) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 16980123837) (lf 7379562407478526738462) (lf 16980123837) (lf 16980123837)) (node (lf 16980353229) (lf 950356288330924052) (lf 16980353229) (lf 16980353229)) (node (lf 3227907) (lf 882802294725836848) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13745036271621) (lf 3178821) (lf 8707800041680603316260) (lf 13745036271621)) (node (lf 837764100167843978) (lf 6862900443329807499280) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 99135754527527676485877768) (lf 138550008840236) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16712016103) (lf 720657313366704136) (lf 16712016103) (lf 16712016103))) (node (node (lf 10035389090457605750792) (lf 3228021) (lf 7674692308155511570480) (lf 10035389090457605750792)) (node (lf 16443220147) (lf 9298167898639304491024) (lf 16443220147) (lf 16443220147)) (node (lf 44535523155985) (lf 123159530176596) (lf 44535523155985) (lf 44535523155985)) (node (lf 15638077617) (lf 7674728314962298044424) (lf 15638077617) (lf 15638077617))) (node (node (lf 10330573028832560971784) (lf 878304192522305566) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 16711622809) (lf 8265042148516679974936) (lf 16711622809) (lf 16711622809)) (node (lf 5973385241) (lf 9298113881832055013440) (lf 5973385241) (lf 5973385241)) (node (lf 1121531563521933496) (lf 1044923084413141012) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12953329809) (lf 900827140340645946) (lf 12953329809) (lf 12953329809)) (node (lf 12819325111) (lf 9298113863140357341214) (lf 12819325111) (lf 12819325111)) (node (lf 843877) (lf 127557510103144) (lf 843877) (lf 843877)) (node (lf 3293455) (lf 936849888300892216) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1597573) (lf 3490079) (lf 1099005863165591656) (lf 1597573)) (node (lf 10773348923200854310916) (lf 1116999922857476160) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691323553) (lf 1008906378532012072) (lf 106115691323553) (lf 106115691323553)) (node (lf 8929278100447367282850) (lf 950373881993625642) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900803498022609028) (lf 3244369) (lf 8707709970787567370278) (lf 900803498022609028)) (node (lf 12684992683) (lf 6862963493724590800912) (lf 12684992683) (lf 12684992683)) (node (lf 1663051) (lf 7822338316140471222316) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 6789140484234552836104) (lf 16846250155) (lf 16846250155))) (node (node (lf 3422724115) (lf 774708755769425936) (lf 9002857885863061717048) (lf 3422724115)) (node (lf 31339772796967) (lf 1116976278524985368) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027432081) (lf 9298077847537477845046) (lf 14027432081) (lf 14027432081)) (node (lf 13724936101522781798484) (lf 846764700405825550) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1269907) (lf 136350381572136) (lf 1269907) (lf 1269907)) (node (lf 9224227824150620029098) (lf 1008893184392364062) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 761883) (lf 9298276018015710412876) (lf 761883) (lf 761883)) (node (lf 8389369917) (lf 1062939682751217700) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 4630683653) (lf 3309867) (lf 7231889378995314442276) (lf 4630683653)) (node (lf 26940786663461) (lf 1135020366734786638) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681115941660810297348) (lf 918844280247222312) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 1062965522482430002) (lf 16443613413) (lf 16443613413))) (node (node (lf 1187973) (lf 3408225) (lf 8560118005998136262698) (lf 1187973)) (node (lf 1369121227708629008) (lf 9297978747454954586128) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 130306155323589) (lf 136351656640566) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484325) (lf 6494019600652427411464) (lf 16980484325) (lf 16980484325))) (node (node (lf 1253525) (lf 1008913528579162128) (lf 9002947960054632546364) (lf 1253525)) (node (lf 135802505322663) (lf 116558433779736) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400632852) (lf 7822320309438543102010) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443547861) (lf 9002776797980024717326) (lf 16443547861) (lf 16443547861))) (node (node (lf 1810621) (lf 1116999921515298860) (lf 1810621) (lf 1810621)) (node (lf 12953559227) (lf 123155906297886) (lf 12953559227) (lf 12953559227)) (node (lf 6510321741) (lf 1062965519663857672) (lf 6510321741) (lf 6510321741)) (node (lf 16779165886) (lf 828755800662409258) (lf 16779165886) (lf 16779165886)))) (node (node (node (lf 2617434119) (lf 3178813) (lf 9002839860469435924516) (lf 2617434119)) (node (lf 31339370061833) (lf 6862873421732043227152) (lf 31339370061833) (lf 31339370061833)) (node (lf 13490512007) (lf 1117015860944044072) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 1098994320709419076) (lf 16040911015) (lf 16040911015))) (node (node (lf 711647915559436422) (lf 3244397) (lf 9003056036550084984874) (lf 711647915559436422)) (node (lf 12550856883) (lf 7822320286348798918672) (lf 12550856883) (lf 12550856883)) (node (lf 114912858300559) (lf 113263120072776) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958095) (lf 8560117987306438590472) (lf 1958095) (lf 1958095))) (node (node (lf 10671546503) (lf 954870333587488792) (lf 10671546503) (lf 10671546503)) (node (lf 66524816023577) (lf 8264979098121896673304) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777815) (lf 9150485886046581620800) (lf 1777815) (lf 1777815)) (node (lf 8121147449) (lf 8781532962685419290638) (lf 8121147449) (lf 8121147449))) (node (node (lf 10805829785) (lf 16913031292) (lf 10805829785) (lf 10805829785)) (node (lf 1564735) (lf 9150449838557864919070) (lf 1564735) (lf 1564735)) (node (lf 778319) (lf 1044951121959649300) (lf 778319) (lf 778319)) (node (lf 3318163) (lf 1071953479075741744) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134926082057) (lf 3293509) (lf 9003074047650059616292) (lf 40134926082057)) (node (lf 1053944578863022218) (lf 7600770206279531741200) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912455614601) (lf 7822239236948668891180) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241481) (lf 747685508200841224) (lf 15638241481) (lf 15638241481))) (node (node (lf 11879456911) (lf 3252619) (lf 9002857881465015205936) (lf 11879456911)) (node (lf 12685090981) (lf 7084261376612771282968) (lf 12685090981) (lf 12685090981)) (node (lf 53331750395977) (lf 138555109113976) (lf 53331750395977) (lf 53331750395977)) (node (lf 130857723101360) (lf 8707800026287440527368) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 101715094462601) (lf 1008895937332641822) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638710399027) (lf 9150503878454858579992) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120901705) (lf 8265060189303468556360) (lf 8120901705) (lf 8120901705)) (node (lf 1121530463204868280) (lf 6936714443421567451156) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 123708011454617) (lf 1008913531397734458) (lf 123708011454617) (lf 123708011454617)) (node (lf 1581121) (lf 11543085096) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 950356289404665892) (lf 942187) (lf 942187)) (node (lf 3457297) (lf 855787294031331388) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 6494001601647080685604) (lf 1597575)) (node (lf 1026915284114751620) (lf 927851485340483656) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 869299194305118384) (lf 900822184887795752) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258181) (lf 1098994318964588586) (lf 7047258181) (lf 7047258181))) (node (node (lf 1171595) (lf 3473749) (lf 8560145025396877279270) (lf 1171595)) (node (lf 12685025453) (lf 8264916043329066860560) (lf 12685025453) (lf 12685025453)) (node (lf 15772278987) (lf 8265069181109560524844) (lf 15772278987) (lf 15772278987)) (node (lf 68726792478797) (lf 8560027915313891016712) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12013756563) (lf 819744752043212816) (lf 9003074058645175894072) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 6862963498122637312024) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101206673) (lf 9298113876334496874550) (lf 15101206673) (lf 15101206673)) (node (lf 139104664576213) (lf 1044923084010487822) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12550660251) (lf 13087637548) (lf 12550660251) (lf 12550660251)) (node (lf 1548349) (lf 6715389548831227346974) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 9150593983432754987092) (lf 1810643) (lf 1810643)) (node (lf 139104664527069) (lf 792724804620124198) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11074084997) (lf 3244337) (lf 8781415881189735350308) (lf 11074084997)) (node (lf 31339370061863) (lf 1135023665269669972) (lf 31339370061863) (lf 31339370061863)) (node (lf 125908377215173) (lf 1117002666804314152) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 950373882933149752) (lf 16443547813) (lf 16443547813))) (node (node (lf 13758734481) (lf 3539297) (lf 7231970447087142141994) (lf 13758734481)) (node (lf 12953460909) (lf 7600896307069098344464) (lf 12953460909) (lf 12953460909)) (node (lf 15906480325) (lf 113262180548666) (lf 15906480325) (lf 15906480325)) (node (lf 16980484269) (lf 7674611221371986198536) (lf 16980484269) (lf 16980484269))) (node (node (lf 14295408773) (lf 1134996725959720976) (lf 8781713131959281877052) (lf 14295408773)) (node (lf 9076626847213796245654) (lf 7084369463003828371480) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834406036) (lf 9298077849736501100602) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986798647) (lf 6936777490517815869454) (lf 7986798647) (lf 7986798647))) (node (node (lf 10551960965571011592206) (lf 12886237248) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12685107373) (lf 9297978755151535980574) (lf 12685107373) (lf 12685107373)) (node (lf 8389369933) (lf 950357387439915022) (lf 8389369933) (lf 8389369933)) (node (lf 8389599297) (lf 936842191719497770) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 13355786375) (lf 3326269) (lf 8560136017098110894116) (lf 13355786375)) (node (lf 58827831877675) (lf 7600743184681767469072) (lf 58827831877675) (lf 58827831877675)) (node (lf 8486430125394151096454) (lf 102266124582956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 1099008065611399276) (lf 1908841) (lf 1908841))) (node (node (lf 927828394321764486) (lf 3162479) (lf 6936804530807277813808) (lf 927828394321764486)) (node (lf 16308986035) (lf 7600977371862391160848) (lf 16308986035) (lf 16308986035)) (node (lf 1071971074416656582) (lf 113263388508236) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16040960209) (lf 7674692286165279014920) (lf 16040960209) (lf 16040960209))) (node (node (lf 1253401) (lf 1134996726496591896) (lf 1253401) (lf 1253401)) (node (lf 11511308769138242289688) (lf 7527136356769936703512) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 2023623) (lf 9150503900445091135552) (lf 2023623) (lf 2023623)) (node (lf 8121032761) (lf 747685509006147604) (lf 8121032761) (lf 8121032761))) (node (node (lf 88521357598865) (lf 900827140072210486) (lf 88521357598865) (lf 88521357598865)) (node (lf 34638576148511) (lf 9150485867354883948574) (lf 34638576148511) (lf 34638576148511)) (node (lf 12986944728738600517712) (lf 116009483894820) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3547567) (lf 855781796473192498) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605869319544422404) (lf 3424585) (lf 6936768496512700645414) (lf 79791760605869319544422404)) (node (lf 59926672416811) (lf 9664004112) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107668906181) (lf 7600896322462261133356) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925227) (lf 828750301493657608) (lf 1925227) (lf 1925227))) (node (node (lf 97317584773263) (lf 3449251) (lf 8707718983484380266544) (lf 97317584773263)) (node (lf 16443187365) (lf 9150296712871999160344) (lf 16443187365) (lf 16443187365)) (node (lf 12396576851988690042896) (lf 7600896327959819272246) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986913395) (lf 8781695088973470040072) (lf 7986913395) (lf 7986913395))) (node (node (lf 119309428072601) (lf 1335336) (lf 119309428072601) (lf 119309428072601)) (node (lf 67624059232299) (lf 8265096191712208519192) (lf 67624059232299) (lf 67624059232299)) (node (lf 14564368585) (lf 9150512912042392404040) (lf 14564368585) (lf 14564368585)) (node (lf 16980599027) (lf 7231970434992514236436) (lf 16980599027) (lf 16980599027))) (node (node (lf 319523) (lf 900825483422728227) (lf 319523) (lf 319523)) (node (lf 35738356228145) (lf 954857684640038952) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990885) (lf 950357389050527782) (lf 1990885) (lf 1990885)) (node (lf 3227925) (lf 1062952876890751036) (lf 3227925) (lf 3227925)))))))
set_option maxRecDepth 524288 in
private def p32863 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b5447791e5022e2032477c701101b0b9476847df8fbe203210fc09d1daa150476f91ad1df60eb41028bff1ce646841728ed104061c0408b88ef0f962104169837b1d7e479c149821ea3cf18d437d51e58e2e04ac8edc7d711e523be8d68efb0a823b7c8d08ef70f32188c5ff8e7311a623ac38b852d0a623bbc2148641089a129447751a197fe39cc04e8ed50a823b7c8d68efb040a18ec10f829505ca3afc768820106f61c0408b82d32342211447b8834a38f1a0432386a90bf2234c48088c097ff027417e8ed48f471e8c2d187aa94db10a422648efa35a3bec2a08edf1dee1e6431186ae8fc31e1438647dd90ea1f4647288f0813b0eb476485411dbe10148d68efb008a2ffc14982a51d7e3bdc1008799013a39cc1788ed106f646848e383aa813b150476f804517fe0a948d68efb1dee1e6410d862305263afc34182011b6a36c43e8852d0a6214bc7778429089a129405f86ad11a61f2c41891a104ca0de41be837f013a026c775859d1cd23a1c45688af03961f843ee87f3102203ac0e18a6c8fa30eb476485411dbe10140228bff054a46b477d8ef70f32188c1498ebf0d0608048ed86a911a6235c3e587d110621ffc47782650e32000c00583590251476e8d68efb0a823b7c77b87990c461a0c1d68ec9239b1aa415a91e111a92ffe1d68205043e18d431d86fa8a8346b477d83ad1d9208146d9830305ee39cc76a80450546087c8cf86351dde3bd429882590eba2ffc2a08c008fab045c380820310de21d43e587d51082200447882d10e2a0d4409451ada35a473414991daa3c7018c11851e1920620f28efc22f23bb195477a51dba39a18fc1d68ec9040a087c18482ff05e600447398ed51da2101410191db0752215c3e591d310823abc18b91cea3b708141ba826ea39b18fc10291b11d7e08041d68ec9060a3b7c8e691a110620bfc3e58ed510ae10141d451cd9d7e0dec8e648dd8fb623728ecc901104d20ae3e8882a918b17e43ed88c4a327464c75f51d78d06098a8eac68b0d1a16ca8d0c279234146fe15a91bb904e240441d51b9870a46ea8d4c409056946861318683054a3bda3e6c90310650eb614d8205236246a4739863f1df60a6c3e6919f0c6a123c8df91a11daa3bd43ae86190bf6469c75f91d91dde00dc2138205045e08c402780631cd2026c1d691b91dd60cc476881170e02003438a91d50f910eb618a91a91ce618fc77d829b0f9a467c31a848f237e468476a8ef50eba18648ec83ad1dd60cc48eb51a7840a474c10f85fb0bfa469a8ecc29b040a08041018ebf1da2474c10f85fb0bfa08bc16b8270a3a7003c00882310c0a09ca8dcc379070246e476843ada35239cc14d919f1dde470c77d85310c52468476a8205008a087c31a863b1dea3bdc3ae91d3075a3b7c17591d79da21c048e787151082475648088ea875b39cc29886291daa0fe43cc871911de1f4442d83aca3a717ec3e68205062a08ba8e8c68f04e5473e08b82cca39b0bcc76851cb83360e628e4c63f2365471e8d78856a38b081410f47cd8f9a3bec8e1c63f053646ce10291b0a35b0c1476f47cd9d5e0a6c10287cd23663bd23e6d1ad1da20bac76f87930536468476a875d0c3a091c32587cd0ccd4706214804d0c8211228dfc52d0a623bbc8dec429009a190422547cd8536468476a875d0c3a46a473988c90f9a235447687190e2614b429885f71dde10a40268641089a129425f86a71ded46ee3478274a3730bac76f45418b021502401c8270f96231c33347d78fae200a8dbc29b236b08148d9c6352363011410f51af920220c28d6c1ff235239cc14d91a11daa045c380831705a221043e588eb233e3bbc31485310eb61c52421c903108512561018247062e12528d5c1091d0d46a60d68e86892b125400482d0a34f08c400c8272a34b15fc8d1c5cd0a7d21ce47b8872a34308148cf8eef2342004401680491ce60b9417f82f71da23bec76f8203022e1c04298812b0ff61f2c42082d306ea0dec1378ebea343467c7778205043e0bf417282ff05ee17f430c863b1ce63b4477d8edf1dee045c29882030e021e6438b88eb0f962104169837506f609c475f519f840a0134320821ea33b105c743519b91ae466647b881ea32f189c01a8216a32b1a640568274a3270e1476f48c38fa2230c2fc51918d2a09ca8c7c5c10afa179a8c6c20100aa08922f1c5550aa6178a8c5c7f301bf242440740dd81ba006406f4b0786aa0d2c1ab8b06967f0d3c1ac8b3ea3133b7c2038ed4a30f014c3258224a30b15440cc9183815a16ca8c0c6d50c2d178e2f187b30b5a137a8bfc5510b6522064748880a2fb161428d85e681a7034c23f517b848608dc74f51798b0e17a223fc195039911ce23f84730ac945de34b82728e0f15942d987070f0e185a3c6c78d0f16185a8bac45508ae08d224ac64b044d123e24a8553091d45ce34986910b6545c62c68188a2df065c0cc802aa2db16340c5516b916e19b6482889a8cd719b42f7866aa2d3126425551678aca1eb42d9516588a6126c28084e0a2c7114c27251618f121eda8afc49b0985457634a8276a2b705b41cbc80f1212201a0c6c26f04e6066c34b86990b65060e0c6855703050e561cb85b10729456634186a8a2af191c34286c8a2ab067c0e75153832a073a050c0a1014a16ca8a8c20106f2098a8a7c1fd0425) (ReplayFast.packedGroup 6 0x479c30b411585223afc13c802d1daa027474e8239022a2174734837f80aa07f41bf82250bde17cc108880d23750dfe0fe882710522404481881b106608442f891ba822b027474e823904f207f47758319053e3b7c08a890110360df6108837d041e189c77d837f1ded21768ce8e8701fe072c06e81fb0b8e179436b85e2823f239442e400385223afc13c802d1daa027474e81fd0cfe0a8414f8ef71dbe189c0018eaf0472084440d8901104e20c408f8eeb0f963be48dd8e6901ee454474351bb813609928a8c1cb0db203723e5c64d23e9085e32686c6823f0c6408f4003805a3b5404e8e9d053e3b7c1508ef70c4e19fc30282911d7e09e40fe9151042e000c8dc8eeb07f20de43e58266a373082c198822ea2a30a7c76f867f04f2027474e81fd1036240441891b904ce0dd48a851b9903e23dc42d802d1daa0a7c76f82a11dee181413c820b013639a4031823506623bac1fc837923631e541d551518cfe027474e81fd04ce0de4775833122a146ae13c802d1daa027474e81fd042e083c31082391dea47ec75751938b8214fa356c7950d5939ce0538272909b172c3d24115904e20c408f402d822a027474e802d1dee21341468283232521de00791bb01ad213604e8e9d1ce600b477b809d1d3a0ba477d862b022a0dd40fe8217103e23dc42d884d1d7e0e141c38edf1dd61e641fe83aa909b206c4808831005a3bdc04e8e9d022a0dd40fe91d6901b46bc40d402d822a20340cd802c901b1e2408a402d9b6613040164057916621da016c0570542082c8d8802c8fb7476440d402d813a3a7475f802d05022132016c80d005a3afc08a837500ae027474e81fd0dd61b8477a8ef90fb61a1440d89011062098a406c2e3101a026475f811506ea015c04e8e9d03fa3b7c14086eb0dc23bd477c868504ce20d447b881f0fb639ce01a82e71ce51f6e04e87db1d3946a60fe8216901b015c8d580c6898312d426085b2897b08f4757411580ae082c04e8e9d05c63b7c08a83fb85020a3475f8ef701461a3c4784115813a3a741748efb0c560b9c739803505c63b7c02b820b03fa085c40d8901104e20c41fd811505c20c5419083231dd63abc08f8ebf089b0a448f6411f86f2098c13085f3000e08a208ac09d1d3a07f43158035042e208447288010416045408f812b0052004c0108db30a5a14c4777844d101a3afa226c29111e246542fe8697089a12f42d9480d8a623bbc04e8e9d03fa18ac01a8217103e23dc46b880d0c72483a406c5311dde14b40148013013a3a74315844d101a129477b87990d061ab2478c29104e90fee02b82e71ce60b8c76f82e91df623c404e8e9d03fa18ac01a8217103e23dc46b83fb0eb23bd26d8c457005523c637e809d1d3a07f43158035042e208447288f10f261c4a1fdc09d1d3a18ac37286eb23dd0eb62138531086d015e764809d1d3a015c11b8eaf0646082c12791de80af3b2402b8db10646082c1168375013a3a740318e6905c63b7c1d6881b103e240447b883110b60fec75f809b23fd0fee04e8e9d050e0fea6d8c05706463b24105809d1d3a07f46d89151240646e43828efb0c560b8c1088edf103a240c41e91a8a37336c4105832322a209dc75f82e105c6006c76f8235075a191432b881b1df2240434288df0d8d454610586050c1a08d400d82e09b6b3be4775868522a136c6191820b0032008411a860705c1015e76480571202206c1d6884d85c63b7a343c20b013a3a7413c827b05123afc77b80a3237114be0d98e72875b027474e828706fa0ba477d437f8c6e027474e802d007200d47778e73085214e41d6437d83fa18ac10840579d5e3b241a282c70416027474e81fd104e20c417382e305d239cc76f8efb006a0a1c107881f11ee235c903920b1d7e48141bf837906fa48443c9809d1d3a07f401a820f10422394478862b1b6a36c490982650be617dc3438223044a1c4c38b80570e7a14bc18e859d109a24144575213813a3a7431581fd000e08942fa864b0e2e3bd4298862f1dde011c4065211813a3a743158ec9050e483e77b920d8f324562905c09d1d3a07f47648edf050e00d4107881f11ee235c315920d0d2a1a3c8f7d1ef241548360518276a4173bdc77c92098d021aa2903c09d1d3a07f476482871ce600d4107881f11ee216c7578375240a0fec75f52059062209c13182610be6001c11243fb86ea0e1c77583fb0751480e04e8e9d04f209ec13a8ebea403207c47b885b075147fe0fe827b04c147f62bf8564a3f71954103809d1d3a07f410b86190c4e18ac3168ef71df63bbc382842911eb1ad430b47db83fa188410b423380ce08ca3bbc7db11e91dbe3b785550eed47e615a8667107e232e47b88ca8343068c0d0802aa3ef018c11a51f58402209c4188225000e09928f9c40505691f2e41887cb23e3215c1d451ef8f323bda3e4c7c9001947b6051826ea3d7474477b51e98bee1aa28f3c7051df546ee0e58e86a363028c8e851ad81460eec0db81ab232a09d48d0c6970b653b46476890311912ffe8dd82ba91df06bc743480d8a5a14c4777854188520eb625f844c843f109c314853108710276102809d04f246c404e8279075a3b2410285fd0c763bdc13f828b1d7e3b7c05183bb04e902762a08edf235a3bec04e821f005a013477780491ce61e4c406484192022102406c5310c52)) (q (ReplayFast.packedGroup 6 0x49463be924f8e9e0fa43da51a58a4a4692926c58d030d492e29184310a65212e484884aa49316242f44bfd8b9a2ff2905c3cf0ba6066c90583010371491e3be87a7248b1b7c3d9524388a2228e48488a30a9d49063a4874d0c2d48fe1e18398a34714948d1523d8a3248ee2c285e4a47304dc91bc5d307a606e2449c8e9112548d63be87b4a46701cc0b6484d8e6a2132918c3c918e148be1b58182a45b0f241b58424a457147c2f5521787d61e2490b87b4a4530fc48aa43e7832a0f9a913c5290b654896050802aa4471dfc3d252218a1a139290fc7470ee148762e185130bc9486e33a921b0c2d482e1dc920aa4371ac43c087a0a43315c427e85dea42f158c90ac3e322a9464e2929192903321b440c52138b621e92427c8ff109d484645c880b91fe202a3a0c7450e82185a907c5d30f060f0c3d2520b8f061e92903c49b240b1b5c26f520387d6073c2d887b4a403051c1ef92009df3076c1f59152901f3be440752018aea17540c891dd038147fe3c387850c2d1f8629487e0a3f7175427b85dea3ef1e241f887baa3eb149429f4bf982922fe28f7c159235914ee292853aa3db174c8ef51eb8ba61e828f3c1f10bd147863be91df87a61e928eec39702d146ee0a28bf8a35b07648a9409782ae115c2b24095812a003c04b51ab8efa17143d248518cea2142392c71d0e5a185a38dc7430e361c943be9190a33b174c3d351918f66454636786d30c2d3bee2c781869df3242445a43e787ce05640e740d382ae034a777c1ed0b8e06e2404c56f0a462022435c8bd10d536d62c5867b0ee936ce2c3838898e3173c35e87a6980304dc0dc4bfd827206e21c4c1f3171504d61f78388825f04d4097802a97f7171c8bc4bf98bb20f6c0c881c09717171c2f4489b913621f6482887c913b23fc44e48098a6e05a444d890510112c0e3c4874311df0f943da48778b0e207a42ec14d030d216e32787b290a31d0c33786170f0e1b3c3d9483182a2061a413c71b0e4a185a40fc5c50bd11f2e407890910c51ab63a186878e5e196e2c087708cb315d42ef42138072084a2f7c57f0b9a14f2239c5c9087614f21fdc3570af605b21fcc0a323210e2e32d86590ac90e263c483858e9e1ed2176c61d0eb2199a119c2070cb608ca14bc63308e619f2016c2972359000e1c282ed005a3b5404e8e9d00063b24125881d120620f420582b4870b000c764809d1d3a0a1c3438ede86fb1a3c051829904e90d768f0881c863319548fb42ed805a3b5404e8e9d00063b24125837c813302ac2d9400384160c6400183fb10b5000e1058003063247b475f885b01323bdc1ae837d1036240417686e11df21a143e588271d5d0bb604c8ef706ba0df440d89011062027474e81fd1cd220cc2f7409986ba0df440d89011062027474e81fd0d060bb404c826485db000c1c482ed070a1a0c1ae837d10362404418809d1d3a07f48dd43898d06027474e862706ba0df440f88f711ae0e2a18cc35d05da000c04e8e9d03fa0dd41c383831d7e3b7c140837d1036207c48088f71062235c1c48ef70c4e1a0c1338099013639a418c838b894a1ab21c4c2ed070e3afc04e8e9d07063b7c140837506ba0df440d890110620e241c5800303fa36cc26082610132026c1c2c3191cd10d76176802d1daa027474e823904a63abc08a8ef4863303dc43b80c685db0bb404e8e9d11de3b7c1408ebf06ba0bb4001820b013a3a741c280a31dbe0a348f542ed86ba0b5c17683f706ba0dd45fd83b31dbe48041be42ed9dd6000c0168ed50416027474e885116060bb476f83f918e22ff418c885c9607000c7758851005a3b545fd8bfd17f20d2c1ee834918022e2c581814d0b1e06225fdc02d1daa082c04e8e9d0472217612991df1d5d214616b835c8be31a2c260452f8d1e09c21aeceeb0006082c2f8852f1d7e0d7476f83fb06f2317a1aec02d1daa027474e82531dea0d743758ef68be33bac001820b0be23afc428885b91de3b7a428c3fb06f22fea2f8c003041647b2297c003005a3b54105809d1d3a08e41388eaf0c0a17c21fdc09d07f63a721aec09d1d3a000c0168ed5041607f411c8eaf0caa2034734835d0be23afc341809b04ca20d447b881f232e14ba2f8c26f003208c21aec09d1d3a0a0c8f68ebe853f0c543ae835c80070a7c001411584160cc432a822e8007000c1488ebe8007000c016809d04f23abc76a8e9d04723b7c1be9189103e23dc42d827905423bdc3ca83b0800700b476a809d1d3a3b7c13c820b03fa000c1298ef50caa20348dc8e691dd6026c1fc837904c220c4480885707560a843ca8ef68007000c0af827906fa206c40e8901120620c442881150416027474e81fd0be208bc00d80630c0e195c1708e691df20dd404d868504d120ce34291ba822b00b476a831506620d6c1fc8eea80070454757800300c60a4475f8279053e17c476f482780c617c62f8837d10362404418820b046208b432b83311b69203632a91e28be300b476a820b013a3a7412991dd0461000e73482911d7e026c13c809d1d3a07f4001837d1036240441882650d061a1477b85ef8dc23be21bec09d1d3a07f41be4003805a3b5404e8e9d053e3b7c08a8eaf00060a4475f8279041607f41298ef50caa46e477583f906f2098441a883111ee240440f885723560eac01c82a11dde3bdc21486330f32) (ReplayFast.packedGroup 6 0x4b9a237c451019a4c0c43f846ea63716142f4531986020bec0dc528ba5164c0a98bc54d02d94c563be87a6a62701640475311819a2432987c3f1261b1e243da530b8f6a1ecc1eb86c5038a134c984c89310294c1e2d684c3008e112a3a5c74b05b61c32982c0a1018d153e2a7888108dd1b4624f86d109bd1f662e3923c889f148c249848f089e10bc3ec866d0a654b96303873888e311c444dc89b0a6505560aa92e4a607204c448890ca603171c97a52ffa4821eca97ec03b018e0064047525d8afe497226ed17309ba128a97dc14706a205b297cc45109a14bde15480f0a2f7056c8bd52f58b0e1792979c4310a6a4bc625492ef9112227a95cc0d301f202bc05b92b8a52316ec21892910a694bb60a0873890fb11ac43e84a8a5d7161c8f3c5c723cd054e0a9802aa5d3155c23f52e78b0a17b2972c2d902414b8e31e8448a5c317142f552df8b0e17b296ec5c70bd54b6e24c84d0a5b3166c26852d782a6048296ac65704694b4e2a191c106254b463be87b6a59f000c04e830ca56b18cc22452958b8215f42f2527d8f921fea91fc783247d49e61e98906a4d71b5c90dc77d0f651c7e38f87b2899f126426752198efa240a908c2d7067148262af8774a3af18cc22251d388a6122a8e7c5c10bd1465e1a69210a30f017c2b24443888614ea8c0c55f091545ee0aa802a967f19bc90d490d8bae4ad2484c689230124162c79294920749e493e418d84120632480c6470d8d21b6283886c91ff175490c48fd855649aa109c62d042523de30d92088a5f082429748f1841223c2476c355167d23a6120917a8407080c8e748e78492461a472c20123ad237e10491d291ab07f48cb41c38bb2070a110c1ff04410b5610182d485a3080c16842cf84060b3a169c20305a50b3610182cc844b07fc112422983fe08a2111c1ff04450996100826484c3080413042678402099a131c20104c509a61008268886b109c21a4437884e10da21cc427087108460fe821089a3175c26845378a4614da299c5230a65071e2ec81c6837f17640df41c58bb2071226ac5d709a9133e2eb84ce89a7175c269421583fa0852107c1fd041d1f3e47b87ce8fff23dc3ff47e791ee1f9a429c8f710a5234648188ec90e3240c4384859920621623fec9030ff92076481881c9183240c46a488991d222223fbc8e90fed229647f88a4916723fc47e48a9920a22a2442c905110922ae48488aa90c3218448648b190c2239a457c86111a121e643088788fdf22cc3f747eb91661faa42ac8e510a9200647288008bf324042fc47c992021f22456c90111bd17e646085f88b3b22c42ce48ab915a1672454c8af0b39153e454854e914f22ac2a748a5914e153a3ecc8a50a9d00363ec800c8fa71f4c00647cf8f9e0032113c1ff044d4b360a481c18bb20702965c5750bbf17542ef52c9832a075c0a681cea4ff163c93f52c783f248aa2f7c5250bdd087e01b821e8633081c18c4833840220ca739c2091ce5478e10391e287f308241fc5175840e45d28bbc20922ed4576104915c888b10a4222444b8852112a386c5290e1904862958120846b081c11a426f841209ba118c207046108be103822e845b081c11645438a4a150a29ec5250a79128e21684a2888f10a422344498852112222fc42b08bd09de104827684e308241384275841209d2139c20904e53a7604e8e9c85c3082c17043e783b60f9a8d3c77d24c91f863a487e086fb08241be480d840e20328cac20923290a3e14791a6a58b07a405b80af005604bc0a58184a587171c0f8922aa583162c33d8772a57f1ed43dc87870f0a1b4c42887250edd4af62c5867b25771d0c3ba453f8b02173429281410a7d4ae601592b782a611fa95ac1bf0b36134229fc72f0a7d48460a386598aea17540b692110cb147862e9872923c14ace33d876ca3df0fcc8f752b180760232957c11101294ab60a3831e90b71d3442d471f8e621c7c8a852ab8efa0e12954c77d0ba60f4c3d5c7ab25421e9a953c77d0f661df42e983d30f561e94952c72122a14a8e2e681b9027e04cc94d525d8b9a14940a0925ca5431ac4920529f8ca219f23d5c6b70e661eaa94ed237026204f494dc0af0055241e3be8c70917b09248114809869a051c404488b920e22f4445529988a245a494bc46d10fb21f444252958e860dbc949c7710eea1c744285291913611aa947c5d9028a0702946c07722b54a2e405816ca5131e043bf8616a50b16942d887a890ff23fc43f486b8d6e4a1240bc81710d61032943c07715314a163588616a507171491e4c9989d63262422c8f710894a063a3872906ca1dc293fc74706d21dd293ec6d70f661edc93dc74f07e90e161f98384a4f31b5c06a87b30abe488243dc88d10f514d62918534a4ef1a249205275911a1fca939c7430ee149c60a28168a4df08dc7e44eb580e205b2436c45324091fe607887f590da1fe20b2c16510161fd2751ceff1d4608f475a488d921222321dec783077a1ca43d251d180e201d4590416f841247420b2c16f0a8e05920f1c5c503c64922936c80b10cd49ae1588a9288e7149423952698aae158c3b8526784763b12932c7430f690cee283916286730ce42b1833aa4c71d3c91a52618b06061a92fc5230e2214da92ec7350a7d496e0ac83f322a549660a8836324af04dc0c3525589b60372929c2c30849))) (q (q (ReplayFast.packedGroup 6 0x1e9a9cec5ad0f6d2ef60a38bbc82a7055c0a945158b8614529cdc56d0aee2db2207c77d081d4e6699085e9272f15542ab9202a64316942d183eb26424e561f587b4a487175c92152a58b864a9228dc5850a3617b22a7c5d708a2153a207c7a5081e48d228ac5150bd54e4e2bd807325f54e36035848c892f125c0e3538b83360edc0dc44af8b7610c425752cd81c63c8a8eec14923ba4b329c3c5a30f694e1613d8289050e43129bbc281050643ca9bac11902b92dfe2b98b7ea6d701cc32c4b7f8ada15ec5bf5369890611d42b253678ca619442b25365970215d46cf52ef910a12b229bc5bb095a4bbc29b53118eb219aa983c20104f6084a97bc6bd0d7e031a29ac4310a690e661cc917707292ef60a28bbca5e710c49ae42618136098295fc5090bd54aa614c816ea54b144c2f544418f9a20f209fc441027e17ba943c7330f4549de94185c50a261af49838c70901f203c54f521f8b9e1af4261519180e24a1a75ac58b0cf6122a652c743257d328621e86b90985327e1cb932c992700440474c8186ce487a63fc56b25e5003643c800c918b0fac8d3406d918a01b40064c798d2a09ca227cc6103e6113a5d1c6ed0bc9125e98484d4889f31842278496964717543d1444fa4a2113a4d4c3591d69269e051827292331414271491780ba4ac22eac6eb0edd0ef62e983bc889f0f3c0ed93650efa321c2278b2716524dac5798b1d163e31c49968b2301be13ec45a8a9e889f4e041e785d30efa1e9c31b844f136626c495092a50f65113e634938d26ca321c9c083cf0ba61df43d3863703de076c390844f07ae17544b28967254246422eac77d18e217543d989172712037c45a8a9f09f6269c4d492a8922f245c48c92a88bab1b5c2ea8ba301be22d454f84fb09ea32525d1c145251e07140c880cd18fd175648b891922a1113e1e785d30efa1e9c3db844f0dc2107a227c77d0f6e1b5c1e78c710b6a076c1a28bf7089e2e8c5d2936709de4dda227c77d0f6e0f3c2e987a70dba1b7c63892350e76157c2aa85b50baa4e0431b870f03de076c0a28c79153e113c6408a92889f122c227804114d931e664393810e1e22d445b88b901be19b44598c790a661d84217866309164e12643d381079e174c3be87a70c6e066c1f29161073648d434482090ab64904641c42d0b6531ee31f8738892f125c6358c6f152f1ef463646db893621b224bcc6103b64d9436d8b2716522cb49b58af30b6a1d0c5818b1f03221dec24b938b24ee2c742c583e916421ee427e88ff0d8a1b5c45a8b25111a114406684d4892f16d42ea85231022037c45488b5092e2a7c47f84f5164221b459246db98c2076c9b286db06ce0fa44d18b9d18d21d0c3da87850f722c0c0f78a9318f62a5c640c4fd09ea2a6a54bca97153d31ee4d989b122a221445d4c72d0edd2a5e0a287b9116a22fc06f87f5152e06440df80cd153601cc1e392f695371b5c6454a97911a037c63d93110dae31fa4d1c74306ce36d236dcc6103b64d949c786db17522e9c9b39375174216d427e8073232e2fda36dcc611606268c6528ca10db6323463b8c810b722a6c99649a398c207bc54b89a318b92a861e3841e953f16d42ef49a398c22c0c1b685230bb22a7c2748aa103224cb440889a3136626c46548c8f267e16f43bd84f30aa622a464f84972409268e27484fd09f613d44d289a31912322c99f849b27252a8663d84fd19052a7e6308b03153e4cb406f88b51542324c65485b511fd2a8699680df116a16f42ef8c6a953f31ec6438c830b7a23fc45a80df270d2a6e06f88b511fd2a5e29185d916061d0c54f8aa1122e24649b48a99152e16d43bd8191265a204406f88a9116a125c2ef84e909e20db454d929327271b5c2a984dea7231b5c3dc538f8e860db46da538d8e524e029c5d32d16062c7a9c4d28f0322317a97bd2f7083d4e1e62e932d18bd4e165d08c73265a31ea9c1c0df265949de4a489470e862c0c58f932d163a0fa41b387b50f7249cc3ba87870f0a193c3188616990b47fc3d94c79a4a226dc4da8c7924ee0f5c1f292cd0322321293bd381079e1df42e987a70c6e48d493b87b6a7031df42e983cf0f494dfe31b86890c2d4df603883590cb14dee3c48398a657033499584d2a6f306440df537780e219648cb814526eb076c5cf5373819a06fa9b8c5d10b654dbe1f491ff0f694db64398434a6d707bc52845f1893a174426181a50be14da60f78a94a6cf07bc0ed8a6aa6cb4d94593857519414d962b7856916512a7e0f78a9ea6c701c48cb4a9d80e216e48cb46db83de2a7236cc6db0db2185a9b0c63908914d7e06692f8895f14cc97784aea6bb16ec8b492ef0a654d6e3bd88aaa6634cc40df535981be070a222c63d08894d5e0a78090a6ab1e243dd445388a6137a9a9c6d70f654a8635b92a0a6a31264455534f8aaa158c0c245178d7a145c37d534d808e111a9a5c563030d4d2602393478c7a112a9a2c6bd0efa47aa267c451099d4d0e3ae8ff2a68317448b781b8a6231144988515f8a0a457a99fc74325254cf63be933b8e861eca99cc64114d94cde27d85dea66b03340755333912622ea998c54d09a14cbe0238a6ca65b0f7c0c892cca657166c0df51cf8afa473a994c7830f4d4c9e2af84e6a64b011c224530390164c0a991c09f018d4c862b181cea63f162c95d531d8a32) (ReplayFast.packedGroup 6 0x436c8a0828120ed3ca67a68f2905023cd2a65d0b90eba436a05cc42b0a4e1592058c0b1017200aaa64c5fd0c0a19f2a63c14b02414d2e2aa934aa253082c103833ea24314c47bd4f7d9efa44842989128a98b016401d8090a987065c10582e10c2645baa60cdc10ac9226e29185bb115111ae2bb85bf08621c44041c89b08d50206040800101054d6e0c8935aa97f0c4c185870505c125b60dc83d1018d25ae4b5896d005552f60a78087030952ee0cd83bb180152e609c91a2a96f0f4c3d354b58b9a066c1dd94b3828206e229ac5c70afa05048fa41578b7614d208cc157023200aaa12c207284950661279418935315ec4d452b982164ae2054c5a101514a462b59290805b082401654a98af652a29bbc27b26ed4d965bf9364a5f715ec97d45398c7a14e29bac05b26e94e6e2bd939a8427029c13741fd83fa084a226c209089945f62e3917ca8f315f4a3c539983da51da0f3c1e727314bd62e292f481a7076406954b185be1f829e0c4e509c6116c9e054af832a075c0dc54ad8e9a1d248ff91510f6d47f629291fc89bb16cc054c0a909b945f60f8917c90bb075c42e54ab86260c2c3828738a9531cf41a88760a94f067c3c185cf0b65529621485cd149b050429e4a17949a1f043de8a16949b286c3e18a4ca947149c215858f0e861592a50ca110f822902a4fc3df137152460f783cf24a54dee0f783c7026e060c0828424a14707aca3b508d876e066c1f2937aa0e71734846502d85c20c3a758c3c508493a8e7588ea304920954816504b8ad615dc51e5029884a1bb42f54eff8b621e9a758ceff214608ec8394ea78a3a5242474cea7209623a4814824d1d6119660388658a93b0e342d9549b89f212baa4cd3f1054d525e293842b290f1d3ca4354818ba610b42939480945b13a475a921f144328b427684f7144128b651684f11439487e214842d243d42362c1908ca92b1df421685270ba6524e0ca85b2a5df16dc276849925de2a7aa48c4290856022c2c6848ca91f1434a46c42d08564812842c017003e024c28e808ca0973a9c765904b0476421275ac42908563ad2a45c191101d52262c7852708561d1ca43c1510ac952161b8858f24e5203e40781c0a90706544b854818f06066c2d9547f96060fa4170547d878e1082478c0a311e151ee28391d2a8f3170429e45398a72112aa3bc5c7249151d663380cd152551ce1b0822ea8e3003c00c80c68a83011c31c8540985f30cc6178711186951be1b59256a8db27544eb8616a8d7195431a91c5001e08c2a34c6951ce5519e137827100225172954c0a32551519610582090739518e386861691cf1a6c30b41ff83fe239a48bc105122d518602e808ca8bf181413953afa75e199a9eec04527b951762fe91c4a8b7028c137545981fe0372a2bc32728ab195411754538e020b4aa28c6310cf9513e0c8928ea89b18d4a25c03f2389512641187eb00f1511e2438090a88b2f542188bcea887466446a54418caa50fe02e8234a87b1a0c132543b8cae08baa1cc063045950de66580cd154d50d634086aaa8670174118543180ba08b2a17c05d285b1954118542b8fb65052a14c62b0e021c4aa13c8570f260ebaa12c231003e185aa11c0532821508602e941f8cae08c2113c053044d507607080dca83713ec27784f91af95066310864727620842a0bc6470cd1505602a9410a8271a043ca86a8a8231934112540f813e0362a06c1631631502e45a8a9e985b1dd43b8866f0e492a7e2b48a9e985730c461684ed1855502618b8c1aa80f0894a02c669280722bc41754018cae478a9ffc58f0ee94dd60b89374a7fb00c48a753fba3361aaa393c5810b961c9c29d46d58daa116426f53f9890218cc020844aa7ef07b498e533589de4cd29faca6d091912be2b584aea7e718bc31b876ca38f186c8e353f1814609da9f7c0410c66120422453d383d60dac210508d827214f276bced720a640a41228e9e9daf3b5c11c82511d613b5e76b823b211948c63be9230a74b0b0c9d24ea79d4e093c121825b1d213a9e9e98255047a3a9a9e9d3d31d294fb69f590c320be09ec87853eba7d609f4143903aa7d7412c14090aea7cf1b5c29086faa7c73a247d5823b1f2900f601e8092a7b70c4c91ac11b05c11e7e9c083cf0efa1edc91a93e70d124f6c2ad87330f3e4f4463893d90dc24e929edc3cf0efa1edc9ed93e7109a1b849f153e9847a090c82253e7879e4f963be919ca7c70fdc211841f06d6113a9f0c01d003e49029efd0a9208e0a0487553dd8c7647129edc3cf0efa174c9cf480f8ad2203a9ecc27926094f5e34a8270a7ab0a0c7b853d38492407a9e8c015002e49029e7c4d30b2b16542ef53cd8f6e1ee43a691fea7971bec26d86f2a7931b5c28686f8a78f0f5c36291608e3f1e9c38f87a4a5df4bbc45b53c58b9a4e2a2ccc8151126204c2ec80cd08a222942cc84d0a787168c2d2839aa783128401544738afe11ca9dfc68d0945124e2bf8492a77b048401553bb87d6108a9dcc043008e14f238fc77d25421c7a951d16f25454ede92087b8a76b027c06d536b89fa4daa9d9c5070dae1be2477c78911dd4ec633493af915e20929d6c1950ba206e29d5cfc71f960dec7d953a9833e074296bc28920694a6e05b929a833b067496b53a7832a06e29d2c1ef08454e8e334807d27431fac467539f8d7e)) (q (ReplayFast.packedGroup 6 0x1ed42d685a309ea13c449f894115ba32849b7449dab6207ac48187bd2b0e1274259cae31a7e2de468b932d1026202c4d48c48893b1ef4ad881eb2b0e240c24e8ab71696347c2da84b326fa306a259c4f509fa347436d8d12893b1ef4ad881eb2b0e240c24e877915d6157c90284b30e7a1ef42b985dd098e22a2575d5b103d6240c3de8751240e12cc436c50510d912ce259835115d62b146a485b50cb2309a575c191265a0f7c407881315d6202c4d48c54a40f1de439e87bd0ae61d4427485dd098e21b4454d5b716f921b62d686d70daa21b43dc84170dee1be435c867c898f176427a8ac515d6064499685231022204c45284c7115112763de95b103d6561c48195b30abe481424e84b396b60f7cada449d8abe481448187bd093a12cc90352058936141490252079a8a522c6cd44b386a215cc2598aeb1a9203340c8958b00e23152259ca9f116a22e406f880b265a53b224ec55f12061ef4274849d240e56da24ec4e912061ef427a84f1127e2b744a0855f0ab615542e881a50b66127425992410cee122aadbcae91a8a4cb4409880b13523142adacb5b14ce2e0c5be819109ea203aad9c7bd19e256c49a989030f6a0f5c3de81eb2b0e33b4ad9880f03223312ad9c4f5156556c63de95a78f86334a481c1ef0f861ef44818cd2aa4f14349024a0d8216042437d4903920607bcad74903894a549c0f7877d0ba61f0c1e995a712061e9c506869d25dd21361e9884cab5f1f0c953c77d0ba60f4c63887a71412281c953552787a61cd40a095270f453bd677a906d04764282912c55d029e4892ad6c7e122a152b6a5687b4ab573324ad4c4f7198d569e3be8a11141e550a481c77d0ba6523c48187ab2b4b066ca3255a385063ee25a3c0310c4e085229cc34b06ae2d1a025c04b0a7156861ee8cacab3f047c46c559d916220ba8fac53d25c647d2acdc14907ba0712accc287283148ae2e2922aa8470904a11529d816e4a72acbc20b04120e52acac45109d611b2ac9c7b329624542ac8c6390c6e14eaac7c895103206faac6d19f0625562e0a2915b037d562602c802aab0f05140a48b4aab0b00c410a558395d62b742188ae2ab0312e49a6545d808a028c149945d04e555fe67680cd1565462e8c581c2aafb1744a5d483186c620c2abdc5c72af30eec0cd81b8aaef0284251557580c6035aab1c4312ac6133a2f1c5e30dae14242d085a309be157c3d9557396a613ac5a744cf89d6133a92fc5bd24bd55c62ac85b2aadf0f7465c5359a6b2218aab6c0df2ad722349955569819a32faab3c51f0bd9558ea9b9562aacb10c4ab143bf877e06e2ab1c56d0b7614caab0c77d2a855566aac85b2aabf1b5c6744dc19c7e388c0738dc0a613033424c9308aabb0a4ca8143d587aa54f2aadc77d2aa70fd43da47338e661c8430b5309838a4c24aa955598f1253641cd95578d32128aaaac4ef22d1152e06684990b7e17640c883db0ef6070c2a488110a9622a2aa9c4ef09a14d7e27c849926bd55462ad87b2a32715f48c94db1885636c2aa7c4f901e155363f980eeaa4710bca3c53b98afa4ee4a914a0d8efa282c5069542aa971df449389292a85462e8c580ec8bc71b5c28492bf0bc617922a4c5d90a9155263a787b28a93126406684ef216206fc2a4954791522042945c4512515460e8c1818caa8b1fac03e554387a6174c3d392a7a5424a9a8d1c1410e6e468aaa0c0bb07f154fe9b4867caa7b1df49cf553b80ae10daa9cd15d2a3e06642d955379126227aa9ac38b046954ce1b5937aaa63003c063552f813e54b29d9d4ab27660c2aa96c05901ad2986589807514c1013602693388b3b22942ce552b879e10929edd3db061954a604f80d6aa4f17342a191a52a124c92a92c22d045e01941c555238afa464c9719478aa4306a42d9551f815a09da8fec45723f9537e1f294df0bd14ad623d92b4a4bf15b492f551d83361e241cd551b857e1092a8cc0cd09a1545e02c808caa2354447f955158bfa183439c551388261ed2a88cf7102c63a2a9c5d3c327154dce1489502a65f18f49974335828a4dca199c33506661592a69c5cd05fe534aa87c74f0f7154368ca80a30b66542e3c38274aa1318dc31c8542aa0f0e945ab535b8bb24d6aa82c3b707ca4e92a81c0a3018d09ae135839aaa031734a69d1a529a553fe31b8738a5ff1b5c97f4c9f993e3162a7ec45b09cd327e64f89a8a9f717342d954f9858607bc20e54f787d2108aa7ac711095d53ce1f28422a76717fc17052ff90da4ecc2d6849f0cee4bfaa78c3e522c1522e1ef948aa9df16842d781b8a9db2b144d48c26a9d7344c0398ab688ab115432e54e987d2107a9f3d3e70de505560cb8154a9cf0f9421054cba9964352a72c3e90841538e2d687b28f571b5c3be87ab0f6553861f2841e823306548a981d1013e046292ed25d0a82123aa6fc555261948be0f58137245d53762c6803b083a0d0408294db80ba02423fcc8bf09f61fe2a6cc78923060e6a969d2d323e949c61a89270a5a715fc96954d78db24d52a6ac3e5076e066c3c4839b03d604dc1b5934b083a028c9aa829118f1534e8e08542a58b52f496254d18f4e0a8491654cf840a0c2aa5cc58329714a768b7929ca99b003c00880d6a163126406681bf261213421fdc3db028a513c1cb83fa949b171c2be8a4ca0ef41349bb90b09e6b) (q (ReplayFast.packedGroup 6 0x51499380df116a12746bf8d9d0b7223fa24ec0df116a15d427a849d259616e46c553278322481c0df52d98b324a9e0d38cc2a5274c9c3dc416781be22d40b384fd093a2a7c6cd41679b02059c6c244738ae212720b3c4f5153d04ce21d813f08e615fc05a8123026636c49c68166893b13f4066849ca51701c460f52098aa64822483c4f509fa34d22ccc5990786241a903c0cd19d548061ee8cb6a3d713d461d940a89a70334ac784d292631e2499d45998f1224c40f4819b0ba2069c2cc91eb19ee1d0c99d86c5156624b467651eb8ba2066c3c48b4b126207ac0d387c123d63342496c7b507ae033427a892d0a8e1514985859b092d47ae3a1858f077604dc1b7891f25251276228849c987713d42a6490d89ea03342b888ff08a222d424e888d12192a2e5458073187547765478073187d24c605e85db037624c40fd5183893653f2498c78907ca24c43db50c98b7216d46d14d1f80e2347a7a2c67b091d352603b91969a3f0d340b64d1d8c7a130a689c01f004a10ac06b84e08a9b223406f80cd038a070c2a692d89a1305140e24d0786da107a680c58d292d337e3be83d30ba6550c3d38023002a4bda650d32f2b1931c633b8c7099070114aae4c7b8f12066c1cd918307f2156c9aa4c718ce2185a5a5c52719052bae36b890e954b0abc0764a5598f60c2a51ccac7146f13d46a949dba282432413f90f6937713f42788aca92671af428884c29263066c0d780c507f20e6a48fc20b299d2466400887492230abc1588bf6921f126c48c48b787d21d3c3dc86d30f6a0f1c1b094e9057e1b8437388b692070afca7048b78b5a168c2618429233e06b4189830b0c7a082c8ff4871897612d426f47ab90e22322398c1b10b65055609881548b2b4cac2a684d489cb126c2808452893b205406f8893116a165426841a7893a1df40d3819b07865204a329542834f12743be87c31206069c4f489eb2a85069e4818911121e12743be87c30ae6064495385b709f6177c45a88b701be19b499681a70f661b5c66541a78efa174c2ad855f0e9e1d243a689dd13b6341c95086d70f5647ac3db81a70e1e0f5c2d981c3093e032430b84e50e62141c68495651a05240e488890f093a174c48181eb079e247c65f89bb137a1eaa48fc79f07ae49442b9893101be22d4259891e92634cb4a278b2e923f1df463887a7123e4d4c66f491f8d621adca9e877d0ab6247a488c90f093a1df42e989030ae613d4066892d0ab624441e787a718e254f435b86b1123f4f4498249118ae612743be890f09ea0334496874f0f86244448f492d8f661ed436283d70bba070c2cb859b0bbe4ccc269491f93d627a43be85d30376554c95081af0f4d244648785730322244436dc4f50b6e177c45a80df111a1b6a488d5af0939243e24e89030f86243c6438aa6921f12743be85d312061f0c51b954b03d60f3c92887a727021e7c38783d7082e24b4498891f26a6244448792a0925b249449187ab157d247e2e9892d0b6e15cca27881301be22cc45a85df09d224c436b948d0df21eac32f94a9123d24c63be89331262550a496c77d18e224bc49687ab15bd28de24e877d120615cc51b81eb079e49443cf8c7107ae2aac2db84ed0bbe22d406f8a3914ae4cb452a4a39a89e2a9251bc49d12061f0caa544b38b6e4cda24ec49d12061ef42b981352b6207aca7895870d8a1b5c5598ced09ea033425985dd116a06fc454c5970bbd166624d9571240912ce06680df111a07149e3932a893b240c3de95b103d612742db8573096616623abc74f07d21ee2259c5b703222acc27d85df116a037c446932d09661b6e24c80cd266116665628b5b09f605149be8c26896712cc0a2958716fa131e3a783e9272112ce0e083d719721d3c9c88cec893b56c40f589030f7a15cc24e874f07d21ee436286d7098e2b8c69f8d91019a13d42ee84b2898f240c3a795b107d21ee436b86c50f7a131c67695b103d6240c3de8573156603342ee84b316b605140df932b0b2e164e44688b5259512ce0c888a9037d127624e95b103d6240c3de9587096656c40f589030f7a1d4443685931a3a2ba46a28b7d265a0504409847310164e4c6c045938f7a240cad881eb0ea221b451b95870ae6164c06687570e761b6c51c8d131a0216649bc4a39819a28e45ad8d3b00e6114498192fa947315cc996859915d64cb4409880b06a226a4900812308e631023abc7bd120656c40f595870ea221b451b8593019a15cc36d8a391a262d2c6808073032206fcac587570b3128e606686db2b6207ac3de857314722d6c1a88d3b00e64a2a51cc73d019a06ec3a8890310da07ac3de8573265a205406f8599112622d49e786c50f72105406e8a3906a22bae36d8b7294733d142888cdc8b2715cc2ec8ac5156e4cb439e814101be206423988b515ba177c2288593114d28de51b8a3890db48142af886c947315cc5748d4516fa13f40c88d8108e634741ef835102464772436c86d26a528de27a84f115ba1b6e0a08472893b56c40f589030f7a15cc24e874f07d21ee436286d70db6131c57184f51b211b6e67686db1153051459e46db8db62b146a48a9f2ada22d236dc191156603340df85dd902a037c44988b5279d131e1f4874f0f721b5c36987b50b5a168c27484c715d228e451b84fd26de32846c044c789d20fa43a787b90da6) (ReplayFast.packedGroup 6 0x8c214bc80d1e0a372c32a94730c4e08c402e80671cde1594018876b0dde0a5c7b68f6b08ca0394253843510e6225c27f86e51ee53ebe2d687b4805b21247d7802c89ff132c27f51e58e02045c8f254738aae0cb445b54518f221c4a7d7d4570caa08bc372950e9bc73eec7fb837707023ee2016c849005a1bac7d6402d909251447d2802d05f63ec2016c849236e3e0c3728faf0d02189ca288fa51bc6209446e87910d520a0c0164de3a36e3e0ca288fa52b9a00b67ce8de3005951468db8f83006a1b947d786eb1f5a189caeb4fbb86ee0dec7dd51e98d06099a424c1851ec63e7c424945506463f1c31a865523d219f42308de7062a0cb414b8fcf006e045c17f8fd92b8218a4298953b108d47a632a8de723d121267cf86551bce061442491e98ed60d9445bc233046a01942b248499ec63e1c01a8f9f0caa379c0c29451109208d41b9806502be22dc14b867d1f9e1864318862f1fb23f5429894731f8e0b8c7e5828d0f32235441088250fa223748f48716a8e70b1cae548498caa379c18a832d064e0c8c14b8fcd1f8e3f3c4248fd90c6219f423093691fa251cc7ea86dd0f7151ce3168035094e10d4437884104060ddc17d8fca909318b408b80350a621c04ae088471092210402b87771036087c21b871723521184352867d0c5e3f52a28cf9f0ca31954a3941858ca20614197822e9f530f1c2114325904614c4a9d41858ec619442af85630aaa3d7c7cf86eb1f5a51440c28e77005e1b947d786810dde3ea47d395b72bb23e0c31383250832575c7d243258c4e0dcc18a83251f42575c8d481171f4a206c17d88412b823ec2aecc29b233d56de2ad8279233e3e0c141828d1f3a00b47d24fa99f5239dc217862508ca129c24684350cfa015c31888db1f621e4435354519f3e04147af94510dca3ebaa28c7630ca256dc7d386eb1f5a189401b94510ec61944adb8fa70dd63eb420c8fa52bb23e0c15f944cabb3189401b95d7851a504c8cdd19b2351514616286eb0dde09e47d68fa90d02129c35588d710e610d410f846128a23ec2aeaca172ba7285452487bf148956de24095b6ab4f569cae98cf30f7e333aae9c7c10f7a3342ad3ccf72b4e33d2ae8cc0f2b9f30343de8c10a85750ac10a55cd85062352ae5cfcf1fb23f1c7b18fd50f22476aae4cd5509e63592ae3c01900220242ae2cfcb046e3e927bfc019002202327bbcf77006a00e47bf4f779eee00dc82d55c38302122404a4129822e04a2ae0c70105a156fe3158035042956f604d883301a21fbc41b54ed862e53b2417c239042909964178839000f08940038264ab7716c40ea520b83de482ca4841c582920712adcc6d724823212adbc6330cf948ce2bc9232ab6b16dc27d92caaa6f055ca9b84d0a8df15842a9946eab670fac3cf55b180b24ed2ad7c1d908fd563e0ca81d4ab1b12942968431269a3a129abc18726ae060a9e2c13903d64f12151c2a32369476e08b85310e0204a48ed8716aae304a448c8438aadb045c092556b804a005c063555980460054063554b893e139aaa3c4992a8d547e3de89d6a6df029c13b5355a6aa4dbaa7ecc0d055631aaa76d1d91082089c2fa82d0a40707840a68743240512ae21884aa838f06440a483df038d04660d68118a99f186c32584690cd153160bd808ca9873e3413d8fb8a97b1e24aac548b8e221d82a32c1db032a17340a083c703712bae6358aeb18d9502e3948b22a4730f3c0f585d30e521e942d89238a7a313a440753cf832a2d2a912c5b1032e48929e3c195264607329c9c6d726794e462e385e488b7137c271845b01ad4e3e63c801904614df62c78770a6f30154112536f9f0e3e2c12c8f9483a306540e85355a6aa093c1258ff0a6ab3f4c1298fc8a6a73e6c7ae85311f214d1634b8270a3a7174c3c183c30f4d049e93e81268a0314048e952df8e8645e496f85a3266f1b9c3d95331826a1d3c13b86970f654cae2b081cca64f18bc33e52d983ba4c7226ac4f518761354951c8b50a8d454e0ee9152a5331e243d94d1b88ce10d266bc28511c932fe1c3915c99630dc49ff4c4f8d3209ca575c99f133a1ef452ad56118dd22a652a830e8733066c05a80c50731070e0c883db03850da60a8874706d244a233cc71b2689177633c867323fd151e0e281c30a8e22a226ac8150bba224c2a284d48b2b033406f888d0a9a0f5c3dc86c50b2906fe3e08d4e826703842ed81bb02be07ec918813282cf007401180d68267057c2ed81bb01c207ec09981bf02cd110e3958581088504ce2ed81bb01c2057c0fd92310265292e0cd94c2815316bc05441578ad6055a483c0f3298922de2c694bc90db1a64a8f4599816e4a8a238c56b08e1165e3a7936e893b13ac94c41bf8e86481457586d726a6154c215845b0f721e1406b8415004621443ba41678376176c07081fb02664e3c0b384f509fa335a0b3c57501c206ec2ed81fb02664e3c0df80df116a177c2dc853f02cd06fe07081bb0bb607ec099938f0e8605142cc849d03224cb40df80cd116e32c224ec907197e051406681bf038a165c1eb92cb0f7222d4362956a826706ec2ed80e103f621b40d392d9264e037c45a8813101612742ba81450376176c07081fb0a2204cc2ef84f5116e346c68f8c4e826715d42dc90c9149604ca993c145264d127696c81bb0bb603840fd81a710da))))) (q (q (q (ReplayFast.packedGroup 6 0x211e0d9804507a60f1c17b88471ac23f241a38c48aac70c143c88fd8908f3d8c17583051f8e3f64a8081172b82211c02b821f24db4ce47e7487783e221da037d26d081901b6037806caa6f00ec0475281a502055a1e6c3cd273d537603984f301d551fe318881790b619f21a5c3db0696205c99654778b524cea1eac5d307a94ece71287991c554e7624c9536a6ef1dfc3a55293810a4a6a940c899111a133a912c743261948469ce9292a3db0ac4077516d8e864c3a8adc58f06de06227adc5770e224bca7acc40d0f9646ea7abc0732466102c07741d783ae5762426c77d109939b62e9877d09ba45b43d346938d26128a68dc14506a60222656c1f31f5131b60f991ce98d7155caef4c69829a3be219cc20b040e0ce2633c61f1a3531960cf878907e20e6a003c64d0d0a001a631cc63204e092477a4c63841a095477a4c5f83ae11fa401c803044931762798c5d0dce2ff47ac4c5d9eb63d5c2338e6c97fb39a42338f54973b3ecc7e582811f0d0f0635f83c09637576c3784a9389ee2a7a20ec2d707c248441ca830d051e107208ac1eb0229295600e802301b50efe0cd83be8ec31d845d583d9175922060a791868ec30f6cad0462b8c5656121eeccbb175e0f7c657431b87020c6c656434f98d60f741a78b1a8a071b5c99d434f83da0d3a1eecc6b069e1d84636858711024c040f881dd173a140c62e8c6107ba0d24549853f18d2295462f899f133a1d0c94c874328b21b3c36995dc94ab05140448bf691f30f4c8d545038ec231b43a3834f03ba2e740a281f115264c0427485c70b0e14fc940836518d231bc3b887750ade16f4387865f247a318c039846f2bce31942818c6691031d846d98c6c8ec30d3c0f9899f133a31843df8a548e1301cc1fd434fa54a0d3c8e78c6918ca4c74631843128ee2c6c2b7870918de1c44ab28899113e223444088f90b461d842f685550f661b1436b84cf18cd1d86284876091f3473c6348c65263a318c2189477163615bc2f592bf0ec3147c6338a9300e65652384d31d18c6473c6348c650b8a207c95f877d0bd6155463387b3248a1b143d0870f2ac50d3e5fd8c6c85b7100c7fb413f821203dc0e6413982724e149bb90a682734114830827f206504560a8836b24b248bc2aa94dc810f0d3c384813f16720c541ba808719e60454208841708261c7409c413fabda021c67981150e520fac5db8149062a104420b841319ea04fc7f442c78dca576a09fc375010e33cc08a8411082e104c1eb83a518d60af438e872f181a2abc6778089167204e65fe95d702960b82044c0710ade456ca274087810e2ce41f583e507d2330465a808905862aba044cbb7028a1d44af24087810e0fac5db40878ea2045420884170826273c4e68139181a198c66c858d010e04fc044813724b2061c8e1814b07ca4eca044c9cf139a174c09b858d0306061c0dc8089244904e61f48cb50e7a052416d81150e1e104420b841307ae273c4e6813919de15b43b088f910960c741638bfd826e470c18541398b0604e48398bfd0b9a060c0c38041244904fe09f916f17f9045620981150ede33cc20b91ed1fe21d647fa51ed882604543b782db19e5045615f8114a0af025473f4115a36a415c08a91ed057e31aa384c3e91969045682b8411082604543b78cf304d71d7c384411588261044186811520ae09ac189811b181a57c411c947f213557c62098411061a415c135831302364194a3fc75b28fd57be849823920b9415e2088413082e3fa42098411061a09ac18990570f2633d41f292512469415e2098411061a415c15f95eea8ff51fc67955ef98d60a0414690bb223e0e1c29751ed88260b6c679841123da2c8c67a51ed874a0d3e1f28cc085b70fa41a78cb484d70afc635826b0e0a1c2c16f91ed198109ae13584110826105c7f4426b85b632d41358cf3069f0d3c60647098eb644f2135c7050e12104c3b8937d0b162ce416d82df196a09acaf6c34d181947b61d291ed19e909ae6608cd91672104c2088c0d00ee0afc1618b2318d6025467a83a51da5068601581a104d557ae1f4874f0aca57a62d487b4abcf13e4238c43108e14a1e35b9286abcb2edc679932d1026202c4d48c0c892f114427980cd092d521665886312909516637195da82ff072ca2c417582fe05d42b242278062089c3ed914e914f11442bd854f114e1d7c3ef923289bb1df42e9819503ba207c2a885550aae1ecc26e847ea48f076c210488b87921714923479b91161e6a9e9c3c727a54c861f583c703b6065499081b9023304f408c55e3a5421b8490d55df8b8e577aa49c3f3292557862e385872bbf07742f455dd8e4a1db2aedc8510f0a4ceaaecc14d2baf04dc1b78efaa92705648a9516d832a1302043c14f010e45b277fc5d31dfd49de3be85d324361edc2ad874f29260fd268ec5130d7a17143d387a324ee16b468e43c18f060f043d346d18b0e1d0c3b645058a0a457c36886d52b9b1ae430b55cb8e5a18bc3b755b7856a20fc415941495af1d0c3dc48e78a4e14a42d385a911cd1f7631487dc94c32984545ca8b00ee01c456b4a6194c22db2a9dc63308953dce2538465086923961718fb491ab46bc47248498c4e00d419288d48fbb14c41d687dd0e310a5e29883ad0fba1c520c2c323045d00b60c28849236e00b47ae8f5f052e1bac7b84f6d80ce) (ReplayFast.packedGroup 6 0x3e2c38ac1051fe9140601d864b0cbe10bc13c8345048e1c548c68f0d013e241c02c9517018e16340d9885d0a020362467c03703663d7238ac62528091c4e3ae871685a7192c2338625052f50140ff41298d3a1eacad08045043e0a1413f8fcb0c4a09e48da91c31ffa400c1698f69006e1c4c7f482e51fba1c0409484610eb20a5a094c7590e0200dc29886250e2e1c5423388f31d021f5c0828129119b057c04a4713a00614c43ae871708c2119c74081050e251c5e01b8625075a0a5c02b85f5119e1992389d0030eba024404a805b00ba575ca5c8fa5092b091c62942d3850a09fc7e591c3200609e402291c50bf646d47fe82fd05e23fa47ee82d308c2119c7408105026e0252169c7010eba0a141518e8105a619ac12394331f490b4e380875d0c4a2324468945085471d74312803304ba0b4c21a86a50e263b44335421f8f5609e47c2821f08c2501c7de82a31f6e50a47dc828b1f661c5c17e8f608547501c7de8625043e11843d58f8505461eac7c2821f08c2501c7de862523923f1413c8fb9008a46d41458799238a3f047d985fb0eba1c5c7b082f11f6a1c0438988eb11e647644208057092a3e744668435000a00ccae08e79062a50fa466c7ab1f0a087c23094071f7a18948e48fc504f246d47e0875d1f721e64022828b1f661c5c7b082f11f6a1c0438987d1119a12942538fbf0cd6043412e80c71cf204dc7bf4717a36a3f0401b8716a39309e48e45429a80e3ef4312821f08c21eac1518f84875b00dc1d642a385460c0c01b8f60a80f1eac7c2884784f2467a151c303060a3d847e288470759087e3d58f8504f2087c8da8fc0843f087c73c87ab1f0a09e48cf8fbd0d3a119c15183091f8a0c0c17e8fb91f6e1e6412e87a318810a8e10f8e790f563e1413c919f1f7a119c01982a30e2e3d82423c3051f8a14c44234717a33e3ef431291c31f8a14c41d688750fa2211c7dc87990e321c5c3ae87011f6e0b947da484785d60bdc7da87d51f6d0a8e10f8e790f563e1413c8fb305163ee4151919f1f823ef418182f708ce096c7b08fb70306058c586421f8f563e1434e8279289a3f0430d88471f660a2c7dc8279060a3f14a268fc1233e3ef4175830305ee3ed47b08fb70e0200dc298875d0faa0a5c10f8463094a3efc083812a908f1eac7c28279007e512c31f86411f8a3ef408295c7012a031c0af8137094a3d8410f80370a62211a9eac05b02ee0232988c23d0c960154a0347ab85061eac73c82891f661a749a18279020a2d1e1e382c491cb00ec13c80951efe118424080c72a12129421a47ab841a2394ad182510d3a1eaca84803105060a247d98627168e2084411880100ae1fac7b98fbf2622319c3778fc0a6230944018934303664f540b18125025a0024218807e91cb1a7410687ab2a120a0c313828926860bec17c82e32ac64f54a808fb52b7e14c4380882110461f4402b87170d4a087a3d5c28305121a749a193110f5606cc9ea81631f6e239417d8fc491cb0a24141869d26864c443d581b327aa058c7db88e50d3a4d0c1448283262206cc9ea95bf10421f4440d8841022e570418a95d90f2250a2aecc69d26860a24141931103664f547d987ab02c63edc20c815f0ea20dcaa29c11728a54c460d995008f570a0c34e934326220a0c313869d008e00c43d58214aa030954128823b1f8200b47db47ab9042208c40087eb2bb21184096852d2a76111ca8084b90f55576603f800902495426a848f90ab473e2c1418fb6ab433e147cb82851f19558e7e282832035542680782831f794f569ea8f60aa033f041419014a98718cc8d2c047089246945365343a6860a34ad153439f860a047ff53398c96200a988c1b31ec149b63e08ace9feb1064162491992322e7617d8f9a923318743ac866490f3157c3b647ab88d23efa351d01508ce403a315d01b26864052192c3251fea1d7c80b43258eb61d647f842d38f5619aa12fc60d0d8506ae095827904be0b4c31586a3036e06ac19291d507a61b0a351cb9d04fa530a192c1b7064918ae6f3827b1bbd0c960d9862b0c720c947c8827b1f9d18ae7b1827b1eb90c9631b862f0c3209e401b86a31fb23e1c7e988791cf609543158467064921e629880370076031cae38f7f08c2057c1d68847923204b23bbc461011d1a8e0d995090c7218dc317861904f63e547cd9353155a0ab43bb8e7500761a8a3bbc03708ce0eb402b88cf26211a8e13c81b32a1218e431b827b26a62ab41568f9b0c5e3e5430c80c7013e3c340738f930dbe3e643ac86850c8e199c330c8c70bf322b436342d384be09e40958de51f663e141438fb9036606dc0d58f61006a475416986c30c3218bc31b86391f823f147de824f0a62085441088231002015c09683ad02be118423392fd1cf10b4e14383d31f71097e13c93dd025709e435188471f86080413e827b1ffe3e5c0d980451ee2031c182809f203654041758f2126723f9480781170e02109c3148531006e2ab409580e30ff62014745884110f21ddca2682d3075a1c5480a825f0cc217e2423c28b051209fc7c28fb9008a06cc7b083052a023f1431182eb1f6a211c35282f71f6e4ce47de8531006e1f5410f48479ec254047e2958526723ef2351cfb31faa0a0c1428f871f9601140d98f632ac6211c35182eb060a3f1c7ec950124da5616298803723c9)) (q (ReplayFast.packedGroup 6 0x13b464441bd8b6e177a0dbc593099d05a64da89b72ac104963e180a1936626c4ab0407b80a2119c03e93a10cd501e622d80dc805b304460187c11819003625c92b4800b1eac10f802d001a3e4400295a304fe3e1c34e95a104f202847c98125020a03dc73a8f0d00a203840d980bd1eba058c017816900f201ec12e84611f2a05c6319932482d306cc7ae802f02c61f943f687fd115e55b47c482ef1f36530c7ca875d08d20974335412984f20b12093c64b048e1f4a092c7ab043e00b434e95a104f209fc5a38f868143011c6ef810d09724ad40638f95036e06cc1dd8021014a027c0508f5d024e3c34230847d1cea058c017825d00a201fc3f287e90ffa2154096956d0a5a3e24997870b1f360a7c170402d800a003410f827f04f200b44238fcf1fda0c1480891b5201a1d74092900b021a0bac7f082c508220f241d9876f200a1e441c08d4e824b06cc13c827f1f9e46d48068045060a40447f6875d0c463dac8e282eb0bf63f843808117024a3a1438b8fa70c96091c094412584ba0492094c3170cce0b4442188c8824b1d7408b846902c600bc33588c90ffa0492016c00d043e0a1413c802c800b003410f827f050a1eac34e8279000a5684016d19f1ff1001617b802d000a3e1a093c44725c6464c8fa85210aa61b9c2734005800a3fd2068c565065e54d2067c64b024d001630d868301c2041407b810d1cea3c347c9809b00a200147cc84cb22ae04a406840059cea3c34234812b1f06014404d8ddd1bc2377c1a28657287608c418a832f06460cb419380671f123e3c2b283810ace09a441a8837108a232c3f387ef01a2033c26481bd123217d432482d51146001408b880702d201ea095c64b0492049e3349403231900b6341812705ee3e1c7ca84190dde3e4c17c802d00a60b1407080f71e1a026c3728f990c9a132c06886c9025322c43f8400d843e09fc3d58129001a05c409582f7006618943418f871f2a1bbc7c984a71ee6015c46d86a70f222e72095c17100d60034094821f0f5611e4ad18f950dfa060c7ae81630066109c09582ef1f12045c1aa87fb02490d562808f0d101a3e0c12294ec825709fc7c380330c4a04ac7b986ef1f2504ae21793531f363d740b1862502560d543c88b8286ab21d43e8878f07921c645b1835516251bf60d981288a03080404d80510f9111e60b8800d025210e40d98305202e3fc40198f6f02c608a41758fe2845314c43128228887309e48da4229822e476c352957082e30034094821f04fe1eac13c812702e208a48da8e88845309e4a268ff1060a405c18182eb1ede10e47f1417184f21eac10f827f0252003409386250d063e1c73a8f95020a00ec114848902e2545c0d9885d2a5d05c63d5800d1f2a087c3418625025209fc7c38229090e3e4c253846100760414217842704023c3404d847900b602340af817102a23d74a2080371f0610d402a886f10ea1f2440081171f120bbc9a9812c88f300343d58f95043e1a0c312812904fe3e1c11484891bbe11e42b293671e1a121c7c9803b020a1a743728f99099606cc7ae934b0e2e00dc7c188e50c9a21bc24ac8ad0d9108a601d8105084e080404889070036013c02e8f0d03663e0c04d8f5d006e1bbc3728f931f32132c32686c911c6238441587cf11861f3411481170dfa09a418a8f8906ea0b82093c2f71f0e1c5473a400d8252087c13f87ab04f2003423384630366049c17b8f87083214041624127801a119c2308129043e09fc3d581271eba39bc7b38f63007e470c082809501224d5c1758f75269601740a7858f1eca1d747af833f048e0c5c60c4127801a118c2338461025210bc213821f04fe1eac01b81271f0e39d4ad1850100761c4c7c482ef1f364d4c095875d012a02449ab805d0b1e12547c147d380aa200a389ce750e262334ab64713822e39d401d820110020244483804f1e1a026c3e9412b836e150a093c037001a119c2308129084e087c13f8201060a0bac0938fd91d1e3f9c01f81050122241c08b8095009e3c8c0af809b24fa55b2093c12905d600dc006846708c2109c10f827f040214c40958e7f1f923f6c01f81050122241c08b8095009e3c540af809b024d04ae09482eb001a118c233846102561d7429880450a0210e473e8091012a4d5c02e814f1df6160c24a8fa0887314c401b86250faa10e435295848a0304140868e86825714c401b800d08c6119c312821f04fe1a7473d8fd11f8e041c3ea812b094a10e2006c129043e09fc3d5800d1f0e0c1418182f71fb23d8c3898fc8801b04a410f800d0a011c5e082805d122e08d4048815124990a8e437884128a5003632f8625085e109c10091c306060bac17b8717020a03dc0868183119e123c151809b1cfe3fbc7b38fdb00660144006471784f22d1a006cf73022e0032151c2a31eea3a3c0b1825d16190a8e3ae87171cde3d9438082a2919f3c8c78287131e2919861248fa28a0304a410f87ab04f214047c188eb0cbe233c11886570cc1233e217800f00320174063810d1f26123c2538cd48cc318943418f9911a206cc7cc8647119e10bc21b935311e6198473a8f990c8e19a412e82fb1f1523ce0d98f5d0c8e245c0af85f90ff60bbcab68f8891a3234443748eb84f204a405e8b4691a322b448045018f56140473a82d384920b4a280c7ab043e04a413c81050a02) (ReplayFast.packedGroup 6 0x126444d899e925f24bc4ce8967247a2872497c967125d267e2a5853f15591b6e4cf91bb01be22d40c883db07ee26848f0815f1396009400f8a490aea06f451a80bd01b2250406686da837b13b40de46db9492038427a86db089e07ec51a8a2b0a223c724d0c99f237620543fb88131016272c2c385c72602479c27491e11282267491e8a2a933f47844be499d828a03347ab49678b0e48724b2c51d1d691fbe214842d0fdd25261f98025003e05648f780db2b1d251e2e3819b169524363c1890c9233144c90f490d833e2d2a47ac1f3106d23ce1e384290c260dac8398137115123ae06d8c5e91cb4d0cad048d187d61082366c15901711b2e2d485648be71b2c2f986cc91571aec47a461d8c3a119c1d6441d8bae1264455841c919f155c1c448cd9cf239f41bd8e809187027ca9893b490f70f2ca8d44d188a210c424c959510f61342458c8b1160a01cc60248b180e201d459a48a79d161e44747413b82764982445ce990482408a43ac5b309624c12421c72126ed20de2e394de822b0f1c08a441d910612b21d9c361076610722bbc0730aee0514237875f0e691f9e1f9950e8e6b03342798451028a4c0c91947298aaa0e2223cc585071107b62e2838903e607b2177d5df0aa20bba050c47901411c6e0e580dc810715ac21884eb08a2020a33cc15105ea0cfa239cfab04a63e0a227c0cd08e630ec95142eb853e438c845823720a10a7e14f9049047e409a14fc2390496420a0dbc2c3024b07bc21240a1853e028463083cf014231840db852d05d6113c0928425053e267c4ce8aeb0e362c8a175c29f0142318491c8aea8143028414f82eb23c20a7a32dc4ed101d0a7e14f8c6e843f13f440741b7853e31bc05081250efa06dc10f8735194626bc4d687c318c256cc5d385d3079e069c3d395e30849087e3be821f0b96477a10fc1b70142328c3e187e6836f02840928743267a1b14394865b26fa49cc4d789ad164e162c646867924d6325c10f81b71939200e0198c668fcf4e0463040a1853e0284654434f8d9e1a6a14fc29f069d17761f5924686730fa4a8786d30b2d0a7e54b87e7069e16e43e08c6110060a7c19c85dd07d61b9456b45dd92ca259c1634339867231843a181250eea162c2c0844f272e25944b38ba105862fdc53584fd1a922e7c1f48ca4867331843a1812515e621d43ba8581089e4e5a14fc803069e1f0463087430fce04940dd829f07d22b5c19c87b50d8a1e1441b894910ea17748a882c30dae1dbc590863d012a2944592947501ba317241bc7c118c20fa456b81bb0e8604946da82c30dca1b5c5fb809523221dd4a3a80dd0b02113c730429f90060d3c3e08c61160616e43f38125053e20dc3b792730b1621d40a28843271121d64a48947058d0a7e0dd8743024a0f5c56b8db505861b5c43a8b2114a22c9414f890c90eb06ec3a181251b6a0b0c36b86e517ee50ec04a919101ba51d47358e65048e398a41bc803069e1f046308b030fce20dc9c487e7069e200c41b81450f8231842dc88430e8604946da484381be22d4409880b0aea0b0c5fb919102da0d3463988ff152920de0dd87c118c22c0c3a18125163e210c14f81911b6a0b0c3ba8b2114a2160427e880f164d200e41b872f1005217600f802902ba02e2401c7e7069e1f0463081251005210e3b281251292251c99f4837869e1f0463081250fce1d0c32d8803889e1fc21a0c3e9068101be03792328bbb1d0c2c585dd0ee91ff64d989b112091f9e1a787e7152d1fc61e384248fdf174426147e78f82318409287e7120a1fb609b83c7123d1f9e3e08c610e86480c092937d0b1e2c0ca4b94a312ce2684a4f81431b6a06444d2872f135e203c27484f1291a26aa3d5c7432bb64ffa3d0c431093904963d08125069e31bc3e087aa8fab50eca3b95248fa73e0c1278faa8fa309347c147c9849e40923d5c36d18c106de2db81b6843f087c54d84f719291e868f081248e3f0c9ca1d47198aea1c5e0a38d1e824b04945754715845e50ec3a6921a853f2c740a48af284d318c439c86070cf905a603a84c8824b05a409283f727320dca092c12502d231841e385c70bd613a41c485670aae155498d9399239e2fdc95292c7257e025437e8269163a31dc6398c7523225632134cbf7053e328c6468ba70e7a09a214fc09517ee148c14f873d0e2a2c841348af28e2b1cf45fb814723221c5438b8a99191626a42ca88068e2f1cf45fb82698cc609a238acba1174a198c2a746fd832a4f1c02181b8853f2cac6488c9b00ee5632134c09517ee05241348b27151632746d3854e84d309a45288b2523a211ba134c52300ee153cac68c9483db155444585ea824b04940f681f318c107b6092816907ee07b41b941258dfa0a7c134877d0e26318409289b5136e550a389c4150f3d0a7e14f8c6103d62cac3de8b2884d32cb413481eb18c11c0627d93628dfb057c0b48373083610546568aea899316ecaf3416986c205a463087c309920d8c05083d317ee4a0c96180950efa498c8d582c5064e0bfca3f88e88cd74d64206416982d21326264836118c1192603885938322562a264c479053e09a223cc5db069d0f26289929487031e9c17d87a086ab175c2798073114d0bbe1e98e6c85d71f0c0b442d58b961df438f429f8f821efc653426999521f0c655421f843e13c464c421f991e))) (q (q (ReplayFast.packedGroup 6 0xd2e05c8025003e076c1a582c30a73036c237c3eb03a10d2e1e382f583b64eea0c7d0c1215a0a1c81c40b99382063c3e182f5031e11bc4e081d306960dfc4ad80b9085214743a791ef12f20fec03595d3091e486c2e9877d0dba52da05cc46f06960dfc17a89c103a602e41ed853912f102e6237834b06fe0bd40e980b90a734aacae940b988de02e42bf8a3b1382256c49b89791a36265205cc9c112b624dc0c783571396009400f874f0d9a02e44bc81fb01b20f6c0668f1506523c621a5c2f51a0211ba17ac18f08de27040e989cb0cf214e49fb8ea713c2265449b82b105ea25e41a595d3073e0e842e9953d136514e61bf89e112b614e433589370a3a0dd4214842b0f7e2924a4a89792ab60fec2aa938c8cd70f643df8a49292a0f544bc89b3032203341d082af0cd50dfe8be8429002e10ac00f85850a320dfa33cc18f0cb71f0c4e044d38b1a521a0c7c1d3138219e44e5846f148a1b6c4ae84d3147a10a42168a170ba61df4a4a8933169625ec518818f07b6051432d46db89a628f452285b50ad21634753893d09ea177c45a80df142e525ca4a89e3265a25ea33cc7d908dd134e2698a450b8248f2307c3db0322033433544d389a610a483944d3885210b44ae8575142e172c4998a31037a525445a897b01be46ea237c9c103a6272c00b8025003e134c30792c310220364237891907aa031a237d3990db60bac8258017003e4e6404784290cf224f44bd877909e601cc0a280cd0a262ff4237467986ae1efc33c4811804a007c0ee95df0aae267233cc017003e4e6404784291282290433c873512fa07749528e85086228d23bcc451146224f44bd84eb053d1b6e4ae87bf12c1192635f80a08c1f134c30792c31255183e0e98a2709a627044e587bf1456246426e83d5143a25d405084ef07b6064406682af2315173e42e894489a7074c4e989c10f86273a1bfc08d09190d062bd83590c910bae2be94a4853f06440a290b083c30fcc1c281592b75074e36d89c103a6252c0f085cf09a60a7c3a189cb06da182400f823109ea0d044eb8981153a26e214fc1e101c2074c00b801f0ef2023c4e584d309ea1d0c1ba860f004a18242ab881106da1dd417586dd0dca1b8c13b80db046221747648ef71daa027474e8eaf1d7e39a414f828906fd2176039807113190bae4e584f512aa038400b801f011e18244a286e50dc601d4118809d05d52046014801f0eae1ee41f5815c8ef31d0c2c580b903c203842c58429002e10ac6da867b27aa1242269c4d3139d1c0606d81d48b9f1d0c0f081d309a61b6c4e591a7267a0f5c36285cf142a256c92888c513c225e442e81470322162c24b8a248b9f4cf4362877d0e8607840e986db1396173c4e09251118a252c2db80170052009400f892d12d61c044b145cf93964cf4362877d0e861de450485cf125a520c5a54779a462271a33cc96100e628aa255cff71f763f7a19ec9651445078648e81e103de0f1c1b6925283c31b6c4e041d383c20f1c0e942f5829a0bd20e9c1e103a60cf409b81eb06e20dd40148613062a0b840c1830b061e51348e18eb0867b078419e856319610cf60f081eb2bad0bd6012801f11d507860e984ab09a61b6c4e58025003e24a40f08971029a23aa0f0ca1509ea10a40c8814907be203c8398a1083a7163c36d85270856074ca4389dc83a70dc4255858f002e007c33c81d303c205443a389a319020cf404882f503110786304801f130a08d43bc41d3804a007c0f0814d01b6074a3bcc92109a627844e580170052009400f80d912d6527c06684f51e863cb461d8245047e553233cc3710956134c4e580170052009400f83d70cf2278449084f52946158c0a68db512d6113c4ef467986e2163c00b8609003e05443a389a3190202441188679031112ae26986db139612ac1b8937a895721dc50a84f108521de450d8727142216d405e8a090932204444184aa9023223440884ce8ef31de405e8a0890ef3a9c502477989322854276842920e62844a51814d1d4e25c44d08a0489a74e6436d84d31b6657844b844d38db6272c497894325ea13a46d9895309a621dc49444d388521c9c50885bb028a12640c8854909a61de4362933a928736cc4a1494989d626824a1ca1b0322254c3bd85bf0a924bac4944549828a1522497c6db12ce36cc50448118d8a4cf236dc6db12964e644a1892f10221b6c4e5842912b6252424c899f1492152c49b8ea7144a13ac4d09073147526862df8523086215ac9ad8883113212a4299c7910a65267e1ba89a092931b6c408895b128624bc4e58a2f017a24dc066858f03220f6c1fb83750a4e10ac4cf9487132a29244f0834705620e8c335494390221b6c0eb95e112b524be40889790db64e644a14811925e25243e08375102226844be499f8b1e267a4d0c58f07ee267e293842b0e86521caad4811925e25243e083db032220444cf880f0286528a4cfc42b0a4e163ca43874307ee0dd4214955b20e629024a4c6db129524be3e086db292a258444dc14d29451b6e49787c10db6057c1fb9495102225244f3853f294216d444d8a2b1a92266a4cec0db08fd24be36d95e1139d226e214842b0b1619ec75a9085092120464e584f109d228b475a8a2a8db725a436d87c11396273c8dd88150fee204c405881103221dec2eb85870b8e4c048f384e9125e) (ReplayFast.packedGroup 6 0x1bc43a687491155127e36b88968783027caba41698862368a05cc17f0bc6072c07f817f082e1bac37786e5118a22e4a6683d7019223cc2d685af0942127ca9680d7003a018444b81fb0dde133c372865f055204dc8ad83bb26e60e7416b82df2532216cadc8c710aaa1cec8d18189068a02e40b48d9f1b421efc6b54169955a05a439383c110b902e605c81690e4e069c42ec7c30f7a2f62393c72709f60f040018b9900ea2f7a393d26d15e10f0627d83c101d905a667281a70f862f4205cc0b91b2636543df8d5c817323d405c81690e4e23ec336885d0f7e35520b4cd8718ae05a457640b9817221943c9886291eb362462c8aef09f201d400148659ae61c446b84863881a218c43280df0cda566c6888d2110ba348a479c1cb01fe1bbc37288bf02fd23ae2d187b2918b126c45fc09f08b522e68e9927b24d5225eaa483f484c71a1413147ed83fa0c6c897438f871e527227fc6cd08ca21cc44b84fe8cb71fb44e788b913a6547c45c89d30fda273c32d95b3004b005c2bf850d085a10ac012801f01ae1b5c27348b9802e4e4c00b857f0a1a1fb44e7842d0856009400f89d70dae139c56b80d707d61f044e0485d8e2255923f6c5e3002d1f76233843689b7027c07c84db00c6036a3bcc0370fb91d862b1947287bb1d841ee47278ada522a380c1f310f51b6e3149584810716ec041434f8f0e0d3a227c4f3089d1b363128f7285b7102416d46798e865212309c10f29890bae13f82ea8bb70dac3f645cf81e654ba1d6c6290759172e0f5946e8b93171495f44cf885a133a054c5a70151170615293dc815b02b4aab4595815a313a221c5c9088515fea4680168ae7523c00b4547a3c61814739453d8f12564a29cc6952a71068e0d194d889ab16ec63f44cf9a26005a249c5c5273d10a62e093b887c70504a6943c18fe61fdc06f88bb0a8d0ede20182b480ff058c03f43b3808e150425f849326c10c6e313914e85d7026ca1e429fa0a6092481041cf839e0a7c824824320d90a7e11e82372205073e8509083049e409a0dec5b30aba073a0cfc62727f903ee8048fe51f860c6c7d640b997d62fcc3888bf081132f543888bd6805348a42b191f6802f0f0429c82eb0a7200a405c829f034e52d429c950501f6184c05c87510c021ce4014829f034e06ec4e58025003e036400b86cd0111005e0148017003e06ec01280d901f6184c05c87510c021ce414f81a70ae614e44e584290766067c0de88b910160edc4a08a4112c2279c06692710a623c6a1dbc0b90f7a0a7e14f89ce802f54cc1f1853901f602e43a88601278a07ac1db8017004a04dc1b580c729560a6c21243e38a7207acabe43c1878203ec05c87512ba60a7e14f8538878303ec05c8751142d03eea408538805302e401484cf01f627dc1e085c7279e13544f5877d07c513561e0802901f6133c0f389f6899f0f0426781db242d133e26780fb290202e43a895d2899f0f0463583c107e2454a1f1c7bf13f903ee07d83c086971cf40a388a283cb14ec184853c833f1ef451a40fb81721d4401489cb085210b4293842b004a007c3e181e513d6285c0cf94a70f0624341f8930f0f6e28242e585550ac61b14276922903aa036c07d834b020212320f2c0b90f7a00a40f295b313f907961f1819f004a007c90b930f03ca158c38043c181720f044bc802912de15fc4bc8c870f8625c21e0c02912de0f04a40897c87830f044b887bf01710f0601488f512dd0ef62e7891486ff17141e040b9805226f414f80b9139d0cf60028fd4817300a44e9867901720cf449889bc867b271c4b28a21139614fc1bf888d116a06f454f857106790dfe3628965099e270a1a5ca051422133c9998a9e817319e44e9802913961de405c83bd0db616541a589f112de16dc1bf434b8d8a272c5818743261a0f5c26a834a8b2b165449889fc8b2b1654498896e8b2b16e4498837f89ea27c43a18595116a56d41bf88ff129e27ac4f7867b19610ef600f802501b21de42ed8029139610a4215885d0a42162c33d849100d61c9c1de896e8e4f10a439383bd09ea27c44f98a9f117e1fd499a485d88521c9c27a8eb510ba03347aa948113e227cc21889ee90bb52044b740b993a645b405c8029292a27f205cc0b9005245b442e48778b16124242ec7c113d5204615f8d068ef300a44928b03005224944948779002e009497b91d28ef31f044a046db819a25a233cc2eb0a7300a44de40b983b602e21bfc4f508521f0454f89fd0e4e27ca1a5c97d0f8225c2175c789085a149c0cd9370853f1e244a341d380e247b2014c02903a6274a0f6c361083d02e6012801f0a7102263de8940805302e40e989cb069600a40f6867903e64b0c9528017004a022415f80c6811318242e381f30db6184c1eb85eb09d21804175873906fe4b0c95283c7084a0d1433e877910220a7c4aa892b028a022214fc4510cc621744b08a35053e250242ec711202d20465568957019a0d023bcc98d1322263c7ad899a8db7171c0f985e90aaa17ac3dc86e7195919e633c89ce83db02e433c81ed139d19e6014834b0ae6547c4a580b9139606443cf923107ae4a3c06f88b5037a271a014c0b903a607ac1ba86130052180433c82e1078e04dc91788f30ba61df4a68944b06d652fa366c0cd1e4519e61f4811486970d2c4b4466b86c253a22bfc7bd12f9)) (q (ReplayFast.packedGroup 6 0xeb4230809502be04b2106c3a901fe0024707820d1c2e121c1088094841b0ea416880ff0a4a4fe470a80091c1e023c1068529088a382c153849f1b76039c55685311c3e1d9c35f8738893f03fc01d83a90012383c1089516888b023c13c80ff0a4a4fe470a80390c5a46a441288dd1c2a09e41508e1b094e50d43728e1c87530ea407f42d181fe0ea4168438188c20252168c0ff0a4a4fe470a862f0c62386c70f80091c1e023c13c8de502f606b404a8dcd08c2212207fc5a70ab2167c2a88da905a20e0470b80ff1b76039424f84450c5e18cc70d84c31c2a1234253846515a511161688da9088a08ec6fe8655040e136c70586eb0dca239a222c49f0702385c6d480ff1b76039402885590b4e13842228031041e2a24546882309e2551224fc08f09b60b0470540ff89b6382c07f8da905a2136c705880d1bfa08ec018820f104a237441180570702385c04782790b52169c29485270a4a156437586e51c36387426f869b0c4e1b34a1a8a5518e2385425291d687030b4426d86ef1c150b466d48e19093e38646d4803104aa083c41288af0c420e0470b82d1282e38721c0c3811b5200c412a820f104a22bc31084db1c16023c0728dbb0542386ca6785e085a3136c16843819b5200c412a820f10461fac1c08e1d0cce01f402880531b7650046fe4667893e36a21c0c0091c1e36a4018862104aa083c41187eb104a22bc3338e170c8e0e02333c46900fa01440298dbb0bc337f48f186450cd1136e6d48031011e09e4126820f103a20f426d8e1701d20ada26dcda909b6127c2f044db9b52136c2f0ce190dc638646d486671c39136e1268031041e208c3f5835f1b762094457862109b512de3258668888b36a422285e11c32127c6d484450bc238643108e0b096e00c4126820f104a22bc41187eb06be36ec26dc6690c96191c6fe84db1c39178670584b70bc2199e018824d041e207441e881b23b2023c13c80091c1e508c1db8dfd28ae384a2f0c6e31c3912de2cf85510bc911162f08da8870316a429485250b3e19a433382ed08c2119c3a88e1f1c2a18f42228739096e0e022f0c031105e386412a820f104a23744178e190bc2386c313808f04f20024707859f0aa217943738e1d282623dc708879105f6387a417c59f0aa21bbc2f2420f811e09e4107449f8a4a127a309c6131bc91eb6193943081ff03fc6f243838eb211a46c5408f8b520e0c04786c58ab61b843d945e18b3e15445d143838142178403f8e10856704246f2421182f63792047ce0b00fe384414380a0801300246fe807f1c221b147058405050e092c0478211103a20f41598e0b044220346dd422181c2038c0738da91c2e00ec02e944684231b14705824b00fe3844143820f042208843138e1a811f1b14705807f1c220a1c106808f054e0282047c08f1bc9088629280390f59023e2928541070636a470c8e15001237f402e86c51c16092c03f8e11050e1884108882110aa00ec08181ad1b9a20bc230808f02be0882417c6c51c16092c03f8e11050e1884108882300ae00246fe82070a52149cacc83ad1c3a387c32b937e870738643628e0b00fe384414385250706119c3d6c5411c291b160048dfd0d8a3874a108da904a201fc70884070dc21eb42ac855d0aa257aca1d47ad9c2216a42cf8e1b0f4e1e5461a46c58d8a17d62d49550893f118423384691c2a560470b43838062092c10788230fd600246fe941906be3874a008dba86bf0144071807c8447119c61f42218ebe102c1af407f835e3792004c525118a218c03f800901723792004c82f00120c5c70688630a520c5429582e1070638441ba8821023e088a03fc07f04420ea60818de484433794417886300120c5c7068529062a14ac17083831c220dd4410811f0442088e7058405050e0ea2110c82f10c6002418b8e0d0a520c5429582e1070638441ba8821023e105c11182c480ff08e4417807f1c2a00e46dd942b1c3a01546d4822101ca038c70b82d18dce382a111c27905421eb470d4221893e22fa004c82f103621048ec8239001236a402982208013088c11085f5001201541688dbb1c1a082c42e407f904a22bc41187eb0472149402388f31c324fe4a9d8da908c200c4029807f117d23ce29280470c9619a433384610eba4d1c70f482f905e1494462c62d0c4e38542a08e1a905f20bc01a88bf9b9a22e60d68de490cb4fe46d448638ab657a242ec03b0a4e14ac04f95888f5b101c8d845e1851a0a0470d45839baa058c6d744ff9b9e058c6d5449f847600c40b19449105d0fbe11d817e8657039425384fe82ff1934a0a959d0d9102e60e58417017203fc24f925507ea4a642ad878902fe135c0cd8730837f1494a7d40b987de072c20b80ff02fe127c28480b909ae495493b87512b4d02e60bf849f09b2072c07f925509d202e420b80c90bc21ecc94c921b07ea14242d481fb24fe521c2c1832b19a233cc42e88b501be070c0df45e182fe127c26b81cb09d2105c064855b0e8649ec3a787ad033616cc2f085d30b9a0cac6688cf310ba22d406f959b0f82349242ec7c1153e368a42dc56b24950cae5eb8bf10f822fd2194c32906561b2a3d8cd551aae069c5e7472789f213dc57644cf9b161f046c344a18abe1ec426f449f81fe072c05c841702fe127c2d687af117d127e267849f0776569416286d70f66) (q (ReplayFast.packedGroup 6 0x4e141469076927b02ec2e9920b079e24ca43cc55310f10ee61dc932890b716ec42d49338a5e4d143d3492f8c5a50aa496c92d209e42d413d90de925b24b48528287206124b6140827d208524ae80e901f04fa408a494c92920f609ec83f4929850e0a0483c491d8856247400b41cf89da073a492c1ef05860d84a9549218c6a18ec9e5491d8a1a1382486c0051fe523d647a890c923300147e1490d921a411a48ad3670cf9243687f8283215123d647a906b04f6434247ac27f25ad135624c84d491e717ec972447391e611cc7d148f391e63fc411c8f9491e708f41238f8a91b34f8c11e82491ce923160c3814b297d22fe54887bd151d22e618594bf0372006c52546ab85220e6a255c4ab1bc61aac1bc8fb490ff0dac04a48658b5a1ebc273470d85be1c32431cc230f7a3092402c8dd100921563e08c129093208c583884890a742ec3ac90b690930d4c1a38b48905f162c3a192b288db15e443f880b262e11b2053c0a701b5209641280e701d23982412ce7b01ca3c42411c82316162c1c58b48239046304c1a88c3290470d245838c18904336d42c582fb0ed91f5e3108255229d1cae07b93b48d9b082465f9462888309fc07182eb08820ada2b4d36516fe15a42b78b848d5f3b9c3c88ee28d57378c7ee469b8f0a1e1c8a893b68ccf1ef45cb46138f5e1bca181c3031d5514ee2c0853b0e561db22f0c4f11a9114ee31986310a75149e3ab8d2289b70da44f244b78abe1ee224fc013012111f616080a0888b015499c4303860642521d5c5a30bd10ea6153813901410d6e763824921e10c0e12a902285ef189c8cd86aa85db05ec04a42b38c0a478a111c2231cb50a566ec8e5f0a623952111ce5f0eba390a110c295014108663c886a8842337e41278e4a841f1e6472e420d8486023a0c5c21b0141047e41a884528a501fe10c80a0806b1e646d7400980fe22e4108811f1c2200d470585a90b3e083470d828b0316383c2028c610f4e00d470580091bea0814293852b186a096411f82571c3237f46d4805d10ba02c46dd822115a1062e6e6820d1c3600d47058e11051600246fa82e51c1a0bfc70f80a10012062c6fa420d801217046fa411f801237d42e08dcd001237d410782f31c3e0fdc1068e0f04460acc08f8e150a6216a4292859f0f5233c208fc0091bea0bcc70f8e11006a382c29485250a5601342a084a51c360a2c31186af11ae2364429811f07560dd4170831506b6096412b88651c310ace70f8e0f006a382c0048df5040a16a4292855b0b3e15440b18da91bca21740818dbb056638548de854127f211f43d48e190ee6385c3ae80e715e10ace6f281631b52040c0af8e1f001237d402280351c1616a4292859f0a620acc3d4808d18aa017411f8dfc856700d470580091bea08140b18da910ba36ec6f281030a4a14c455680e71c2e057c15284bb289a4bf470c84610eba1de2111ce1f0f263842107c20f042338440048df50b821e5470d420f801237d42d4859f0b821e9c6e6820d1c1e00d470585290a4a156c2ae855111521dd4107942f1b52062412b940c841f383470780351c16156c2ae8dfd067e08fca04420d801237d417282ff1c1a387c01a8e0b1c2200246fa85c11c360a2c3cc80a10317149436d8e15018a0132096c7930db5044611f8317182503fe2ae8551031206b40c54035801237d414d80091bea470c01a8e1f01fe00246fa80491c3e36a42ac855b0aa2467c17e91c51c2a383c31a8e190ee612443ae825d044503fe0048df501fe46d470c40ff9b9a00246fa80ff1c1e467c70a8531006a36a401785250ab2154432f846709223234088815f0b82386c17282291c1904462ac8551006a197c2488da90a4a0acc53040ff806a37342ae8551068a062401a8da902c600246fa8525233e38542988b13048a09746fe946b1c3100d607f8e0f001237d42d4855b0b3e154409683091c3e00d4a25944d060617ec31d8e190ee638443d48e1b0eba1e640888c5a825b00246fa829b1b9a03fc70780091bea14942ad8551289651348cf85fb0c7e386470a8e1f0ee614c43ae8c530223091ca198dfc81ff00246fa82ff1c3e0bf46e680352896467c31d82f705ca385470d8e111c1a01063cc86da806b002414d8df4801322fc6f28035041a386431080ff0012383c0bd8041021e025423081111bfa08f432593b1041d044607f80091c1e05ec48b40418012383c07f817b008236ec01a820d1c32382c127803b0206083c40d91d9011e51846fe408f8c964de2020c0411bca002470780ff02f603cc02c820d0aa23dfc04a947b01b501060048e0f01fe023c70f8059006a1494020934708c2184c1068e190c42382c127820f104a0ea445785e0811f04b40478279006a083470c86212352208c02b80ff042238541d684631c2e04446f2421181fe023c293852b075237f4103805d016104b60478279006a083470c862123522094457812d1c2a08441768dfc8753083470c864b047a03fc0208825115e206c8ec852526f236ec1d4844b08c20b421d4c60310b90bb61068e190c9608f4176421181fe01040048e0f00ba084404642d18c4208f425b412d811e09e401a820d1c3218848d4882300ae208440080ff0a6204b2106c0ff011e09e40048e0f0a4a4fe470a80390c5a0ea445c8dcd041a0bec70f85312352208c02b87d7025b) (ReplayFast.packedGroup 6 0xada54fc3a928aa028c9984219a1e643d487b868104311c6e13c83a9101a41fc81190971c06067c40e883d076e423c7d282a781f21c6c26b81b1034a0e3c153431981464cc418c4a9d807604149ea4a9b8d2a232614889a681fb016407e42d180ba22ba000c6210c960b4446388c923b220741128001229d2a66019861f06be4e84a0b4a97865e1592068d3d5012211dc24280d0915f00ec08394468cd3174c8e9893284cb192c33488af04c91b26a11959d0d910ade07182b6853b18ec14e944a81fb03f40484a95807e01640484a8f8c724c9245bc763116d2a2e13c80c694d700eca8b40978b16025a52ccae509d62b624cfc6d7133d29462e2931494972aec03b8a80949329645ae8075161528f6554807714fd28eea1b8bae946b01dc56c4a3194c601d45b749af97c626bc5f642a7854e526443691a081f7001407d4a2fa88a2f42516c0051ee128ae6968d2f0e2234c2513c0051ffd097e2ff825e944b28945418077158d289603980711851288e066955e94430abc53f4a1d8d0a014c3268225143756743634229806e08a250bc75d21e1224e4498814942b01cc03a8b088d93193436442278476089a508d4812ac127be01b89ee9413250c9e0484987ee2122195c03306551f7630f87dc8ec315743b047d7811e48623c5c0310fad1c363c5870c801b011c0064a058da61b3c36b80170c2d27f699e86cf0da64e4c00b88268dfb076c37e4505893614124f9c4612b1927c64a18b1a93df18a48ed434b8af60d2a4f5c6212621279e0358c6293c713ac7ad49e1899605fa449c893138d277e3a4955293bb481c5dc49d7938e49d4a6e49c78932271a4e9d5e30dda15fa4e7c42b085a24f2286c0170a1a250a4e5c5810ed9271e27592f8938713dc6a444e189c2005a4e0c6c1014113462b584eb09a126f62eb9350934b1694909497b8e8230b23e5c7cb12f5100620089a493731144275939c936f13e46ca40bf817e02824dad13320ba08f484945638aae158c3b649b38aca0e2c7b649b188a213ac44692da935f10c45ef497b855625ea4d6c45109d64a424d5c7c115d9100620584011f9926967e484031fd5268e7b48ff90a62400a4d0c78726dd267e43287b2933b0fc48b0499b8216123246cc8d91f49263e4c78fe892830a9c4a0436986d252244824991a7a215fa4c7c40b1f9526363e08b14930b051c9b5495992b21f044af474b86ca1dbc337867510a247fc3a54981aae62d424bed3f1075125ee1a3840c92eb47fc99d49718b161db24b7c5ad26750dfe1bf80a081df01cc27980ee92d705940754969846e41724b2c8150fee03aa4aac36129c91a6e34d94ac92a74d1499d438587e61a6c1c2494b8d66573249ec4e7002d204659f876e878b0f14408492b8e821592494c5c703ba17aa2bbc4f30aed249611e8ea8922702b41c748bda382079239dc1f32549145e1028207091e23a4256c913131613f44c943cf917a3a6206ac6d703b203520fac7c313f1035606a850d09c648842d7932a811f0b0c04781f5245907fe2d2839c831f063c0ff828112a507fe4aa905c811f02ec1e7808f008a4a1c8e2408f811e1cec0f782c31f0d023e39d894b058624f449280a127da0fdc070896503fe041c07986f91e4a50ec4958243011d07fe4b282c3127a252c05093ed0e760fdc0708e9303fe252c161893d124a02849f689650e763a4c12d851702721adc494892b12d21a7449282c309d2147c28e850d0dbe042c2128423068a0f5c2564965858624f44a5892501424fb439d83f701c209f44b28e9903fe24ac4b5810b1f1925ae1618969a8761be20ffc25b17fe07fa4b2c2c327da0fdc0708103020e03cc21284230df23c9c38f892b27d2023e5ff808e92531184992892904fa416c231846720ba041c74c4929a06e118c233818f020e3a4a39dc93d0586252c05081390d6e4fb428b873b050e09ec4948461264a42fc2318467031e041c75d4929924a252c050873b04f60a1c161893d27da24a428e86f912e2093c31080e105a2231c8ec808f1e5e03cc75d803112d524a64a582c3127a249405093ed0e76093c13d82870c4204e435b851701c24c9485f803912ca1be4a1d892912d60b4475d88c701e647640478f2e92cb042c7dc473b92960b0c49e892501424fb431081390d6e1a7428b80e112ca25a44b1803112de13a428f851d0a1a1b7c0859325084a108c1a283d70e76119c4b584ac8e7743b414090aa895b30f461c8b0d186e305424c85b7028e12b4441884b063e1cec90d496f858624f4492894b014225a44b1803127da259431081390d6e145c07086f912de25ac4b8d43b125125be230846908ce4c94880496b80a6192c9d14969924a24f416193ed12ca04e435b85170206041c079842508461be438f89291f6618841408f3912a6033c2308463264a43b24b2c2c3047a0954494943112c73b1c1408eb692c3154c2aa865c80f700cc03d495d823a057248ec42d1239256e3ac877892af302c9778c06929746d44a5949092ab063c13e904892a7430413d90ee92970b0c49e80a112961c4c4a2494b8e2602844a982c3127a252a4a9c2c3127a0a0414387131f65253e4a2894b05020a1c7d9494b9f0e251e13e8f84928b3e347dc827b1f95250e215842d09be005a4a0c0a1027304e44a0894304fa0a2c81e4943a09a0a1481749418272)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ac20f81db035a0f5c0fe867b077a576a108cebb1dc60bac73341fd8e02195433e833b0bde067e5c68a7f181a30248f58c0a829710c476e406b9da63d0488984412169014e8618ee1227211047a54039875201ac01c8e25153100e60cf806b05a201ac0fe90ef033e0edc13c90f321ea1a048228053029641fc9f490f127de43b401c84a705ed052e0cf803b0752028c0fe894300d63894822805304120174a17808d012200ac8b790f10b1a04bca63814b04a654d419190de83fb067c035904500a607f483f93e9047243c486f88af00b217ca0fec06b033e38948228053285e0344878825321bd067e029806b208a07f413c819f07523b1c11d907f04aa43c412890df28ae195440686f7096224f471280a31f961c6c31986c883fb2bb40cfc06b21ea0ea482280531d8e08ec83f825521e2094486f8655101a3ce4879819f04f207f47e5810b056e43ba0fec65528ae0aea0cfc06b07524114029823b20fe0954878825121be1bdc7e590f30c4e38940d281ad03623dec0cf82192886235a0cfc6550ec2203410486310ece19f424184750676005c056870680d7014c1088279033e01ac0fe8669046e37e456c41fd80a608440cf806b075202f402e803b0146082404680910b1a139400b802b22de04bc295814b02420b64a9a406b80d609e41d4831902063e3411b81fd285e19a20fec24f051244e20cfc2a704220ea4029817f0572067c1268257209e515c13c8df90ba23e340d281fc854f084454f83a900a605fc15c819f049a095c82794570caa09e42a38f2720c20aec7c6810b20ba0cac153905a857709e4a81800f2a1e08d2108c0a1018a014c10882bb07da408c9f4823f20be413c2fc803b01e6016440d43ed87da084215dc0530752093c125823705760fb484a90890bf31bdc2f9c107115e121c02f8095273205e40bd852129de139a1f6d42f0de5034602e803b020e034215dc2370496093c01d80a301e6016404682bb211205ecae242bb901a50e4aba9111064e4b22108c0530422418c1268ee48423084437b42b985723a6412d905e8573093c1268ee084230844029817f07520824379800d0576418474c905b1e4e1a0412b862501c6413ca2b905908060ae441d883d115a23042f986a9098a1e4400b90650c621a6a15dc6f300a605fc126824b1da6515c10bd50f28a90846029817f0752028c07c95752872018c40680db0462056410884d70c0a09dc1f682bb22a905fe445824d046e3aaa029c3a90146014c0bf8e251d8e085c13c899d076f00ec1d4950305a3040c7e542178dee014c0bf8ec721ea411410b8f390de6003416890ed0bf241fa10bc17f00a6085c76341fda2c254320bfc6f702fe0ea405181fd04f20edc6fc899c8fb71c6c7c643b784f22b920fecaed02ff014c0bf9063153e3b94379800d090e44c40fe881d107a0ad42059001076e44520bfc05302fe042c0838e8082ff014c1d4817f06330284a81803b033f3a641448ee282ff014c13c80c1033e418474c868106323c9c0bf905f0c361f6c8278aeb20465054adb844510521efc46088f695d7017440dc08d02f63e320bfc2d1090e408c0bf84c50a424e6404a431980a6067c10b8e98833f09e4029819f06321bca3f6c6470c9a42523edc6470ebe102c8fc431b9ce206b47404319801a0c643f6831b1e9a44bc2fcd4150fb607f218dc64d001a17e40fe831b1eee06b47fc47ed9d56424424381fd103a20f415a840b21123e941dbc17b255d0c6600682d11dba07f440e883d076e0ad476d840b28ae3b4a0cfc19f00a63b8c10bc059115e1bca0cfc05307521bcc0cf8217063117e634085f91035085e006868104f206d47bb82170fd90c6600680c10752028c10483191dba54b424380592626196c09794ae86331a0413c81fd042f206c45682171d56121c483419f86321bca029c05315d6129482290f321ea1a040cf82791c4a2b62576c0c501412bae5758df90752014c54cc0c515312bae02980c501422b961448e4d15b30ea454cc0a3133b17440c6493d885624f2319c5fd22c209d20cfc62727f6067a224c46108910d762338a9880a7014c37942bb8e3626744d042b7854e0cac87642a79286028c319804702e229b4364950322c6149408980ad0e35014e02986f6842b03a40718f4880a7085415380531c4a0aec1d442a7842a003415382b706b92a7e89f828920c50ade00682a7056d286e0ed8ffe856f0ea407c80a3056e1314461492f9f961c6e0d881a50b651b26104878d2a150d761ae8f4d227e41848978031125d0d7605082890e350ade05083a9056e44fc364867f04e50ade14490630d021b22029c053001a09e4153904521ea00c43f6881b23b25042153c27914360a9c54f8f4f20c60adc018835d0fd92a7ea11882923b2207441d819f056e3c9a50dd13f20c2508c01887db0fd90a9e153871ba0c61a043268a1b28450a9e13c83a900621fb440d881d23b220f4a118e4f076e449c15390008cd32a7c811462d82c655b210ac3a90e36028410a9061180e1a943348c10842b1c6c05083a9153e18b405083a90a8e2b640068215014645dca2a945728b60c8c8e5462d9c4a0aee0518fcb0362063210ac0310142038c1449113225e102c31682bb107e466410a4ad99e720a247a64a9fa0fe0a2484b471b84f21c6c54f907f2046425c795819f06ba) (ReplayFast.packedGroup 6 0x14e41f1836b05ca0bf47bf82d905762ab45588711156514e6335842529c206b481644c583ca001c035821b0853011436b80170da6081450291ff238a14a405986930e3610a421244958a520c6e0d8831a80d701ac96195a688f702ec05044758dae005c36986cf24821b3434d406b800e0794ad385c7247a0adc37d93990b8e48f404a82b723821b5c00b8205190611d403582ff05fa0b941b995ad05b2078410d8a3b014223f45104475808a171c36b8017040a495404f88c3032a07744b682f104360c24ad6442985ca0bfcad643198dae005c369842885ef0c6417b4429940a47fc34d8529122614e218dd5770e3508660f78045017602848e285fd0432289a029c053054e038c7a68f2f1ea2186c13f86830f22473215dc0e306363b7476786af0db63b9a108ce4d04fe0022035c21100d6014c205875f18650ade32786350cf9079600383a90d2a028c0f286d707f2526434983e511de1e240cd84230ab61cc210cc0a3017609ca10ac2151dbe039c73341e587521a54ad3939903ca0dcc09a949907f1085e15b8f1683cb569c2e3923d27324b0c04a83a901461a5436b83f929321a4c09a8789033650ec2d9817f104638ea0bad1cf029706b421440fd87261c2c1704061808a03140d28874807300fca30400780721bcc2d086f300c200e437b800721e603f486f86f30cde19ec31a86f721ea081402291b501760a4c2a390a71d8e576c216893d23c6194483f40fd801a03f2030c0390de616840ba80390dee001c87980610a3207cc8e080fd0849018601c86f30dee001c8798061092a470407ed0ed05fa052c7bd40618072001c37b86f302ea18d4879820521be0494030878f0f460c241798045236a00347bd90dd2aba03f413c90ed006e429c76386250c5a20148ac4061800e1bcc37b803921ea05d486f8425024a07ac0ed8217090e3b1c23d90ed006643cc3128483083e18d402291b5034a06c40d6955d03ca09e40308f7b214e3ce4419883510721ffc46e862d04320bcc86e42178de618d433e860908e905d637980390b4200e437986f7000e43cc10b82fd1ef60aec0ba92c30a324e648e0809521da51e417f8ec714c214c487b41758c6a0bf471282052baa1a6c24a881702ea168c2d8810b0371125617e8f7b08f643b40a5c625006e0bfc17290f7029643720bac67d253e205c29086530b4616c44cf81750371085e37986350dee437c10b92c30a324e6433e80950caa3b1c83f824521ea41fc022955d143a429a10bd0df0de618d437b90f321ea1a0410285ef0f1e174c3d391b5001a1dfc3c0827901760a4c87682170a42429c312867d098a4564322849511a517be37986350dee43ccaea85ef0cfa11d432a907f020e3b1c122826984d230c41348c350f7a30ca2f7c635040a19c423d91ff0f6655243a4866921ee0c242f787388cd31d6c3c88d7518b60d1c69244758de618d4102869b0dee43d433e929f0a42194c32a8475133e41fc8538a951d8e19461228a1c8a2b07c428a46338a7e46f208ec11d05c117e65588ab30be71ef45574007800e00e437985a1818a46d22c8d1ff2a9107de2a9855502fb1974642417380b64f540468173084903f624380fd139e21fc0488095084a017c02d817d03ee1484aa584e70b4e22043a089148a8f03f44e78091012a017c9cc858f06de1484aa5897a89b316042e688bc82eb13640ba81ca89af2a2452f807715a911d634d87b3133e4a644d043ed8ade16ec1dec0730f41001e00386f282b74e6423c8094800f001c01c944d0176001c01c944d0c6a011410280b302b61bda19bc091012a163c440415b915e121c00f805f00b2016c04a9399026e1484273954b0b42169c2d685af12da46740f5817d1256569a003c6f3000e00e405d91b4800f056c01c8007066e0edc77082431d550ede12d824121290cde01c815b000e011419792b50ded0cbe1978eab1dba08fc76982ff05fa0b94199c6af1dce39c436d8ece865f090412b909721224224019862505fe0bf4172909b1ef2421c0a5c5310f224792003c0452aba29fc60386f70de600348da827902964f94003414b8a324e645268c051162052c6054007982200b460683f7245e1ef40038c0f0cf622c215dc2ff0f450ad60748ffa854f39c43578ee71dba14c462a41cb839607ea134c2a718ae1f0462d42178a0e005c638406180c2141c06e40618cfa4a7c2c8852104d2298432984d7061e01842d981fd9ca2391c2988dd480c316a4365833300c22572003cebb1dca3aac15a883f107620ac8d7800682b71bcc01c804503fa056c17f82bb2aba081432a863511ce0bf48d283e305ca0b643288216856f038c74042178f46085c1588403155a3df419382b706e64e6418cc31915e21f0c57743198f7e26aa10bc7a3042e0c9c15b837302be4e6417b80e306363b743578ee713de3b3a17bcad1159e1ef456642d99e9a3d1c7858f511e7e0b463c886da82b7084410b86f7040a0114aae86350caa239c32a94550462196c0ad833726d2576c33e42bb901a1bca108c2111dc2095c888421184b6096476941fd80721bcc37b80450c6a5574102865511ce07f41089454856f19543b588b6854f1efc3e18c58842319543b0832f06ca54fa0fec0452aba07f4406806a83fb46d413c80450c6a5574102840b101a0ad441d91af0422102c0068c03084a)) (q (ReplayFast.packedGroup 6 0x75679382831e5d01ae00380a70de2043413c82bf03aa44fc89c90610c8e569c3a882711dc6100c0359097047a00b2138c62104aa4ebc3c541d58182001c15f8279044e029c378810d04e21d441d4806b005a4cec56b874303aa0a442c58db508ee2a7436542918a42024402f886483ab3a8c32286810fda186c36388e311c2232c46087cd0cca0a44230863325c6189c2338ebb1066399a035c0b301820afc086806b286249fc48b406b939e4cec56b89310bca16c4290806b0b1617bc1fa406b8b16081c0ea81530bde08cc117822d092217ec3a2806a8bdf1d1c1938774875302cc15f80a70de204342018ad7075202e42f74645a0be3b8411d90948c671e44357906504aa44f2313d12d1dba092484845ef91b200b2138c271000d179626c82070bea141caa4874f22f621942a989b28a0f08cc117874d133d13662fa950f0f721554a924403920e141cad843efa12a408c1299088875350e43f3957485231a0435488f70c4e417a113c0070522035c05386f1021a089a053c0a7058202840848a27014e041405b80af05821bbc4a1820911921654a2d91770bfa1814aed819b0cfa4a640df85550abe4fd20b8c75728a9029e3778171227e44d483080a7218a1a141d482bf28e250b484b84031e9a132c4f083ef04723b8c889803b06d60232201c2bf28e2286ca9443a9a18a0b1437791351c9a09e406083a9212e569c016867b047608e4771840322250ea6406865528663d34771805109960394ade40a782e241843779135227e028c148937328e200ec771822711be2324a2d8595212e19fc053823b13c23d320b8c1710752136415f80a10b431edc2b0c417144d14260ed8a2689b305c499d95a68807025404887630ed622021d4c291044e035ea78945a814f029c06b84df03b6158490a422785220b120b8c6ef02e219ec33b8671044e5564138c2bf2b4d089e4a191fe82e31bbc0b883a9003a082c301860b040e0054aac8279057e19f404889c504e2100c3b384d9094e416c898910d1dba4424313864d062e089a1d4c1710b5a1bbc4a182c70f121e1c4788509057e02841d48475098a138c253832f0886338c2788ade8a131bbc4a182c72b4d136688795ef0059131682d8283217d11d6860828320b9100e20184a720b63b7411d802c88073b7c82e913704761e44608432fa8360cba1d4d4710b5a168c395809f01ae137c2b086fc865f110c15bc4fd09e636320b4d023050641ea003c00714a20182029c1a522e60c6a003c061000e0adc02984030d9e1bec28480170da61912029c00700c20adc37d85090a26146402990f10da61b3c00b8e2521e6100c2e3832f238211d4876816921ee18fc262432f87520cbc0cd8913297905a63ac879109b205a46cb44d98eb21e446c54475a3822932214cd971b16368c2688d9c856f018402980070dae1b8c71285c7260248f42f28555056e0ea419783f9261a0314489437183d60dc4212406189b2001c02980610dae005c3a186d30d9e1bec878847521e6100c15385ef0c6643dc3b7876d21da1e442c78429012a3b1c17e846712b63dea214c6d7002e1b4c36785ef08521d2ca1d44d980a6001c37190ef21e6018423a867b0c6643b425384030b42136467086e30afe1b3c33a864f0bde43dcad682f12241194e9f493388ca308ec7634429a0fe041c1698ec680c3001c02986510ca63894879866921e21bec9f280610d9a43da030c63f05fe018421446cd8eb21e4467b4669800e014c32886530c6a168421446539c4a0ea4197869507f2031436b83e50f120c6c2114651a7ca569a262d1ff06363f2a258c0e51e7111d636b8e2507520cbc1fc8789018a02b449744439aee35e43de8d7a8807081410483a8865f0ea434a897c80a74f940294319863208dc121905e8633408c1279094856b46d48e2836d175109c684984a72121084613c827083cb039c79582371e4d014e003805303ca1b5c00b86d30d9e031406180bd01420fe409c82110b421bec25884b9238a17bc221876f05fa0db415a87af06322ab47be8403154d0c6648882ad18050ad638d8a26854f1d0c41782ff1b69079602980070dae1b3c369801703ca36cc581897d0a8e0a9c9f3867508510a9e2f7882e83cb001c36b801700a61b4c36781e50df619d433d93250632081426c91b50bde21448ff80bb016624143a595ad0a5250ec349809505e20b9438d832f131e2a0c15a82a6863319d436786d707524fc410480a307f20c648b68789017606c406e84750ece263c51d8f1683cb1b5c00b86d30d9e194410286530ca2079437186d7002e1b4c36785ef0da213149f346518dae005c36986cf0752082432886538e4a20ba328c6cf0dae0fe405d82090dc6005c36993e70c8b1c9436845ef840a1c922a3c36d024914e63a383651b69131605d810b07c7289c05042d982a611fa15dc3650edd079614983f883ab054c0ea406ba3fa29b2029c00700d6031405083f90272086406283f905761cec05e85f9018a02841fc81390422018428884b90dc61b5c0f280c501420ab41fb8139040a02f400b85d108461a6c0f581db035a18fc06e8543012a014a030c0bd0ba2109420f87af00c10aee06280a10272569c28982198b421bea0f2c415144d01ae0f2806b0432001c0f2806b0dae011464184290bfe190431f84c50142230c06389db0042) (ReplayFast.packedGroup 6 0x1f0c4cb40a7800e029c016897f13a5029e00386ed0dd611bc4da80a709960b0479540a7800e1bac37689b5014e273467489d309c625bcad340a789020fbc05387c107c6043c0bd82c507aa025419d8cec8903333c665890f067656aa21ec43d1d0111be84c913b047a418a15cc2b9208a3b1c12a90f087331d646ba4215842a0e6476344578cae4e3a226c74f0e2910f678b80e51ff510ee7a6827f1e5d0ea60398e80873312c48774217842e3f2a1adc05b230d0cbe8df820c852f486c1344291917e2a32138c35b048609047704227847208dc86f422582fe1944822417187de106c1f141698c2a1844a3689bf0f822732093d4210eae50c206bca9b29e21132035c5831c75018685a91130506413a02ac41b11c9001e02a8207000e01ac28887ef09a601843788657284250ec247843d0b2d0186003806b0a22015410387ef09a619dc338859728a90156003806b0a22018426980c5014202f406185d100aa46d48cf86f1091e130c1978a9b0b5a115c24585550ac21ed202ac00709a6031405a805518f2035a02ac00700d6118426980c5014202f4061812702e208941d4805500d6001c03085d1018a02842698127018602f428887ef02e20894138843b087a11bc9f283a922ca07840b484610ac2089c4f584030d361e4430a873920c909c628884c30b5a15843da855523010896313951680ab07840b4864b04e21d4433288c723b20154112836d07dd05c600380c5014205a409381e10c9609c40358461016a172c0538296824f001c0358511018a028403084d3016a174437281270b96120426185ad0b41049e003806b00c21b9427286770a22031405084750fde134c05e81270ac21a6a093ca550752039448d406b80c2134c00380c50ba2049c0358333233e1d5c37384c30e9e0fa47d7406b800e01842698127018a05c4035945b0bde0f8416b839880d7031405a80a1018602f4a6d85cb03c201ac373940108ea0ea423480e5155101ae0f08271094a1bc425c806b1006119c4378057115a236c602825520c2418c14886a112010a4683090330d061a9a0b8c06109a6049c3728170824f01842698007017a030c06285d127ca186410291b5056a470c8cf91c522be180499080dd05221b9c26185af024e02540f58c00824f049cae84291a38a17fc9f294f10eae57440938091012a21fc00d94b9026e0b844544127a33e48bc148809d024d186603084d3000e031405080b5017a186437286e715361b5c0f084750c8e029c2e58469187a30e427a8a848c33134c00380c529e2516c06280a1016a02f430c85cb0c8f0254313c1eb11c9186647281eb013914260d688e487df0fbc28491110472417a267c4cf0f861efc6c445cb9b5e267432644d3800e018406280bd058913168318283218d110e5438c3700e62c3a168c5fb0461049e7558ee31dc23b747338ed30c4a1d7c093409d916228f4529409780c61caa035c4c5225d001e003806b0dce1b949f2809705a20b0c15f809c8257134c323409da33e2a6c0229471018e0ad48e2809f0bf61864118832f025644cc04e913521260b4c895432f811a02442c685cb091504ae247812b0c4e5742095c4d308860cbc25390c51e9a425c0958ee28c8f44b42348edc89a7118c2328ee0865f44e4253912c85a3025c003829b014201ac54d86468523467c17e82e505a1025e003806b27ca025c15f82c328e2507c15f80a115360b0c37282910dae230cae7832e888b13e427d8c3c865f05a40f08271088a0ea2148c0a1153607841488508812f001c04b806a85833d2c11e8f2684e3186c310906083c309c489c4097a7ca00b404b86d30462019ca1d874f2802508436b8a9b27ca1b9437386450e3e1ed42d48669058207841b282f7065e134c0fd8e8101ca3c5a334d13320ba095476f464f820a025204bc6d727ca1b943278105058a02cc349802d020a00ecad387430cd216a404b83e387c63e3204bc09702f64ffa04bc08d012a025c0fd46698cd237e43ed46698cd21c6c1f146699c0608f472543e39f4a08f47fe42c1858204241f1464fa7ca1b94053802c8c9b3a6477182831d75142628483ee8c8f0b140848a2680d74f94035447588ea44d2322c64520be3a6412e904e8c8b191412882531dc1191688882551da518ce85e905905064492284c247047a413a199c22f045a17ec00791c480d701ac1028007236e0a6c02286f1021a4dccab59471018e45bc0108333238a0ad42fd85ff04621d5ca7882e12ba218cc04681eb026e0dac2844633800e0a6c8cf91c3014246dc16881ad144d0cce0358007236e1bc4086830385360b12168c62706660c0c1249139227a3e04168910a8607425c84d8f7905a2421a053c0a7060517be116822f0032517a2f2c7b325324d1223bd161268a1eda21fc93112a505a60b4909684e3417c14190c2844f44e483089eb212d029e322823d04923a62035c227000e01ac0538270880755fc5dd42918836289a053c0a70de20434a3895592ad6028414885f50eae100c237843f007602342428477018e45bc0f580a527a6104c28481b526ea459a284c1b9269623aa21fd5592ad602845138417083606b43dc93cd0aaa157c248843f194111be0ed846e8807029c378810d0a42158490843a983aa3d32148c0a70de20434a3880a10a1254a2138c007014e1bc4086806b0589))) (q (q (ReplayFast.packedGroup 6 0x34fc0508b791af6496c157806f1a2d165e57087bf15c516469cc859116be357c2bb85e31ab516469cc85810b071efc67245819b2e358469f870916f115fe4d888828ac330d41a68d0c8a8f126422884eb1146220c254402f805e18b21f5c56b07d51436066854d0fe62a92283c88d2a3113962df879b095112566938d53092a2f3a26cc5c7247a35642bc807309b10d2e2eb834a89c712644a444e183ba03e6aef855708fe03e449444d99ade171c1f58d69035e4afa269c0732a9d12c615795df0962155c3fb915310d20f5c20644b19252577c0ee84e90aae11fc06480ec869711441a544ad835e4a92252cd9d07f63512250c2af0bc612843df8cda8943362c6c08d3b06ae183a1eccd751ad215dc5ec406f8692051c1ec806e867716f419d437180ba024a02ccbef17c22f945f4856d07d5007e02c801f2a6d0166a9b8371001e007402c82d8892b06442a4448182be23b41a68d0a88df058c73d444d9cf63f4c12a8f86887b51a49d441d197be01cc53d41bd8e7a4ab2054c1950f120fc401481bd01520742216c3d919890fae2dd87a0876f2f7c69c8d790a9635fa1b3ce7b1f9e119c7e9433b8b7e338219cc8ed10450cbe73f86611fe10c662e381dd25d2179a17bcacf1aae13e46af42d5800a3a2a160c2c100e201d45b842c195b601dc532412ba3ba2c5a052ca8506762a22016c4610cf9001e095802d000e029416042b981721ed2052c02d000e04ac05282070dc21bb44a191e3287217ec19c429189f62a12095c0a5005a5004031820723c650e4a1685fb0c120e1437c80f92a51049e2db89c2814f04ac1db402d8572049cad380a5005a0174a169431014e0a42093c0a5024e00b2162c0b322de06b49de42b9814a00b42169432852349fc958402d814e02940038291005a136437682c505ed00b601682d5000e0bdc10a85c10dd20ae4ae842f7814e0b542fc802d8522029c0528007005a1bb426c82f7058b0a84162841708790bde052802d0522029c16a8171000e136437582bf0eae104c199864514fd05be2fd832e805b0a444e782d5014e0294103800709b2576c1eb816f005a0d9c1f587d50a0e16040cf429185aa029c0528207000e195ca1d8231003e0c6437086dd0dbe085414882f7057218ec19c4319800e1b84052943b05aa029c00386df042a0d9c0b842d5800e1ac435b80a505aa0c62216c65706310cb61968a9682ff18ec15286c282df170415c40cb95b61c9c57040a7800e032c16180a701960b0c00386e1014a0434082816f0dd61704103817309b224c499d85b102fe0c9c322802c82ff08b41fa8065027d032e00385c1014a081c48e80cb085a1be408382b902e605fc016442d819624740528207000e1954317859128a9032e48e80070b82029410386890cae1b7436f94330572044c06586d7085a07bc134442d8d7a1df424a886a8197001c36e80a50cae50cc2e082b928761a2448e80cb06ce00b2065c657040e032c38f91a6844f089c6ae432f8c0a1b0a18cc44d24350b5632b943b10865092113c22709ee13b46a9427180661f72112d5cb12e907962a9855f27e5032e413876e814b001c05286d703ca032c11286bb0d72230a112c0a50dae032c00386df0dba07949da809f001e4bdc06e8a550dc20c64112857f0da61a248ff9241272a00b2065c0a5000e1b743708319044a4aa40f286d70dbe29fc6068c0909ea43bc7a4913320ba063c84980cb0c420cbc3e1865283cb029400386dd0dc209c42e092a9020608940bf81e5005909c605280070dc21b7413886df0afe1b5c34e897f181a30240bf802d0d7a0b544ab436786ce53a2215ccc92b52333a1f7c0f32b610f8e3a18970876f44cc76f846722550a6613590b480bf0254958858b00be122a0b7c42b085a1382052c007014a0a6400380a5014605ba1b8c01919250c662e0800684e309c483f8271076e3aaa14bc4df0942116464240a5800e170405242279aaa13ac6b241e58d7e2514050417da48205f20b8caa7155e05a63e08ab2814f569c1f789d2814b05c40b480a5014e05fe04785472ba105c605280a7000e05fc0f286bb15ae0fac012897f2bb60db40b841e5814e02940b4817f000e028499e83e32676063c34584bb0d860db4ae5417f82fe56ccae8417f800e00944bf95d102e74a8490d4169814e0b0c05380a5000e1bb44a186eb02d205cc2098ad682e71dbc31b817192fe07dc95d4169aba20afc35e955913a5043e05a812f26810296087817f014a040cae28f8c814b043c112817f014e029433d837101290296053810f02fe00ec0b980a51df2173a052c007014e0294087817f044a1ba401d81730632250c31785f903ca17d4112817f20fe411487a8f39044e132cae18fcb122a105419d89c90d35043e003810f014d029635e86b10d7e023c35b810f02fe0894aac956b28e200ec2e9916f01224bdc3388c71014a4a24913410f8dd605c2053c0a7005a029c14b850d000e1ac435b933d02d2043c4c44297805a001c35e86b10d7e1adcab59559267a05a69208296814f029c00382250c5e1ba44a18169000e029c11286e912864cf490d92a107df27344df87c313a105a6ad3866f02d2576a1f1d33b0f0a13a437c89430cf612b44284319a1de25a48494225863241fc9f490f082ff08940bf907e814f001c05382c1854203dc162410f9326) (ReplayFast.packedGroup 6 0x11ae228866308d514363de8bcb1586051409984a91a79142e5a884510cc611ac5aa44f1828e2bbc64f8d4c89cb34e44f98d3c89b7198c03b840c89b332d41ef8bb689a7296c52f808314b913463ca8f02894b27d44fb869a889b11342528e7504b63e52266cf5f04863dba25bc7951d1512b61f284b703620ed425644b787ca066c1da878911de1edc2ad80c50dae52f2258c1eb167112a62db84a8895b108c209819b076a1e2435544a989f61962252c44d049e093474441a1ab2e068224fc189000d12560c489548927006c24f4481857e53a2238ca9322d6216a0c3c9bb147104ee105820505f101be09d8183030e006c1e8944b0bfe0b840374187830e16340488013007e0f4221ec20b0c06081430a873905f1086e0c485fd04361aeca4c442da87651543794029805210f4632440d8b7611c21ecc4ef0a19000611e8000856b011415a43d383124f6a1e8c189297d0f1e0c492d2877b062496741bd86a206f21ddc35309010d7612d835c873f062433543698312502a189c1891a0d03ce0798a6a8623005c68e430f802e124a186c0171ddd0c2e0c48310860f0624187430583120c4a17cc18906190b8e0c4830a855712fc54741df8312247a0ebd5791171071e41888c4833b13a428b406f80de22a20c4c3d300dd05c63be889725a1053632b86f88287052429181910ad61144452859d102613340e3406f828601bc00b83bb198101be1ec814302e20fdc00b837507a201bc0a68189087e06741b48b38833b0dd43a1801707ba0fd456b8b3906de4df49ff83050dca1b7447a41898ffa2ca20a6c3d1002e0e7c0508c0d03be2eda037c3d9028605c400b814d16720ef43a184a5002e0f44a7e8189002e0e7c557806f1969062600b89cd01aa15cc3a184a50a7e005c05e8189267e155cad780c9181a33bc66c8ce919c601dc26841898ae6034c17c82e3033a4a6a037c06f19b1050e0b883bb0f8233141e8817107b21f04050853f073e06241ed819105562cf40a1890513320c1c26d4143a946050c0eb430787b61f2c5fc42ab873e05c41e887c10142062460881df87b60aac1a98f5883af2644520418982e206243e08bba831305c41ec87c103ae2cf40b883bb077a1f040c481df060d0d2656e807715210c1e2ba817107b21f041de8743073e32e40a38349081a219c405816d094a304403b8cdc83bf0f440b887c1092a02820c4c42d197105361b78743060e05320b8c3c702e20f640eb8025137e24120a6c74306de36d42c7814d1136061c0c4890503be007400a8090885714c47e74307860e4df20b8c3c7002e333c59983bb197605c41ec83bd004a0bec396871d0e9e0d946da853f085605140c889bf199a331c6528a0507ae55244ba880f0b5a13a427886d5199510ae1de8bae85f70d943a7874b24d244a20b8c017199e2ccc1ec83bb0e8605c425282fb1a622f0467c8c1d1a4e16e40a2834d26d6270c55c80bd1a510bee1ec874302e212942ba82fb0ac230d46868bd91ab2051c21542fb995e0f643a183bb0a7e05c4252857518060d3417d83f515ae1b5c05e84a9198d0bee0a38017144a07ec04a816d1cfe201c17c82fb01be39bc74788a7265a15045ea85311d0912a62dc89c30bc2356a215d28d265905c66698caf07b214fc3a184a50b72300c00b8147069a10ac663936b02e110ae1e88c61002e035405e8cc70b7215d403b8ccd0856332c6648451093210c43529297095110fe9eb843e894b19ec41044a18e5e272a24ac2ab18210f661e380172b4d0d560a3873d06a90ef60d7925a876f1b5c25b92048377363c97f8d78811315440c69345230901661ec8d58802f4b0c1e880a10b8e005c0d785e90ace45e48e7923d0bc60eec1e883c7273212b402c85bf037602246b68d671aae2d941de8ace83a301cc24e40898d4a06bc96e84e9239e171c91e85e307760f1c1cf8089155a2b1c55c8acb0e2210c427240898d4a06bc96e84e90b8e45e48e7923d0bc60eec1e393990b42125404485830a15022604484af17a906ee2df85c722f2473c91e85e3273207440dd85d90f7e0edc2698aad0b022b0a0e8c5bf0b8e48f42f187bf0b8e17a42b39179239e4e6425089af17be2bfc5f381d1093912862e385e90aae164202cc017035e473c1e983c72732016456884d916cd016600b81af25ba13a42e39179239e48f42f183bb07a60f1c9cc84ad073e168402c8ab30bc6128425884a48b43171c0d785e90aae178c1e884ad0b23230c23f44e58ef6126427244d3855e134c5ac854b16f5134e26987f301be22348dd935f1a850ede56d83b71aad160e3df86a50aee53d46b144958b7e2b1c6938b5d0ef612522c0cae714ca148c0c8877b2a8e46ea285cb4d16c2138c5b143d995a20f645b344b195664d7c0669275154912862508b7280b32c0453e8be117ea01cc02c44a59ad22df45748073094903e69eb8476802f12b40d783c707a60eec96e80170a3e171c8bc931d273203e456485911aa103e62c18ae30b0235ea00bc5c722f24b741e983c7095a12c428580170b4203e45f187bf17a1168651992b917c912c698e83bb07a20f4c1e39399095a0e7c2d08cc90b8e45e49cc85af096202843df8ae117c62ddc157925b00de3452258d31d27322b4c5ed80a116d212c46bc45afa73234f45e28abd16a231f4258c357096116866b08ae317ca)) (q (ReplayFast.packedGroup 6 0x441a16fc36105c10b762318eec837706ec51342bf8812001a045c1e90b1a022c96242bd8b9a0624a59414f829e01ba0e3cb0306da062409b81eb245e163c33c944b038d0a660fc801729e509b60698598844f005c0ee83f10051087e145827f0531019e033832c8437279c77a84bd1d39061e0c38226837b0a1479241bb867a09f448c41a183420a1c1468fd483433e1c1458f96829316541c8917e8287516c09c40bb9f92096c73f4025804a0af405d83cb024900961ea802482830f2418840dfa4460f4a062c1331b2d00961e5802501761202012c0bb0e02031465a8025018a02ec1e585dd176e2c0c05d83cb0bba0f3429f80df155e124c409880b181a1c5c2b78cee81bf2c0c0a08b38818b031465c80c5004a02ec1e585dd175616e458181410a7e02ec1e58743165e15d455180070f260f14a8d8db507ae04cc0a485df116a037c659944f0285052627d84fd1a1d050e67d847119f9031601283cb0ea209e41fb80c5000e0ec442f88610f8903160128b03028214fc05d83cb0bba16e40a480070f2a1e4c0d08143257a06ec5c88b9508e203145c941bb828e0d342548071012a4dac0dd8bda828714fc1e58b03037a086c0a18133181630142388c068437051c2ba834d0e2e4dac4039383197906f63a180bb1b69068605d92bd034106ee3608ed8834314fc5568aa908e2031455541499606050429f80bb079617743a180070f2606840a48afd1b6a2be423880c515f505263a18b030176052459b8b311b6a06441ef821f1669068605d8aad1b6a296c23880c514b905061e580bb03d6163c09b8eb10536071a065c743160636d469b4025837651940de8cf3037a33dc0de8cb7037a2ee40de841d037606842dc8b3b08d615d40a080bb03be173415f802504364a9c996881301be202c45a92cb09d203141e38723140a1bdc37c86b518e2032c2598719188d06860a080bb03be173429283cb033642343c483e52a3a031406082df05ba2d2c13683c7297a068439b93e129ad06f60dd9465037906ee1e580bb0bba06f465b80bb079617740de8bb901760f2c2ee81bd19e6107459d846b219210f42b482bf29c20094558813319864cb406f88b50bbe12cc47f84f5037506f605d81bd10f632d43de8397834e2efa0dec49719ea107424b8b390796001c3c98397079a2edc24988131166202c42794a925f606f412495d0892f1ef423581a71775124ea278cc088d702ec43d441da45e04dc0f583cb0176535421280bb0536071c1e8858d09251046182811b05f10ed61a688090f263b4a1cbc3b5072d0f3626c8cc0872f02ec48143418822001a0a1c2bf02850bd600b84208383005c2124143884a02ee1e580bb0ba60f3435f87a30f020afc25682ff293102ee1e582bf05ea02ec1b681c1028612b41a28c5b1522309c5cd836b06c22c64ac38c1b0af64cb440980df101622d49198c4108f2316425980c5189107060a1836b057e12b41a281c103e6171c95f931d0e7631b465683d7171a0d040c8877b06760e5c0a2841d289e204c4059233186e152461c441d950e2a242648a84872f2c3c5888b0d09c62c4a1a0cb091502308439a8c1e838307041b58361057e0f2c256834510c61dec0c88341182e264c4ca8b15151a052499680071026202c9198c3d25fe31340628c450f2e15221a0c7bd181d07063338b98828702ec1b6814282db0514277854d2612201c2a2816c82870d140a181c103d607cc1a08bf515e22e246d28145026612a46cb43418382050c2568bbb03e607ac0d38d4d15de2e1c1a084f11446149a0e0c143057e0f2c13c83f703822bc43e2846b09c9070615f83cb29ee050c1a2827907ee070453e8bbf09ca0dac58080c5028e0ec45f2885f09520e5a0e0c2bf0796108c1eb8143095a2acc662819103821072235c90b10b20ec220ec36b16790e5e43087c6828712940a181f3082a07ac062846b083a0e5c558441d857e12b45228a4308390e5e1a28361072d11ae0f98415057e12b43de846b12f225dc20e446b882a07cc0c8846b092e0d040e080c9019a288c1ef92110eae346224bc1f3096111ae15f84ad126a24dc20ec21b0d35050e252836b07960afc062834506c2050c5dc8ab1083a171c95f931d0bd2481c16085670b262cea20eccf3072f339459d8bbd0951050e3de8143072e13943c98795176e171c98e85eb18da13a45d98bb1095e2ed21cbca7514f2171c95f931d0bd631b453b8a7309d211aa0a1c7bd08460f5c3bd819109b613943cb87930f2a070459c85c7257e4c742f58c6d09d2050c5a18b41095e2d120a1c19103821cf40a18397095e2cda1cbcb6d16d6148c20e4143829206442ec8ce116d22dd40a18496838305144d483970381136e3de850b0be6171c98e85eb18da13a455687111556136c554450b94c629742e392bf263a31b452f84c914b5139600385c7257e056c06e82168993138c55644a5857e12b41a2836b099207cc20a84e504361292272c50d0a2d13262b0850b0992352c561931d09c91326285857314de2f24038931d0e76473c5e18bc5178e198c38884c88ae7142c66085c7257e4c7439d91cf0bd6056c06e84e90ae601c4ab48e608ae72aec55f8abd08d711ac556450b96b22d5c2e392bf263a1cec8e78b53169e260428545618f7a330a28bcb59034e2bd2272c73b239e056c03884e51a8d) (q (ReplayFast.packedGroup 6 0x16142ab85530aa2170c4b385130282005c05a80c3035a0694343814d0432250422586b90982081c21f42198b820862225c0170282144c4b385c30e7648742a985570b0a15f428a92a503ba02d406181ad02521a1c0a681a5012a15444a086b9264e1304474897f087d053609480950bf6181c30588f30b96112c26d80dd029a01a401586790609053632a814c8d57316c353cb19173615dc62846a19db20a1475c469b944a2922030c0610d3640c414690b88d370a04142905480b31a6c02c83a1179a2b146a78b5b1a8a15dc69d469b874e0e946958d2f17822ae4693857716990a261448df71bf60a2c6fc428985120a1c1468e28851339341448e248cd7381c70487991c05083e2d485a70cd6083c7254687814619642a8921c89a31abc3c984d08d0b20947e88f1d01c63a1a33fc4710e1919f609e8131005519e60aa8372859f19e433e82cf1d2919f6144828b1d3119e67668ea1050e3b8a2fbc5c703e64afa167c28d1d8d0b3673b8e7b046e39d2133c2e10615002e8d78841059a0b3c00585f704cd19de04f8063005519ae72d85b280530fc4014466984861f22049c4610125199e23384631da9192e27b84ed15a918e67cc8f911e1a39d41958f928b07475431c85b8863f1cfc325831e8243048401545818b02160c87f827d21a1160e14585828b03449485e827f21d515ce2e98189262909e613c8572865b09e42c040c784f2031a12fc2790659067e13c819e838f09e40e3422784f2097a0a7c279029d052613c8148814309e4113406f84f201ba012c025014105be13c816e8ccb09e4991402984f200a2044c279011103e613c80f8858b0b14050445784f2115a23bc27908ed198613c94708bcb09e42f2465b84f246ca199c2790665196613c899c856b09e415a456184f21582329c2791265194613c945a8a17142c050464784f221d2322c279289518b613c86fc87ab0f5405043bf877e0282313c2792a15188613c9344842709e4109459584f2165230cc2792ab1185e13c8c7a861f0c3c050452f84f214ba307c2792a0502c605880a08c1309e4a26460184f2519a2f9c27927ad17be13c8c788bcf09e497e43f984f20fe22efc2792329177613c88de8bb309e48bb42a5854a0282149c29301410a6e14d80a085430a8405040c1818202822e5c279238909be13c826e8b7309e4361427584f209d2139c27904e516be35d80a0831b09e40c645a18416081409b836f05c5058627584310b76148c1f591691106221c921889d02c2055a087c0c3021d1676004859d04fa09ec6fc459d9c4a0a046fb457385fa15ca2cccb59074a2e222c9cda5074a352a2c8c1a11f963e1c1be859085bf066c0cb82de8b230a047d942d785ae0be228bc51716ad0b0652b8b0900ea2d3a095c2c10255163e889875d2271160e14290a88aeb160c2ba91048b0709f414590d486230c442c1828513b6285c86f4583a16642943ae90ae8b030c2431f944b030515d614290ae818f041c7bf80c68ae7174c0dc85c1236618fc942456f836a54820d0c1a11ffe3e341448fca8117196c045426d8cb609b217dc65b05f50b1632d82c4844b196c112417d8cb605f214bc65b052d05ce32d8172821f196c08741f78cb607da2b4c65b2799158632d86c885b3196c16c454d8cb625d22a4c65b2b59151632d894a8a7b196c40843858cb60e12293c65b0e81143632d869a8a17196c45545058cb61cca27dc65b2525054e32d8152858f196c16344f18cb6576a272c65b28b1138e32d932089b7196c28244d98cb631c2264c65b253512f632d8cde8967196c94e44b18cb614f2256c65b2ac1046632d81188163196c05844a98cb63292252c65b2541125e32d86d88927196c48244818cb64cfa238c65b0e4904be32d812e88d7196c428444f8cb6490221fc65b23fd10f632d8908885b196c8b7441d8cb61e321fbc65b0c2d00ae32d802a87bf126442d84310d4a4bc20e0c1f903810f2e13e94ca8623441418890e687930f24838828121a90f26146828520750ed61c382f886d309f47494341804a269a0cfc22f02de10b20a1c02502860282065c55b0ee102760c4842506d2196c2128743013a4ffc2ed82c6813b032c21283e911a21d0c6da8025087e494c6d983d701420d0404383a511ca027437094e3033d027604a8281013a39d20cfc0950dd61bb490484df076a067ca758e78876b299c5808b73089e2df20cfcfb71cf23f047df834d08d23012065c025084a10fc05088e50dc2331401280a10f1e36cc00383a511a210941f487430f661e1c6da92df004a10fc92983d701420ed41a080870b7223943c995cb0dd61b0c343920910e2067c1e4865d045a006c1e8812301962ab452b88091569032e1eb9253084a1d0c6da92df076a021c01280a1087e239437592090f661e1cae586c310e20f240658bac876b196c2ed87aa819710941f487431b6a4b7c012843f24a60f5c0508087012a239437584730d0e08b400d83d102460ed406591eb1a690ed62dc844f00ea33fc6a083b516a50f265c78a81183e113c610419f845e11cc0cf43c7aa0e2e1a1e1c18921850ec61ea83a101410d0e1e183b082b31d3c103820b07e605641a143c58f12569218cc0f7021a0c621d8c7832b4902ce05980a0866b03344b283348723171c00b81dd274d0cf61438946865b1e0c9a243118eba) (ReplayFast.packedGroup 6 0x1d7c055c3c903c102260f2838d011102a60f980170106109496e86ef23860c92041c0ab03e6473c98e8141002e4b0c05485f70b8e428c96e815b0106048c0b686ef0dda066406e87a30d4e112c03a86631cd505b601281e302da0ab403a86631d961ba421c82ce82db009435382790f46269434e86e903ca05b20f1c4e9004a0cec0f184d100ea01cc530844316221c441ef41e38dd200943c7816f06c21a7411792a90b8223a40b6d3ed0eb2078a091c083258607cc0ad92dd214617dc05480ab068a4c740a08025002e05b43c7819908460f5c45884d10dd205bc13783a502460f8411785c111d23012137cee10eb23b9a0ccc6ed116213420b6c1f3071215542e380ab263a103c66e412397862d3c6998c1f1a6a01c40b64083802e00940a081f3239e4c7405592c30bee428c0ad92dd09d202a49cd8aad0332020c34e86ed0dd22aa4556939b0cc6048c780871104dd048e556807709ae2974091849908a216ec43e426fa69a3bc47708ecb2b060a1c13c8e9e810700940a081f3263a473c05592c3015217dc851939b25ba13a4556819902b6005c9a687a3010609bc18f8a672b0601dc779431f8cc61c44268807709a509be012814103e64c7405592c3015217dc85191cf02b64e6c96e84e9155a066404180170f462b743889141074a20dc55d4083802e1e8c0418add0d4a2b4a041c0170f46020c52e8ae300ee1342041c6630a461a945338ae914fa01dc04181450ea6153a0ccc523002e293c5428a89150e29a421885bb028a066434e86a50f462a420ccc451093202b643e875503a102ae0f98141004a005c96185c725ba02b405581990dda06aa0f1c1e329362c3c62185771725078e5898b950aee312a0ccceff263102b61c4855503e6473c2e3814105fe1d4401280172a2a02b498c83012af616c40cc82752a262502056c22729fd02ae40f85c90b8a050400b80ad063e078c3ce80ab22fd09ae13591110eb2445a04cc5950c42026413741e38d1e078a1c2c02100262a2a1aac355050a0a048354355a06a0a34868425f8ba6097c3d3434b8c723e5a1a1ce79050239d2196c1f308490c7e01283b90ca50c7621681b885ef1df42e989fd0f4907960dc80430c1d058628185ad0dae27c426f81e502c10bbe20380068597198495842c98c2a19fa0a4c39302910b1609d853c856b4fc44a0429785fe0cb20e3c1c7004909b60ec826c84e70ad4012415982b20e12132c2070ced07fe1a18a1083c709cc01241d784161c141fb41d18bae151a029c1b100a5064e121826482d706240eb416581820b120b0c2970ad1055e277843107d6038c2bf91688273224c6844123955a29742188a5a81d7277455840c98b4607fa036c603040a18442dc8138803f02a40368391024607742e391cf0bd217ac924855709d211fc06480eb003e2ab40ab81650f7e05820b2c07306ae25aa0b0c14109ba2e0a0abc1dd01d605041c880430b8e17a42ab847f0cca02a40ab806c803f03ac0ee85c70bd2155c0a08391008611fc33280a900da007c0abc7bf25b20f5466e401f81d607742e385e90aae05041c8804308fe199406492d92492007c95f80a900da048c0b0816502ae226444689c70f7e064c1ea8b7c82cb148c3df85c703ba492495f814107aa524c5bc8d9106aa345a0b0c0eb028202a403681610f7e1374571416181d607742e385e90aae11fc0648391257e02a4036812302ae226444689c705de1efc57440eb82820e4402181dd0b8e17a42ab847f0cca032496c9249003e17ac2748567257e473c054806d024645e400b816b03c60b240758ae114ca2b9c49c893b086205844d684d525024d7437f91c681d707445bb8073075203ac20381648593050496c85c703ba45e4054806d257e078c26e8d8a83c707748e785c7249217a42ab847f019205ac00f85550722048c00b8cdb03c62b844dc8ae683c707445bb83a907464c3c69e41d182ae226444689c716f6064e03989f282d72ab45c08d8319c2275c6cc40a98b8e050400b8025119e18b2036c5c703ba45e496c868700da355c0b580a91ae905ae0a08d5f03c617248e78b651ace0fb46b640a98152473c6b640a98b8e07748bc814100da357c2df92d91aae0bdc1c8812302ae10c444f888922d24afc6b3406d8722048c0e886af24be226429192d9028201b46a885e32732524c6ad8b5f06963412036d2d90d0e0744357871100da02a4a4d843125b205041c880430d0e0744357852d088e077400b85e3273219e400f87951db902a62f18d5280db0e4409186af24be19b447d88a10fbe226442587110b7a15b429192d903ba171c0a084ef13c612649ae8a0313fe280429b843301524e64a4981190d3e349c5ae8d0307ae1dec1a881470e7a0c74a5489bd02d60c7c16582c9032601b2357c1dd239e33320e8c1d103ba050426e91cf1add074634392d9028215b435782ef1ac2178c9cc85bb086235a40e88b668d5f13746ac468782821a1c26e8ad08d0f171c0ee9179159e4b645638687239e2ab2343c1411592278c2f18aca8cf3354c0398b608777258c74a4339867221241dd88228c0f0024289c51304fa0a1471445139c4a09fc72644db847a3ab21ddc3bb16c9112e0708402887f025406e8a3b0d36398210cc0690055050690e85890281053600b88e482832bb439d851502524a940ee921d0afa))))) (q (q (q (ReplayFast.packedGroup 6 0x2d345848347019e00ba027c04f054a015c31f8644809f015c31f8645009e09e4004404f8312015c01c8085007e0bcc102852b0402470c42e8dcf1c4e38847148dbd022e00dc213837b013647a441a87cf009e06a2067c00b0ff5021614d8e248073015c17f82f30312118410285ab0b5214ac15480cf04f200241ce885d0b82144c0428039090e039c6ea8e471b86393472480370c4a0bac253936d1069039e0c480090552144c01282ff05e604940c9837b1c6238dc6df8e331c5a129c07384051591064e0c480090552144c01285a90b560bcc1ce82ff024a32ec2028e3d1c7e370472184a7157900e615485c10a260094102885d0072064c6eb8dd31ba20dec0bd4193840a21740d581e31c6238d471b8dff0c3e1a0c0c941e3804a15642ad855d0aa20dec0f18dc502f653020f1c37b004a098441a88451056080c0f1817b041a38020f1ce41062e38120d5c205007e14ac02e81a9816600aa0bdc40504b2307201cc2a90a2637547238e4b1c5e370c72680370c360bac3418193106a380c3ff803902be55b2067c27900ae15442ac848d09220aa40c480cf02f61ba4303417b831236bc17f8e3b04ae01ac2ae9171004a102c58540cf801209f402b85510ab21234248863f040a0a940d540b18b56167c0dc40578162015c067833d021637ca067c0b100ae09e40048e2b0312394413e82a5031608142ac855103c602c402b8e5704f2002471581891ca209f41528e5f0c4a376c01b8461040a21746e482eb106a46bc439883b086e10d42538e59090e39740678039035239140bd83a8835309648f940b184f200240228189024a11842d585590b3e15448db829b0922122c14e80c703720c340bd8007050a06a202bc279001211840588e2700ae06242e0860680af373c1d6805711b618a40c48e25054a483471440b184f200240c482c50162391a162c18908c20b146ea81fd075a21bc8d78331067a042c6f5433d840a14ac2ac8551091a122c30480848663062410285250ab215445568331091a392442e80e71b850cc62928aad04f2062409283310c0e0abc0298ccc866300240c482050ab21544152818b1c9a0bac0d58dc310ba1242162c279001202c613e80b084f3062409282050b5614ac2ac859f0aa2320c0dc84fb133502c610282a50526062c13c80b1090e0b14192c05d283e1bca162c5590ab610cc32e88e68163169c29485590aa2122c1a784d8810b021405842798ab215440f1c491091a06ae371867111cd033e72b8e5f0c4a397c6e486830b56167c175883911ba1aa4335820f0486033a0d4ce551cbe088c6ec87930ef1049628885a70b3e1704261411d84fa001a029c1250586014c092841b08321704012811d0aa2167c2d5838903ca09e208ec0250356014c092841b0832104c2e082c5008606a40da937323aa1bac19285830b721b84376848f0c6e4b74003802515ae0c7c0f18343023a1e4c1c1432580a60c9409242c580a60494162832588261e7a162c053024a106c20c841325524e2c0298125004a089c1c286190826170419282878c6e14320d5c053024a0094082836b059504960128125036617040d68423255206ac00383e5067a16420d5c125035a009495492c30355037e1dd828701bd0496954812484cf31641d28c22824b1704012812503de0e140d78053082a06c41628331044e0d84a8e82668663483c3d2877f064b0d8413342c5824a06940d88025035e16748ea80530c6e1c4c2dc41738312253a092c189004a17044a740df86d23a52029c189036e4aa402981f30b8e40a2029c5c1004a037c113805303120c140d694e529ce0f4a06fc0250cc2014c0c485d3241e1e943bf82c50b820c1406f82f9035a010c09b84250842023437586ed0662001c92e811d064a078c1a1847308d230fa047c75b21ad014e0c480250c6e023c092817300a61864219c5291409014e0b98025031218dc219879d011e0494212861900a61c8421e4173886606240478025024a18640b9408f88661b84047841725a1023e3708433011e077c0b9408f804a0c24021818908664aa43ce85d3011e1bb49ec92e104f309e400344338c6e062401282270b721a3c3458443035a010c0da92ed22f2494c21993d8888718dc01285b908865454345868d0b8214940c481bf0e36065c0cd842107d20f42221c6890c2200940b78224886715442ad800700121dd413e82810dd617046fb440f874a2ae21f6c5b90b9a47520f1c1e31ff90f866f88ddf051a37aa1efc6a11da50f267598eab050a3a921dccefd1dc20a1476043ab88d2199c88c43a99bda372c2988df2872718ac0758f20823b3efc7fd82811f2501be183811d00dd0d567c99013051a3fea10cc55d0ab214ac10c40698aa6155c03441d586aa18ca0decf2903aa0a340de439188ea0e44142828d20710e46869828120dd0e3e74982851d4106f60de8f28871b001480a433b91ca009218fcfc505023e6a13cc0090502377a137c63b0092172a0f1cfc1050217047ca41e183fa0a1414a41a38bda17ac2aa9386829b053401241998f721edc2aa83aa82db436489f828120e9046608c839082b711dc07c87b50bde156c0d141238b2a0e3c04c4089804a005c0f985c70712022421040a99e6a0a1414690408107009400b814103e6020c21084250586171c1c492dd0dde1bb4054808900c2) (ReplayFast.packedGroup 6 0x78e1cb8d2483c315542af848d253d045e0728117081e2b42072c3a1074e2b146a284f51a9902960728465099608ec05241d187420e9c4fd41b38b1606ca0e0c1c1213e08ec77641c184aa136a0d9c76d08aa11c20d5ceb3047a3bf20d1cf7f012a162c6d8854109150666834902504923a6a0c9c4c502d905ee0a0800682bb0624177414d8dde1dba092c5090609045eae484fd146d020e0418111831202aa041c08304aa08f40c483c8810701640418249071e039e74c81af1ce9020e80e8285010606bc7c1409b848e09747484083879e095411e8eaa80b340ac83882491d41005e013939900b1002600480170826106c0cc86e70012005c20d84130345005e004808305fa050410280ff008a026c2fe8111002e07e4012829901cd044601280170cc2171c0f9831c810703fc0128027002e020c088811700760b3c0928299028504969cc8479025504460888008822f050407f8025002e2504961860e822303fc01280170836035c47240e7842206ea004c72901ce002405840cf81d606f2004c117019e17f408880ff082e05349cc8045019e18fc47c81170012105c8e780ff002e079c01280270b8e0e2423c855302824f6433285e710ca020c075812b09a210a2047c26b018e0a140478852822f005c196411191de084401240ff80a607cc25d92dc819f033c073c2c30381033e0a080530bc6020c47781e7004a009c00b80eb01ba194404d81bc818f031c88f87592239031e3af875b229902c60f982f48137196c012404f809e0b02042c01714a101ae821926720f9015e15a86950d122502027ca4b142a4a2a01ccb7300ea2c6201bc1090a35009e3a18587002e178c9cc85c72bbe4c048bc923d006e0074305802708be00e437386ef26761ee495d86cb0652057201cc209040a009c00e8743128206b492281df0d960d940ae40378072161c6d993012bbe00dc27286d10e5a0fd42864039802e1e24ad280388093025406e8a3b0d36399a01cc74312621b4c3678471059211ac368403786ca120201aca7d0f7e29ea017c56b0a4616fc92181d1113214ca004c525001646f42d485a70ab6167c01c80450536002408295c715164cdc2614009806a06bc01780ff006a0a6c8db8045040a16a42ad81ad009200dc1428009051e028c54d821901721eea01bc035035a46dc01c8037005e149400591bd1caa390c72d8db71bb2119c0b18b6c809300dc0178525001646f47238daf00d6392c2338b6c806b0a6c01c805703660c24178804f009200d40024057831202c201bc037007316a43624037806e0bc40c48525001646f401b82f303fa16a401c855b05360a140048a9b006a0e1c3dd4039806e149400591bd05e20bcc14a4037805e00e401b804f8b5616a40d9945d073900e614d8035001200e40d9830900920a140d980ce8093156c2a8802f236e1dcc2d4859f0f5200d40048e370446393472f837b0f26353a01cc02f006f470c183403585360114102828f014623c410985fd0c8a0862017c525001646f402285c1053606248e185cb05fa0b942fe802f042200240f0859f031216ac17e81b90b52156c15c800b0b3e06242d5829b05fa06e408482ed008a172c2fe82e5005e084400491b70b8214948de80371caa376471b8e5b1b8e36dc08b8034806f0a6c02285cb0bfa0624172802f0422002417e91c3236e149400591bd050a07f47288e2f1baa392c6e181171c8e08a401a815f0c9e36ba01ac427006e09c4280886e805f16ac2d488c90739002e00588470a4a002c576804c801716ac2d48189005e0bf418482f1007200940248057009e031c01a8e251c424ecc1498009073a0dec6988c27075e0d1c0058856806b062401782fd06120bc401c8057009e031c34e85ab0b3e021404d825904ae08fc107866b0caa50cc01a8db88137015c01c8025005e0bc418482fd031216ac2d485250ab6026c14992c100120e746178c1d1ca20dec71c409b831200bc17e830905e200e402b804f01ce031a042c125031200bc17e830905e200e402b804f018e00941498009010a039c61a4085804a096412b80e71ac2021404d8e311c6a36b425384871c65021672380851b5e129c2438e4881cf1014067c1ad1bd5031e71d8e451c5a1e6404d82930011026e1bd83af11aa215a02bc039005e0c240c485a90b3e0a943d4404f809200e4012802f05e20c2417e81890a4a156c2ae804f067e015c00482211c9a397c7148e43080a4b04617825904ae396ca178db680af00bc17e82f1009e0c5402480390612062404d8057054a390a04dce2b1c4a38841bd800b284d015e01782f10312013c01c8057054a3932042ce510a4a156c2a88773010a392a02bc31500ae0a9471b408584b230ba02bc40506f6002c8f8404f809200e40c58025005e0bc418482fd031208142d585a90a4a013c004839d054a393472f8e291c8638dc202837b02f628ac6988cf91cb619cc18b88e7287619aa027c0490072009401782f105fa06241108e4d1c52390c71b8405009e0444703404f8ab21544a2a94310921012614d8039831204942ac8551007201243038c83067a041c21c8490809300bc02481250ab215448db8491091604dc063403984de00be02b863f0cb600e40c48085004a015c17f855d009e45c401c82f3031216ac2d48279238600241ce8e231b9e38846d584ff06f6)) (q (ReplayFast.packedGroup 6 0x143431d86350de61b5c37d863f052a1e8c2c08001018e036c0a085190326046400b802101cb062421d8f3881b7062400381fd0aea1e4c1cc40c7831228340dd406d8312000400e8603040a01b40a083b7097e12ec003818f01b6031c9d285db0dba4ac40f087b881b701f405e80e4818f062400e93a50bb64ac40ce40318312059c06e850d006224844a0408f8312023c063875f050a214a06bc09f0cf902ae0c48ffc81530624801901b05163f62052c1890375015634b95150ade0c12007c189001e2504051828901f9003e0078128808706242e38941051209aa010ca3b0027100c3df80ea802326dc6c4400f83120044051800f0512004c32c860e8027062400782890022010c18583050312028c00981490396108a007c1890022028c05581250dde2a6c32888c90b2a1764a648453029a106c9738021001e011c01d85dd01b6001c0c480a480430624209841b26e6472c2e8828c802306244a080210022015409d4021831206bc4a04011831202ac4a086ef0dca1e8c004800701521e4c0088a8b0042035c0a98ef881af062403c81bd2306100a03cc07909360372010c1890156250437786e50f46002400380a90f2600440158055082100460c4816d072200440108023013e28240de84cb19d902ae0c4812501ae02ac3d18009000e02a43ac879319ed02a60c480a8835f010c02a830481af035c124414d83120c140d683b5084104960a681af024a1bea04cc5a50b56066c04c41af835e032e065876e829b09540d7814c84ab0624092894104930fe4379420f83120682106c1891282028c14b4125819610e409286e5035e04240e787630bc9073e0c488e4835f0db409440a5841e02941aa414986420e1c170860d04e904960c4843912820a240928261034104960c48439128219bc33a80a30ac20a240e080cb0ec61c341fb86990e36068207ec18d03620682065c439060a10440d782f9024a165432880fd036a15bc0a480ca824b062409241af83120c143a387710aa206d40d682d70132239204dc09b1dae06bc4928e96835f095414f419f820a04a20ccc4b9008e183a08bc005072503d6376929480bf1c341fb40318a8a014a000c18901ea2b5c36b87430002009c91280070062045c02b86e708fa1b940cf8603040e00542508aed14da168402f8f4503320ff40c3821b1311066610380510332262a0cfcad7000200c436992650d2211c493285a30e86143429d8ad7244a045c02b86e5105e190c576934c822f08140c5850c8063009c00380f515ae1b5c3a1800124ca1e142d885a90b46469c9128099006201ec286849308d618fc25082bb095220bc17e81b9141a04a408b8581052a0ff43c98d731ade1a6c5b38d0d186a16d48cb40f5800200940c4827300f500c60008205031201ea000c03103120094932878515ae009c37086dd13821b5c36f8103040e081429f85410002282c5098a07039e2622000c00703fa102487e9047210243ec15c8000806349942d485a3234e009c9128ad701ea062400386e10dae1b7c04c8031040a01b403e80bd01ca063a018d225234e03d401392650312001c2d485a30e86026456b86df0dae1b8436e828707c6272c3b685570a1a04749a6863b27d6063c08b91ad05760f740cf803127be19a416d8c2a81eb03d456b411d8d721432081c6d30a1503d6370831280f72b5c91285f3004e001c8d3922503aa0ff403d807d01ea34c43ca87931e6a1cb428640f5a34e0e94669407d93d20e9450c407b86da10840d681df0951014616082c51dd500c6081810b091e04241ee8031058201446638cbd031243ac1d0847a80a3014403d403187ba042c0818eeb228e00c4233914280f70f74081810b091e4aa407a80e1219e3cc475e90cb0492096c03d8751035e07c415f87b080a3062423d81f1023900c61ee810b01ea040c08480e11dd6451c87d8f5304b601448a1807d04ee4aa41d990cd22ea4274106882d0fd60d7c01881af20ce448c13e82a484ef43ec8a3825b1ca6452422090cd014621b413b86970e3501f68a3825b0556452422090cd0146194413b80bf0bfa4c92028c3dd1dd601448a3825b00660d7403e914b0fc61f948ec91af103a083484e92d50032457486682eb260e452483382a5031209f489142c5a286119c8a342c185823ba423491448583119416e42b9a1fa118c87c42b5841201b214ccfad05163e7a14bc2890cb10a5614c829480df196c09b82970bfe01ba10fc9410cb610e431f821e853b09f4761421f86220a6410f83cb0b1d0a564ed8295220d0a664ed828b04fa436a14ac28521650a46168865a84430a4414a827d04410a5679e8f3b0a623c22148cf331e6e14c4783428f946201c451a428d85ce0094abc81b90422183416f425399c21a945c1409b9dae094c04d427983b2034c95b84c884e30424486426fa1c243942338ec484d7028c0c642618146177c313871a839717642ca871a820304040e54249a1963af423390ce838308141048940833307040cc4229888a084c27b8a8c82f706240bd4223a3861e8a110cf511e8e14c47854193808a19920b6c16d03260a14146903e814b0d2c14690191f5a403c0528f20843306c48ea84c10635084e61e8291186d083e73a8e81051a3a2a101c64d071e0a341408ec28403356c0668bd083fb0ff400341f988e21dba0f3c1b10c8d) (q (ReplayFast.packedGroup 6 0x62485f41a3831243b20d0c1891ff105ae0c48e46829f062483141498312416a0a1c1891f1904ce0c48940825b06247b4411d83123f7208bc1891c4904560c48e48821f06246d740fb831206e207cc189073503ce0c490f0818b062483f40c3831243ba05ac18920b9023e0c48fa4810f06247e5407b83123a0203cc1891fd101be0c48ec680db0624793406183120e72027c1890729008e0c490c0802b062475d40078312399a002c0050b82001400a8023000e0094029927902e61054036811c800f06240118015004a001c0028053017a12d425f859d029249e43f8841f125a07ac0d685f10e36077c18282e30d721c0c0eb839f0f5e0f4437c801b08d64ac433881a101be0a3c1334023804a14bc0024015800a0094297800500a602f40c4800500a649e400a804f09c6008c0038025096a12ec05a86e100f2116c2018f0d05023c3a027c6030c16184430a946c802b06240378023000e001401283a50f7a1254027801d040e00542ed8987129a27644fc82c30dd60d341b6808d065d013e0c48023092a001c3c98025074a0014029927900f6104c03080bd0ba21ae435986ed0dc21bac18f844f0f66030c2d8870302d60af409892ed03464c7c027834280df0624003802500de0e944fa8005010e01ee08e805280df00140299279148e021c08e406183120094a998137021e071c0a740238836105c00281ad03be0c1431b86e10ad100160c48025004615cc0a18115000a105c047807b03120094003841b00c2076c0f781eb00de0e943de851717962b0c607813300e20b2c101406f8312001c0ed81ef03d60aa401280fb034e303c0378598811f050c00281150ae6008c0c48007236e076c0f781eb0836105c1548025238609cc0478c0f0b3201bc1d280f880df2bc45fa8071035e0312002c115004a06dc03782e505fe0bf44238189000e0014516900f203604b47f2406f828606dc8db8045022a15cc01282c3108e470c13980f3245e31a403785cf24b2163404886610ba2457c08b40f384e6470c0128847058646dc022820503760b2c7bf80f30ba2457c16c8116837709cc8e191b70312001c012808f181e24341c6825d05a906de08a80ce833b067414e8ecc833b0a141458eb68287009432881890286109420f8573004600944a08007033a09cc0d0c189000e076c0f5802507d206843de83a5198506860f18cf7034e0d4458041438312050c0f78025037606240a181ef004a18040d04143831200940a182ff0c0206dc0dd41438312050a0dbc189082a0704012800f0c02005a0d7c7f92b6903ee5fa8b0106b22e6a07cc189040a03e4003850d0c6a18fc0478cc2813b18142a640238312001c0db8025035e027401183330c0246dc8e1808f05ca106c20980fa836f062404e81af004a088c24f82730b2506be04e81af036d06760ce828504fa439a0dbc189004a180410f827319e506be0c4809d040a12b401282ff06da180414a8439000e1e4c2ba87591b4902760c48023004a027408a89410586106c209800f03aa0c041e693ad0c32138a08ac651004902760118025022a19440c481af013a108208ac189004a008c08a88e5035f06244a08025082e076c1e681d4822b062401281b7001e097c2ef86210422026409540cf83120cea011c3e903120d8408a842129f206bc0118189004a180442382230362196c21c85fb031200943ab924f0dce16b42618661059608c4003848f04ce0a3c1ef83c9048e0ee2011c189035e0d84a7c811507ce00943288061000e000425e8757098e0f1c13386e500460d6406741af831207b20ced0a5051642e20adc1891ff505260c484bb1281025e105830a80cb567c1d7403588ba1594032865c8047025c1f7809a804300240118035004102b63c289de806b009c55887bf1565008601385e3006a1a7401185c7247a4e64529801f0282249c5648acf159629c4563857b028a02b4556857d2b2214341eb8020806b2a9c01380230282165c0138023003e00d401385e3004604bc574939914a6171c91e8023003e178c0138049025e2b741fe8021804204e2097c7bf1561008e0c485c700464c52056c4eb0932114429185bb086202b2011c1ff003e008a095c1bf2a2903ae05188c90b2a19442ec80990bfa18340df893103fe1ce206ec12f298d012606e81890012178c00f93990b8e48f402440dd8312171c91e93e52732007c2f180eb0f7e025406e84031566399c01c807300e23102075c5c7247a4e6400f85e3004e062406e80eb012a04ac73340138312056c24f85c7003e052401385e3262a037400941498312056c24f801f0292178c06e8a3b1e99004e0098f4c832712e4023866482db10e4149415b8312056c0f8800682cf062494a800682b706247ff415383124b0c003414d807e50fc2fd85ca829306240048006824b06243c4815a81b70c2495480da804706241be86bd0c921ac42e9877d02e21e9437086d30a0a062436b877d00460814349859d0e3605ca034c0f7020a01a207ecf6308de3f2206dc1ad02e5031e1148213150e13f462240318312319430180c70062124cad340c7831225042ce8789033618bc9e4821902e500c60fd8172802f062428685ff0bf6000431d863f0c6a19043d182950de61b5c00b8009083e108c00393a505fa076c0d885750f26150c0188759080608846d140178312) (ReplayFast.packedGroup 6 0x7b40cd9299020a04940af811902060af429a81fa824b0774529410383c605843e087bf05021d0c01380ff158224d424f94b1024a4a6425883a715da11ac9a68103031504660f1802102c205a416283f103da046413c416180422bbc2fc853f155a16d40a28a5303222adc49f8a91013a02846a485e109d205845744279800217e20c8c19104f2008454882cf0502077452981fb06a60d9429c834920ad077616781450501064692d81dd032217e2167c751059700842fc42c581fe2b02161d23b01410a06010828107aa17e2140c5f9093e0a041d081ff15850196311879900ca1aa2160c3ab223509ee13d8073044d027633d882f0e86162c3ea81230e5a02740d941018fb20282002c00502010afe0028302833f00140cf40ad800a02b2018c0050061080600282008577001421f42b9800a0ce215ac0050d35061e002818682e300140b8429f800a28ba14ec0052b4d0a5e0028a0a852b00144c4428f800a284a0fdc00503f50a360028950851300146ad4287800a2f42142c005140d0a060028ace84fb001455c427b800a2b2213cc00515a109de0028d6284eb00146654273800a2d82136c0051a5509ae0028bd284d300146964267800a2d8a130c005141d09560028d68849300146b7422f800a35d2114c0051ac1089e0028b5e844b00145b3421f800a2c2a10cc0051a5d08360028cf883fb001469441f3800a2d320f3c00513d107960028cd283c7001455341e1800a2f520e9c005178107460028bd8839f001457b41c3800a0dca0d2c0051a61037e11480df01ce09ec00a416f8782258203ec00503a201f2094c0bd108e12fc106808b800a04a2005c525001646f2028c16f091e028200bc0510c0210e42e086fb011618042e080510432011421c80a5034a079c3098205002d022e0f480a480a3001409b8439108e0814094819f0212043407b808b03ca09e405083dd07ea01420e0c5710b6e47ea0dfce611e36119c78f419187e60002050c1e1014206a40c840a1814225cc0df84ad17c106fe05081c103c102860f080a1032105162d0849281434b0c2f181bf004e050405081e1004203340e189ed1a6634e49cc849909de2d3c3df8145039e34ea0e1c0210bc606fc013814103c2078c0e1854b0f7e35e20e1c1e10bc606fc06681c3102a1fdc0a08d7b273213bc5b981d31881078e0f080210bc606fc1ed81410efa0c3c1ec8cd4814307840c8814103c607842f18027258607fc09a80a1037e00840f981c117c107ce0f081f30f7e35e490083d883e707846bd956f07b1078e0f0819103c6009c66d41e383c633743df81e083df02f418c847b09ba09220f2c363026e060a0f1c1e106fe06420f0c005198d073e2b9877d094a4c2a0d4c4e1003d062e0c586428323336424f8191039e45b40d441cf8f861f040f08cdc832333643e181fd0f82127c0e781e11a76362c5f08a290742124c0c8853f16e636140a2880f09d22bb40b08d7b09da06fa0f0c3d5074227b410b8d38839f33643e081ff19b906a60ff84ce818303040d441c18f7e2f7c3e0802717b906fe0028d53038236040df87bf1afd070650f84ac837f06fc0138d7c837f00146a987c11b02287c10b41b5a836192ca0d8a5883133f642158f6282df063c0df846901be029a095c2270c6e0fb4a7f4121885a0482092c931024720bc082c6d30d9e11c207fc3a3093d03e60f8922a81d703ac60d8983095903ae00280eb182e304c01387bf183103ae0028854819f02bc0678109039e06d410f818c819f042418281cf153603aa058c0bd000a1b843758105021a0424113816f019e18dc2dc86110f0e089428687390162078c44b40cf800a05bc11386e10dd60c1417c85d5016248d4aa4950f0b4646e42f5809b04d102c60028135253208bc2aa809b2ace09a2044d39902822de202ac1452465014e1b28035800a0fd2012c743006a1532004c5a30b6203ea002c02503de09ac0298009000a104c0f08a9b29e1014e01281ef04aa3ea2012c009000a014c01283e507f24582029c05300aa049401281330836073a02ac055011200141f281e080ab022401280b100aa028c2ec80f880ab00940928053011209842ca80b103122324067859f0b9a0152067c12500a602240028261082e066c012812b03c902c60448c87000902260f98053024a033c0448053024a170c07f80b1004a105c09185510bd103fe0128aa10446048a029c0ff00a604ae00285d1038103e6a3e81ad000a066c07c81251542062401283051192165409542618146009411181cb0fe1070601283e50381049612a8267000a07840128267000a095413081b10249099e0f98261804a196c2fe834104c2099c135c25528f9099e20982e5009e00240024261804a097e2e080a484ab00241f2800483132c0c00240a78312029a124c189056907f60c481fc80af062402b422983120eea06fc18901bd088e0c48288844306248e5421f83120f8210cc1890c0d085e0c482f684070624101421583121342109c189042908460c482ce83cb06240f240c983120322105c189057d07b60c483c483d706249d541e3831209b20f0c1892a3900a60c4802883b7062410b41d78312268a0c7c189031d07560c484aa838f062446641c18312185a0dfc18927d906f60c493c2837706248c441b98312392a0dbc1891e8d06be0c48edc834f)))) (q (q (ReplayFast.packedGroup 6 0x5600a801700a6000200dc1ed00fa11ea00bc023028a005c01a80490da612044b0876f0aa6057410587431b6a0284000801b027a04c4025837104de004c0458aed005209944cf4029804202842908029036a0ada014c2c10375004605084fd0021006e99d85b10b4603ec00d801302161be200dc76f0d5a1d0c6da93490e5a00a4050809503f609bc0ac808b053608b400d83d0806b005c240802302ba082c01487431b6a127c2788765058e139401a86d70dba43a47e490e301961e4c0ec81b515da339a00bc02302ba082c0a280290e8636d4050849f003a081c10281df007a01340358013002e06b473f404d930e0e8c4cc4023828a00a43a18db501421ab424f8023003a081c102807d0276077c147828d04c21c3c0268295007a026a026c65f052a01dc576828509ee1032011c14500521d0c6da84810aa2008c2788765058e139436e86d700ae032c03f8aed08f60cdc0c3809880471dbc396802302b20124369933b0b62168c24089610aae00a402681ad00be006c1e891c30cb60a94379405f8902008c02486d312c21dbc3968159045901360e680fb00c6035a011c0490da61d0c01180490da64cec24089610ede1cb438e81450e8636d41158155009a13240fd82ba809b16b436985532a4e05bc05440498ede1cb40fc86cf0a9900d63b2846b05f602b2014c1ed12621b4c3a186cf059211ac0fc401f88e2149c02f401780ea0082009c015002615cc0ff86e102e1004e961847d002607b403e849e8027004c961829c8027004c0aa82fb06ca0b1c38e872d090228142a681f704561322009c015002e0b1c3a1802328761b3c36981f908e2158c3b6801305ca0bf42a4821d015e01a40904013802a1d0c01186cf0da611c4370809d058e14fc00080350962190c009934c802f005c961801508fa04240cf801f026e4d3c01186e52a821b84a1d80832ba1008e94c80350f71007e0e180b1019d005e00b8023057251742e0801e804711f40f4819f00f1005e23e81c303d2005a00fc27108f900560ec8028802704a405f400b810e01ec12d80aa800f001c009800b236e029c086808a8027001c00986e5000e004c00586e7014d004e00a80130016029c051849f0b8e14640c6810f0141005606980068027005400f800b000e004c1018283093e008c08c80d50141008e24f8023006f146405040238dde03da00fc00b000e039c0a4814f002a008c00986ef016a0cac232849f00da028401b801e8047002c0a4801501ce029c08884670045002e24f804d00160122026c047009a01bc0818446809b001c0868105231e127a00ac0070dda1bac06d400b8a82001c07a849e800f002c00382ab002a01bc02640158016001c00a82aa81871244050400782a6001c026c0210426127c00fc09f0282178c00f866101b1001e00586e90042001c02680238142005628c849e8017031407280e90872013405080230186054c074800b002a198414840e5908e03a2062c0e90872008c0a98021000e064c25c819901ca038c07f400b81d2054c01081170016047200ac11501d20494096884701e60314009801505a6068a096c43901d10496009801501d2008c0a9802101c603940c9811d8872001a08ac0e902a6028c32c8c8281d304cc05182230396083a061c50f093d008e0a980210426027c01180c3036203a4111818d026503a621c8847014d030e03d80e9010d008e0a980210426027c00980c3022a056c13f81cb004501be8be849e802b01bc13f80148233069c2328022821f043c0b58467037104160f8849e8207145424f40ff8026084413f8c830029001e15780e1014e03fc24f81af0282178c28c801f0cc20284a0781db000e052c100829f0862033413b40ff81c60abc07080a702f6198424f85e30a324e6400f80a102ea503c039827b036e10c413340fd80f602ac23381a0809b01bc02680f281ef0f0c23381a681b7127c06d814101ee029c0b3844681ef011c05340db8fb2127a06ac5852721034e24f86eb2586012205ec07b1cf2071c7478e8b016f1a0c03240a9892e139a04cc2b50779020612f817280f304dc0c18017802e517417280c92975013623381a2808b022c15040418286093c0554033808a028c04c80fb0ba22a2c07085cd009a174c32883750082035403c900f006602a42988081070e0b942008183017a099a040c0d5009a10e406940339d16013480780330026035417f82f3030602f47f98fe52ada101412b880104ce089c3f48431010101e602091c90516035402680a9016e0b940c1807881ab3dc4145812c81a702dc8078e8b202a3f94151861c816f0a2c0d0811d03ae02dc36d4041809a3f3c0438f631faa034c17282ff1f8e010405440d39faa01340c180fd04a647240c440bdaa220a2c05e407980f204b403d81d702c6094a05ec079025a058c03d40a7891e029c05040b78d4a3382052c51d014100a605281ef0c2211ec0148195015e02f424f80d500fa128c2e992370efa15cc8ef85b301b6157409f40a588f600a432880af016e0b6407b8173015e11ec0698029016e0b6407b8651017a03fc0bf80a481ff034c27085fd0c0a1b3c2a6829c81a7034c2594021804207fc07f40218042127c07f81e3076203fc4918103042e0a02081c27d00421f0c56040ff83c60584097810303c6058401380ff0f822b02081c2cb0e86) (ReplayFast.packedGroup 6 0x3e1c0088fc904a250cc73d4011800a379c0018655101a5154a1982311cf6002c033802900ea013a002c0030caa00140089433001500464068002800b000c00286e90265002e3428020800b0014008820e800b002c001880d0caa0014a198013049a092c73f400b800619540c2800b0006515c4068655040e007c0cd8221247e1074318862f041e001400982b103ca0934453401f8016000ca2b880d06fa083c002801303b6093400f8e82801750bc001c0230006002c22680330fa600bc01d805d040e04cc051802b0a56507c01c402f8006002c01987d3089a008c9548081005e093c6ef803b00ba081c00280c1085a017c0bc94c7030205dc1919534805f002c040844d000600cc3e9805d040e01040118fc10f5a012401783790182007408d81bd077d00ce12182371f29007e00e83770079002e2e08033003e01a4011800b05261eb4024400b806601a4001802300160a4c17f80bd04b6405480b8fe300da3f02019c01f0006008c17e82ad0102115c37a804d0065007e001801f0b820194145829904864052032c023000601a42e082ff00ca007c17e84cd00d6090c7d08fad00da0a4c7ce406d86f602da035d0151fc60a4c7e0837b023e335a034c2e5004501967d88243202d007e04782430155000e0118fd300063e7c11e8f870b8208f47c3945d1f66020417f8fd9010e3f5434182e503d60192001cde70046007c001832700925174226805d283e4aa401cc0d10de9000e00f8087004650c4a1d844d1fae000c2e0945d05fe3f540f58fd90d02019200fc02306460b94a18844c800708cc0a6884706ce030c00f80030385008e9aa85c100463f4c7e4825d1cf6091c1928f9e8047008c12c824301763e8c02e8039283e013437a4039a6aa008c12c80bb007e090c7d1805d1bd2017c01c800300d2008c12c93550176090c7d1805d007e017c01c8003046a054492b4023a6aa3fc412b823f1d123eac02e8231007e195c37a804d0cae1bd402e8def00be00e4011806987160544a18404f80a20002024c1d5009e007201ec03d05664dba01ec20700d2017401d803d06fa028c015820f0092017c00240699e263f1c73e80e3007a0df41078004805f401c7c7824f1f99007600080271986006c00e87bf1989007610c802f0002524c0e9804b003a178c080857704d900be10682190e7a00740a3801b034a01a400081a90282178c0e981fd04da15dc0178051252a09a2034c1010001012e028804b25b9018e01b82c2803b007400081f3004e006c5ac87bf16b5018607087768073038401c405f81c2023202cc0e11515015e070838080a70384045402182260082028c51f004101360838020809707c4010402f886200ba024c19701b901162dd8156807b1804149403988c2024201ac461088d00c624480a08053120c0504025890e0282011c4850141007e2c580a0803b4e64000401b897a03e400040178282000200ac0cd26be1cd409c889507fe1fd407740139f0e39d40718f0c801f3a3c9668fd88003003c8f0800080234aa4040400f800207fc00084bd00021f5c0078011095a27d40fa81e6802300043be85d323be1c3c2b9869d0026213493c849f074212b41028209051e0a14130829709da063c25780a4801f0f54000400588f60082001c58d0141000614e8145002a0004958801d007100060018015004214fc00b8365028a127c000858b0cf60f8c17f8005013a1f54007807112b20a32007c01f0f2a2752002c0450a8223a411988768003000c00a8021002e0d940008743014201d400280450b82003c33a866f0ece00a400d8097035a0b32007c5c1008a23a4119943b0df212ec01a4005802a008400180a100ea005c24f8011000a081415f82e50fc211ac9f3945d033a2bb2002c145002a008400180a100ea004410a801706ca003c576800500460b1c01840239466291c4f2812712bd006e103943b0a99001600a8011001e2bb400b836500021d0c43c8005287650e4378899f0a410016008853f002a003c576934d0c864f9c43c87430eda05140108003014201d410a800100361b9c29081f7133e28cc51f800513e5004600a80210006028403a801706ca00043a1849f0ece1da438e872d05fe1f54474808b15da007c3ca801104361b9c290933b0b4616c43c393190172267c22c946c803f06ac02c4003802a008400b8365028a000424f8023007200f400182a901160114163809d15da028400f80c701e21fdc45d80490f2a085477b8db71d161da439682e90dce07ec0e4802502c9012662c81c1189100f60a28017002a127c011803906ca03ac010853f068a0bfc2e082a70142007c10a8c59163231542da89848007051400b8015093e008c01c8031000500e63a180952562162c09185f506b500c63a1867509e21d9c01484b100ad008e0f680228007005429f80310d9e1b4c0918471003e000c9f3800f15d9000e2a086df2552014457685af018e000a018c0150a7e005c1b280010e861bcc37c8541097600c41198877006b1484a1c899e80631bcc37c84bb0e864a641be933b0f0e1e1400a81b3003e148406f85af0a1611640be40298dba13c2001c6df00061522011c04d0529007e0508015004205140398039131a0ad200dc0a100ea086c10a8010802b005c24f80130036005449886cf0da6007c0cd878908f60fe401882e500c1)) (q (ReplayFast.packedGroup 5 0x15e40398003035a06a42f1802700162f8c5f385bf07d61274a918bec8017005c0008027005201cc2f1800b1b1e001e279833508a2001c2cd95188017000401380290bc60054675400780e6224444a880b0fea015420580f0800b000c0d680010b8e018c9cc81a90bc600a4002800680134d7c93a9334800f005c11381cf04e616fc9af888f110a5554217843128f2099a002c0170f7e00042e38063273206a42f18029004e2dec57f8b7726be152c0668895001a20645a492010389000e00085c700c64e6401492dd239e00140098003000e1bbc02b80fc800f000c00085c700c64e640d485e30052507402b81da8007005c00085c7000a02cc2f18003277e4b7436f86e90036018c9cc802900ae002c8e780130bd215445fd81a9283a00243c9800f29fe1c0c2b780068007002c00085c700c606a42f18029003600045fd939900061aac00180570f2a12dc7ea80730812087a005c0010b8e018c8e7800500264b740d485e300521bbc376808500024e6402b80090f2a1a8c25b4009a83a112c0df40078002171c2f4855500121eca002c0010b8e018c9cc80290016001c02980048017005c0054005802e00042e38063239e2fec96e84e90bd2159c00d801d002215449cc80290f260e9400f80fb027a016400c809f00c2003c00283090085004600b80010bc600a40088229049208bc12a875b25e5007600b80010b8e17a42a885e300520abc04383a107fa101c0108fcd1f920bf40b9891300390086abd801c803f066c00e4013808e2bb401a40118bc609549cc81a9044a1cd40e8400d826a0072005c03b00c2006402c4005803604aa001c00500220204001801f00160034120808f1f3a170417f8fad05ca3ec40368fa0801b000c00f800b05fa0044040800d003a0b9406483be801b00440058003003e0b940f5400b80060014005824104ae3e8a005c003000a3e7c1228fc88007000c96e80008007004400186e30dd204cc0068021004a22bc026805b00ae002c0099256801706042fa800a804300440408133000a39e403d8e7b1cee3a347458e85096e08fc31291591cfe234c17291af038e098a008c005000600440b682cd003f007c11d82411f0d007e00287d11f3d004600280030022007c0108031004600ac7d14023800600840188011004600ae0c080570053012c0004023803e49bc7c540219716000200fc005003e3e7c1258f82803f08fc11c8f868027000c01886f7000201442c48056802305b4001400b807e002c0bb805b0125002e01f863526ce00b43b1836f06b6024a002c003285e000c32a91e30006002c00286350caa000401b8bfb005900160018655000a) (q (ReplayFast.packedGroup 3 0xa4279800f019a001c004935f00e622543fa80ed008a006c5c14007802e003c00280010b8e018c014801b0112001c114400f802e001400085c700c64e640d4800f0022006c5f2401180520fac039801b1601003e00181ad0002171c031800b28f200140d4801b17dd002e00b8047006a112431e9192800b005c00181ad0002171c03181a90bc600a400280730af2002c007826b050e0fac2df81e12a461272007c017001600042e380630052001403981a90bc6003c100828929ba13cc19a84510fe6166c283400f805200042e38063000a01cc004800b0bc609d2003c073000d002e00b80290002171c03187bf000a) (ReplayFast.packedGroup 2 0x10352178c00280070012000c00d8be88013005c00380050002178c00d8d908007001c00181ad0002171c031800b28f200149cc81a90bc600a427c801b16fa366c12a80730862009c6ce835707f611b40068813089655bc6844007800606b400085c700c6002ca3c80052732)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32863 : (runProg 6 (evenMask 217) (s32863,get4 s32863 0) p32863).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h64 h70 h78 h84 h87 h90 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32863 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3417,(R Z7367 u16 16),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4554,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u64 Z1632 64),(R Z5324 u84 84),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2509 113),Z6362,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z166,Z3656,Z7504,Z166⟩,⟨Z1100,(R Z4788 u84 84),Z1100,Z1100⟩,⟨Z1879,Z5458,Z1879,Z1879⟩,⟨(R u49 Z2682 49),(R Z6770 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z388,Z3866,Z7667,Z388⟩,⟨(R u90 Z1349 90),Z4935,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2076,Z5661,Z2076,Z2076⟩,⟨(R u49 Z2902 49),Z6876,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z611,(R (R (R Z4260 u23 23) u84 84) u87 87),Z611,Z611⟩,⟨Z1477,Z5044,Z1477,Z1477⟩,⟨(R u107 Z2271 107),Z5800,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u109 Z3139 109),Z7260,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3493,Z7401,(R u65 Z28 65)⟩,⟨(R Z957 u23 23),Z4596,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R Z1674 u128 128),(R Z5366 u84 84),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u49 Z2526 49),Z6450,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3715,Z7552,(R u70 (R u65 Z225 65) 70)⟩,⟨(R u70 Z1137 70),Z4811,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u109 Z1931 109),Z5494,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2743,Z6789,Z2743,Z2743⟩⟩,⟨⟨Z455,Z4004,Z7769,Z455⟩,⟨Z1387,Z4957,Z1387,Z1387⟩,⟨Z2097,Z5699,Z2097,Z2097⟩,⟨(R u90 Z2979 90),(R Z7064 u16 16),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u109 Z663 109),Z4328,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1521,Z5213,Z1521,Z1521⟩,⟨(R u109 Z2315 109),Z5855,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3205 u128 128),(R Z7309 u16 16),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3553,Z7421,(R u65 Z65 65)⟩,⟨Z995,Z4688,Z995,Z995⟩,⟨Z1772,(R Z5388 u84 84),Z1772,Z1772⟩,⟨(R u113 Z2558 113),Z6550,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3765,Z7599,(R u78 (R u70 Z290 70) 78)⟩,⟨(R u120 Z1243 120),Z4854,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u70 Z1989 70),(R (R Z5537 u23 23) u87 87),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u120 Z2776 120),Z6813,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4044,Z7792,(R u90 (R u78 Z504 78) 90)⟩,⟨Z1411,Z4993,Z1411,Z1411⟩,⟨Z2205,Z5732,Z2205,Z2205⟩,⟨(R u107 Z3028 107),Z7128,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4384 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1554,Z5258,Z1554,Z1554⟩,⟨(R u109 Z2356 109),Z6130,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3280 64),(R Z7327 u16 16),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3613,Z7457,(R u65 Z125 65)⟩,⟨(R Z1063 u23 23),Z4745,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1837,(R (R Z5421 u23 23) u87 87),Z1837,Z1837⟩,⟨Z2636,(R Z6732 u16 16),Z2636,Z2636⟩⟩,⟨⟨Z353,Z3820,Z7645,Z353⟩,⟨Z1306,Z4880,Z1306,Z1306⟩,⟨(R Z2044 u111 111),(R (R Z5560 u23 23) u87 87),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u120 Z2870 120),Z6851,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z567,Z4116,Z567,Z567⟩,⟨(R u90 Z1440 90),Z5014,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2239 107),Z5766,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3076,(R Z7175 u16 16),Z3076,Z3076⟩⟩,⟨⟨Z809,Z4496,Z809,Z809⟩,⟨Z1599,Z5283,Z1599,Z1599⟩,⟨Z2476,(R Z6235 u16 16),Z2476,Z2476⟩,⟨Z3341,(R Z7346 u16 16),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3433,(R Z7373 u16 16),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4560,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u64 Z1640 64),(R (R (R Z5333 u23 23) u84 84) u87 87),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2513 113),Z6394,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z182,Z3675,Z7522,Z182⟩,⟨Z1108,(R Z4792 u84 84),Z1108,Z1108⟩,⟨Z1883,Z5473,Z1883,Z1883⟩,⟨(R u113 Z2708 113),(R Z6774 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u70 Z393 70),Z3881,Z7698,(R u70 Z393 70)⟩,⟨(R u90 Z1353 90),(R Z4941 u84 84),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u120 Z2083 120),Z5666,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u113 Z2934 113),Z7041,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z615,(R Z4274 u84 84),Z615,Z615⟩,⟨Z1504,Z5054,Z1504,Z1504⟩,⟨(R u107 Z2275 107),Z5809,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z7296 u16 16),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,Z7406,(R u65 Z32 65)⟩,⟨(R Z962 u23 23),Z4614,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5373 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2530 49),Z6478,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3721,Z7570,(R u65 Z233 65)⟩,⟨Z1201,(R (R Z4817 u23 23) u87 87),Z1201,Z1201⟩,⟨Z1964,Z5501,Z1964,Z1964⟩,⟨(R Z2756 u56 56),Z6796,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z483 u26 26),Z4012,Z7774,(R Z483 u26 26)⟩,⟨Z1392,Z4961,Z1392,Z1392⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5709,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u90 Z2985 90),Z7078,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4340,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5217,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 Z2323 109),Z5978,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3209,(R Z7314 u16 16),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3561,Z7428,(R u65 Z69 65)⟩,⟨Z999,Z4704,Z999,Z999⟩,⟨Z1780,(R Z5395 u84 84),Z1780,Z1780⟩,⟨(R u49 Z2577 49),Z6578,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z300,Z3794,Z7603,Z300⟩,⟨Z1266,Z4860,Z1266,Z1266⟩,⟨Z2003,(R (R Z5543 u23 23) u87 87),Z2003,Z2003⟩,⟨(R (R Z2810 u23 23) u56 56),Z6823,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u43 Z531 43),Z4064,Z7804,(R u43 Z531 43)⟩,⟨Z1419,Z4999,Z1419,Z1419⟩,⟨(R u43 Z2216 43),Z5741,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7139,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨Z756,(R (R Z4394 u23 23) u87 87),Z756,Z756⟩,⟨(R u90 Z1558 90),Z5263,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u109 Z2360 109),Z6162,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3317,(R Z7333 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z139,Z3617,Z7463,Z139⟩,⟨(R Z1068 u23 23),(R Z4768 u84 84),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1856,(R (R Z5425 u23 23) u87 87),Z1856,Z1856⟩,⟨(R Z2651 u56 56),Z6742,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z372,Z3830,Z7650,Z372⟩,⟨(R u90 Z1337 90),Z4887,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2049,(R (R Z5567 u23 23) u87 87),Z2049,Z2049⟩,⟨(R u120 Z2878 120),Z6856,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4200 u23 23) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1449,Z5021,Z1449,Z1449⟩,⟨(R u43 Z2243 43),Z5772,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3094,(R Z7179 u16 16),Z3094,Z3094⟩⟩,⟨⟨(R u78 Z814 78),Z4514,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R u127 Z1605 127),Z5296,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R (R Z2484 u111 111) u128 128),(R Z6254 u16 16),(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩,⟨Z3355,(R Z7353 u16 16),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3462,(R Z7381 u16 16),(R u65 Z20 65)⟩,⟨(R Z905 u26 26),Z4568,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1653,(R (R (R Z5338 u23 23) u84 84) u87 87),Z1653,Z1653⟩,⟨(R u113 Z2517 113),Z6414,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3683,Z7532,(R Z190 u84 84)⟩,⟨(R u70 Z1124 70),(R Z4797 u84 84),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1887,Z5478,Z1887,Z1887⟩,⟨(R u113 Z2718 113),Z6779,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z397,Z3976,Z7736,Z397⟩,⟨(R u90 Z1358 90),(R Z4945 u84 84),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u120 Z2087 120),Z5675,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z2958,(R Z7056 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R u45 Z634 45),(R Z4292 u84 84),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1509,(R Z5199 u84 84),Z1509,Z1509⟩,⟨Z2294,Z5821,Z2294,Z2294⟩,⟨(R u64 Z3169 64),(R Z7300 u16 16),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3517,Z7413,(R u1 Z38 1)⟩,⟨(R (R Z985 u84 84) u87 87),Z4640,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1742,(R Z5377 u84 84),Z1742,Z1742⟩,⟨(R u113 Z2550 113),Z6506,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u70 Z276 70),Z3737,Z7574,(R u70 Z276 70)⟩,⟨Z1218,(R (R Z4823 u23 23) u87 87),Z1218,Z1218⟩,⟨(R u70 Z1973 70),(R (R Z5525 u23 23) u87 87),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u120 Z2762 120),Z6801,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4022,Z7779,(R u90 (R u78 Z491 78) 90)⟩,⟨Z1397,(R (R Z4968 u23 23) u87 87),Z1397,Z1397⟩,⟨Z2175,Z5715,Z2175,Z2175⟩,⟨Z2989,Z7099,Z2989,Z2989⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z4350,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨(R (R Z1545 u14 14) u26 26),(R (R Z5226 u23 23) u87 87),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u109 Z2327 109),Z6005,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u127 Z3255 127),(R Z7318 u16 16),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3582,Z7447,(R u1 Z89 1)⟩,⟨Z1003,Z4736,Z1003,Z1003⟩,⟨(R u43 Z1789 43),(R Z5401 u84 84),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2603 113),Z6594,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3800,Z7608,(R Z323 u23 23)⟩,⟨(R Z1278 u26 26),Z4866,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2018,(R (R Z5548 u23 23) u87 87),Z2018,Z2018⟩,⟨(R u120 Z2816 120),Z6833,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u107 Z548 107),Z4082,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1423,Z5004,Z1423,Z1423⟩,⟨(R u107 Z2226 107),Z5753,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3052,Z7143,Z3052,Z3052⟩⟩,⟨⟨(R Z774 u111 111),(R (R Z4410 u23 23) u87 87),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u90 (R u78 Z1562 78) 90),Z5269,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6190,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3322,(R Z7337 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z158,Z3633,Z7479,Z158⟩,⟨(R Z1090 u87 87),Z4774,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1863,Z5444,Z1863,Z1863⟩,⟨(R u120 Z2660 120),Z6755,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z3847,Z7655,(R (R Z379 u6 6) u16 16)⟩,⟨(R u90 Z1341 90),Z4901,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2054,(R (R Z5575 u23 23) u87 87),Z2054,Z2054⟩,⟨(R (R u120 Z2887 120) u128 128),Z6864,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z593,Z4216,Z593,Z593⟩,⟨Z1458,Z5026,Z1458,Z1458⟩,⟨(R u43 Z2247 43),Z5780,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3101 u128 128),(R Z7184 u16 16),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u78 Z818 78),Z4524,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u127 Z1614 127),Z5304,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u49 Z2491 49),(R Z6278 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3390,(R Z7357 u16 16),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3467,(R Z7392 u16 16),(R u65 Z24 65)⟩,⟨(R u90 Z926 90),Z4582,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1662,(R Z5360 u84 84),Z1662,Z1662⟩,⟨Z2522,Z6430,Z2522,Z2522⟩⟩,⟨⟨Z194,Z3707,Z7536,Z194⟩,⟨(R u70 Z1131 70),Z4804,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u45 Z1892 45),Z5483,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2726 113),Z6784,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3992,Z7748,(R u65 Z434 65)⟩,⟨Z1365,(R Z4950 u84 84),Z1365,Z1365⟩,⟨(R u120 Z2092 120),Z5688,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R Z2972 u26 26),(R Z7060 u16 16),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4306 u84 84),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1515,(R Z5205 u84 84),Z1515,Z1515⟩,⟨(R u45 Z2306 45),Z5840,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3176,(R Z7304 u16 16),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3525,Z7417,(R u1 Z45 1)⟩,⟨Z991,Z4668,Z991,Z991⟩,⟨Z1756,(R Z5383 u84 84),Z1756,Z1756⟩,⟨(R u113 Z2554 113),Z6526,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u70 Z285 70),Z3760,Z7593,(R u70 Z285 70)⟩,⟨(R (R Z1225 u23 23) u56 56),Z4849,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u70 Z1982 70),(R (R Z5530 u23 23) u87 87),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u120 Z2772 120),Z6808,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u78 Z498 78),Z4037,Z7787,(R u78 Z498 78)⟩,⟨Z1407,(R (R Z4974 u23 23) u87 87),Z1407,Z1407⟩,⟨Z2201,Z5722,Z2201,Z2201⟩,⟨Z2993,Z7109,Z2993,Z2993⟩⟩,⟨⟨(R u78 Z720 78),(R (R Z4376 u23 23) u87 87),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1549,(R (R Z5232 u23 23) u87 87),Z1549,Z1549⟩,⟨(R u45 Z2332 45),Z6022,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R u127 (R Z3262 u111 111) 127) u128 128),(R Z7323 u16 16),(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3599,Z7453,(R u65 Z115 65)⟩,⟨Z1007,Z4741,Z1007,Z1007⟩,⟨(R u107 Z1827 107),(R Z5410 u84 84),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2616 113),Z6666,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z348,Z3814,Z7627,Z348⟩,⟨(R u90 Z1283 90),Z4871,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2029,(R (R Z5554 u23 23) u87 87),Z2029,Z2029⟩,⟨(R u127 Z2827 127),Z6844,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u107 Z557 107),Z4102,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1433,Z5009,Z1433,Z1433⟩,⟨(R u107 Z2232 107),Z5759,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 Z3063 64),Z7158,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u78 Z805 78),Z4470,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1573,Z5275,Z1573,Z1573⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6218,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3327,(R Z7341 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z162,Z3641,Z7489,Z162⟩,⟨Z1095,Z4779,Z1095,Z1095⟩,⟨Z1873,Z5451,Z1873,Z1873⟩,⟨Z2668,(R Z6766 u16 16),Z2668,Z2668⟩⟩,⟨⟨(R u70 Z383 70),Z3858,Z7660,(R u70 Z383 70)⟩,⟨(R u90 Z1345 90),Z4928,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z2062,Z5653,Z2062,Z2062⟩,⟨(R (R u120 Z2891 120) u128 128),Z6871,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z605,Z4236,Z605,Z605⟩,⟨Z1468,Z5034,Z1468,Z1468⟩,⟨(R u43 Z2251 43),Z5793,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3105,Z7206,Z3105,Z3105⟩⟩,⟨⟨Z823,Z4542,Z823,Z823⟩,⟨Z1626,(R Z5315 u84 84),Z1626,Z1626⟩,⟨(R u49 Z2505 49),Z6314,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3399,(R Z7363 u16 16),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3418,(R Z7368 u16 16),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4555,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u64 Z1634 64),(R (R (R Z5330 u23 23) u84 84) u87 87),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2510 113),Z6366,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z167,Z3671,Z7506,Z167⟩,⟨Z1102,(R Z4789 u84 84),Z1102,Z1102⟩,⟨Z1880,Z5459,Z1880,Z1880⟩,⟨(R u49 Z2688 49),(R Z6771 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u70 Z390 70),Z3868,Z7673,(R u70 Z390 70)⟩,⟨(R u90 Z1350 90),(R Z4937 u84 84),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2077,Z5663,Z2077,Z2077⟩,⟨(R u113 Z2924 113),Z6879,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z612,(R Z4266 u84 84),Z612,Z612⟩,⟨Z1493,Z5045,Z1493,Z1493⟩,⟨(R u107 Z2272 107),Z5804,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3141 109),(R Z7293 u16 16),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3495,Z7402,(R u65 Z29 65)⟩,⟨(R Z958 u23 23),Z4600,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R Z1675 u128 128),(R Z5368 u84 84),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2527 49),Z6454,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3716,Z7558,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u70 Z1138 70),(R (R Z4814 u23 23) u87 87),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1939,Z5496,Z1939,Z1939⟩,⟨Z2753,Z6790,Z2753,Z2753⟩⟩,⟨⟨Z459,Z4006,Z7770,Z459⟩,⟨Z1388,Z4958,Z1388,Z1388⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5700,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u90 Z2982 90),(R Z7066 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u109 Z664 109),Z4334,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1523,Z5214,Z1523,Z1523⟩,⟨(R u109 Z2316 109),Z5860,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3206 u128 128),(R Z7310 u16 16),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3555,Z7424,(R u70 (R u65 Z66 65) 70)⟩,⟨Z996,Z4698,Z996,Z996⟩,⟨Z1774,(R Z5390 u84 84),Z1774,Z1774⟩,⟨Z2574,Z6554,Z2574,Z2574⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3769,Z7600,(R u78 (R u70 Z291 70) 78)⟩,⟨(R u120 Z1247 120),Z4856,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z1990,(R (R Z5539 u23 23) u87 87),Z1990,Z1990⟩,⟨Z2785,Z6814,Z2785,Z2785⟩⟩,⟨⟨Z512,Z4056,Z7797,Z512⟩,⟨Z1412,Z4994,Z1412,Z1412⟩,⟨Z2206,Z5735,Z2206,Z2206⟩,⟨(R u127 (R u107 Z3031 107) 127),Z7129,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4388 u23 23) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u78 Z1555 78),Z5259,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u109 Z2357 109),Z6134,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3283 64),(R Z7328 u16 16),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,Z7458,(R u65 Z126 65)⟩,⟨(R Z1064 u23 23),Z4746,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1849,(R (R Z5422 u23 23) u87 87),Z1849,Z1849⟩,⟨Z2648,Z6734,Z2648,Z2648⟩⟩,⟨⟨Z359,Z3821,Z7646,Z359⟩,⟨(R u90 Z1334 90),Z4881,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2046 u111 111),(R (R Z5561 u23 23) u87 87),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u120 Z2872 120),Z6852,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z579,(R Z4192 u84 84),Z579,Z579⟩,⟨(R u90 Z1442 90),Z5015,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2240 107),Z5768,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3087,(R Z7176 u16 16),Z3087,Z3087⟩⟩,⟨⟨Z810,Z4504,Z810,Z810⟩,⟨Z1601,Z5289,Z1601,Z1601⟩,⟨Z2479,(R Z6238 u16 16),Z2479,Z2479⟩,⟨Z3351,(R Z7348 u16 16),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3434,(R Z7377 u16 16),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4562,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u64 Z1643 64),(R (R (R Z5334 u23 23) u84 84) u87 87),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2514 113),Z6402,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z185,Z3677,Z7525,Z185⟩,⟨Z1110,(R Z4793 u84 84),Z1110,Z1110⟩,⟨Z1884,Z5474,Z1884,Z1884⟩,⟨(R u113 Z2712 113),(R Z6775 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u70 Z394 70),Z3888,Z7700,(R u70 Z394 70)⟩,⟨(R u90 Z1354 90),(R Z4942 u84 84),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2084,Z5669,Z2084,Z2084⟩,⟨(R u113 Z2937 113),Z7044,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z616,(R Z4278 u84 84),Z616,Z616⟩,⟨Z1505,(R Z5193 u84 84),Z1505,Z1505⟩,⟨(R u107 Z2276 107),Z5814,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u109 Z3150 109),(R Z7297 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3501,Z7407,(R u65 Z34 65)⟩,⟨Z982,Z4616,Z982,Z982⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5374 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2531 49),Z6486,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3724,Z7571,(R u65 Z237 65)⟩,⟨Z1212,(R (R Z4818 u23 23) u87 87),Z1212,Z1212⟩,⟨(R Z1965 u6 6),Z5506,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2757 u56 56),Z6797,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4016,Z7776,(R (R Z484 u14 14) u26 26)⟩,⟨Z1393,Z4963,Z1393,Z1393⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5710,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2986,Z7086,Z2986,Z2986⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z4344,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R Z1541 u26 26),(R (R Z5223 u23 23) u87 87),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u109 Z2324 109),Z5982,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3210 u128 128),(R Z7315 u16 16),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,Z7429,(R u65 Z70 65)⟩,⟨Z1000,Z4722,Z1000,Z1000⟩,⟨Z1781,(R Z5397 u84 84),Z1781,Z1781⟩,⟨(R u49 Z2579 49),Z6582,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z307,Z3795,Z7605,Z307⟩,⟨Z1267,Z4861,Z1267,Z1267⟩,⟨Z2006,(R (R Z5544 u23 23) u87 87),Z2006,Z2006⟩,⟨(R (R (R Z2811 u23 23) u56 56) u63 63),Z6824,(R (R (R Z2811 u23 23) u56 56) u63 63),(R (R (R Z2811 u23 23) u56 56) u63 63)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4068 u23 23) u87 87),Z7805,(R u107 Z542 107)⟩,⟨Z1420,Z5000,Z1420,Z1420⟩,⟨(R u43 Z2218 43),Z5744,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3041 107),Z7140,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z758,(R (R Z4396 u23 23) u87 87),Z758,Z758⟩,⟨(R u78 Z1559 78),Z5265,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2361 109),(R Z6170 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3318,(R Z7334 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3618,Z7464,Z141⟩,⟨Z1076,Z4769,Z1076,Z1076⟩,⟨Z1858,(R (R Z5426 u23 23) u87 87),Z1858,Z1858⟩,⟨(R Z2653 u56 56),Z6743,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z3842,Z7652,(R (R Z375 u6 6) u16 16)⟩,⟨(R u90 Z1338 90),Z4892,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2050,(R (R Z5569 u23 23) u87 87),Z2050,Z2050⟩,⟨(R u120 Z2879 120),Z6857,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z589,Z4206,Z589,Z589⟩,⟨(R u90 Z1451 90),Z5022,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2244 43),Z5774,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3098,(R Z7181 u16 16),Z3098,Z3098⟩⟩,⟨⟨(R u78 Z815 78),Z4516,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u127 Z1608 127),Z5298,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R (R Z2485 u111 111) u128 128),(R Z6258 u16 16),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩,⟨Z3357,(R Z7354 u16 16),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3463,(R Z7384 u16 16),(R u65 Z21 65)⟩,⟨Z906,Z4570,Z906,Z906⟩,⟨Z1656,(R Z5353 u84 84),Z1656,Z1656⟩,⟨(R u113 Z2518 113),Z6418,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3684,Z7533,(R Z191 u84 84)⟩,⟨(R u70 Z1127 70),(R (R Z4799 u23 23) u87 87),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1888,Z5479,Z1888,Z1888⟩,⟨(R u113 Z2719 113),Z6780,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z404,(R Z3986 u84 84),Z7737,Z404⟩,⟨(R u90 Z1359 90),(R Z4946 u84 84),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u120 Z2089 120),Z5678,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R Z2968 u26 26),(R Z7057 u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u45 Z638 45),(R Z4294 u84 84),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1510,(R Z5200 u84 84),Z1510,Z1510⟩,⟨(R u45 Z2298 45),Z5829,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 Z3171 64),(R Z7301 u16 16),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3519,Z7414,(R u1 Z39 1)⟩,⟨(R Z986 u84 84),Z4642,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1748,(R Z5379 u84 84),Z1748,Z1748⟩,⟨(R u113 Z2551 113),Z6510,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3756,Z7576,(R u78 (R u70 Z281 70) 78)⟩,⟨(R Z1222 u23 23),(R (R Z4824 u23 23) u87 87),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u70 Z1976 70),(R (R Z5526 u23 23) u87 87),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u120 Z2763 120),Z6802,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u78 Z492 78),Z4024,Z7782,(R u78 Z492 78)⟩,⟨Z1398,(R (R Z4969 u23 23) u87 87),Z1398,Z1398⟩,⟨Z2176,Z5717,Z2176,Z2176⟩,⟨(R u90 Z2990 90),Z7100,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z4352,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R u90 Z1546 90),(R (R Z5227 u23 23) u87 87),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R (R u109 Z2328 109) u111 111),Z6006,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R (R u127 (R Z3258 u111 111) 127) u128 128),(R Z7320 u16 16),(R (R u127 (R Z3258 u111 111) 127) u128 128),(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3583,Z7448,(R u1 Z91 1)⟩,⟨Z1004,(R (R Z4737 u23 23) u87 87),Z1004,Z1004⟩,⟨(R u107 Z1815 107),(R Z5405 u84 84),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2604 113),Z6606,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z331,Z3810,Z7619,Z331⟩,⟨(R Z1279 u26 26),Z4868,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2020,(R (R Z5549 u23 23) u87 87),Z2020,Z2020⟩,⟨(R u127 (R u120 Z2818 120) 127),Z6839,(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨(R u107 Z551 107),Z4084,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1430,Z5005,Z1430,Z1430⟩,⟨(R u107 Z2228 107),Z5754,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 Z3053 64),Z7146,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R Z775 u111 111),(R (R Z4412 u23 23) u87 87),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u90 (R u78 Z1564 78) 90),Z5270,(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6194,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3323,(R Z7338 u16 16),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z159,Z3635,Z7480,Z159⟩,⟨(R Z1091 u87 87),Z4775,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1866,Z5445,Z1866,Z1866⟩,⟨Z2662,Z6758,Z2662,Z2662⟩⟩,⟨⟨(R u70 Z380 70),Z3848,Z7656,(R u70 Z380 70)⟩,⟨(R u90 Z1342 90),Z4922,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2056,(R (R Z5578 u23 23) u87 87),Z2056,Z2056⟩,⟨(R (R u120 Z2888 120) u128 128),Z6865,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z596,Z4218,Z596,Z596⟩,⟨(R Z1464 u84 84),Z5027,(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u43 Z2248 43),Z5781,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3102,(R Z7185 u16 16),Z3102,Z3102⟩⟩,⟨⟨(R u78 Z819 78),Z4532,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u127 Z1617 127),Z5305,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u49 Z2495 49),(R Z6286 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3392,(R Z7358 u16 16),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,(R Z7393 u16 16),(R u65 Z25 65)⟩,⟨(R u90 Z927 90),Z4584,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1668,(R Z5361 u84 84),Z1668,Z1668⟩,⟨(R u49 Z2523 49),Z6434,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3708,Z7537,(R u1 Z206 1)⟩,⟨(R u70 Z1133 70),Z4806,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u109 Z1918 109),Z5485,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2731,Z6785,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3994 u23 23) u87 87),Z7754,(R u65 Z440 65)⟩,⟨Z1371,(R (R Z4952 u23 23) u87 87),Z1371,Z1371⟩,⟨Z2093,Z5690,Z2093,Z2093⟩,⟨Z2973,(R Z7061 u16 16),Z2973,Z2973⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4308 u84 84),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1516,(R Z5206 u84 84),Z1516,Z1516⟩,⟨(R u45 Z2310 45),Z5841,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3183,(R Z7305 u16 16),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3545,Z7418,(R u70 (R u65 Z62 65) 70)⟩,⟨Z992,Z4676,Z992,Z992⟩,⟨Z1768,(R Z5384 u84 84),Z1768,Z1768⟩,⟨(R u113 Z2555 113),Z6534,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3761,Z7595,(R u78 (R u70 Z287 70) 78)⟩,⟨(R (R Z1226 u23 23) u56 56),Z4850,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u70 Z1985 70),(R (R Z5532 u23 23) u87 87),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u120 Z2773 120),Z6809,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u90 Z501 90),Z4039,Z7788,(R u90 Z501 90)⟩,⟨Z1408,(R (R Z4976 u23 23) u87 87),Z1408,Z1408⟩,⟨Z2202,Z5723,Z2202,Z2202⟩,⟨Z2999,Z7111,Z2999,Z2999⟩⟩,⟨⟨Z724,(R (R Z4378 u23 23) u87 87),Z724,Z724⟩,⟨(R u90 (R u78 Z1551 78) 90),(R (R Z5233 u23 23) u87 87),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u45 Z2334 45),Z6118,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7324 u16 16),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3601,Z7454,(R u65 Z116 65)⟩,⟨Z1008,Z4742,Z1008,Z1008⟩,⟨(R u107 Z1828 107),(R Z5415 u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2617 113),Z6674,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3816,Z7628,(R Z349 u87 87)⟩,⟨(R u90 Z1284 90),Z4873,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2032,(R (R Z5556 u23 23) u87 87),Z2032,Z2032⟩,⟨(R u127 Z2830 127),Z6848,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u107 Z558 107),Z4104,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1434 u26 26),Z5010,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2233 107),Z5761,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u64 Z3065 64),Z7164,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u78 Z806 78),Z4474,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1575,Z5277,Z1575,Z1575⟩,⟨Z2435,Z6226,Z2435,Z2435⟩,⟨Z3328,(R Z7343 u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z163,Z3652,Z7492,Z163⟩,⟨Z1096,Z4781,Z1096,Z1096⟩,⟨Z1875,Z5455,Z1875,Z1875⟩,⟨(R u120 Z2671 120),(R Z6767 u16 16),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z384,Z3859,Z7661,Z384⟩,⟨(R u90 Z1346 90),Z4929,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2064,Z5654,Z2064,Z2064⟩,⟨(R (R u120 Z2892 120) u128 128),Z6872,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z608,Z4244,Z608,Z608⟩,⟨Z1471,Z5039,Z1471,Z1471⟩,⟨(R u43 Z2252 43),Z5794,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u45 Z3115 45),Z7229,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z828,Z4546,Z828,Z828⟩,⟨Z1627,(R Z5316 u84 84),Z1627,Z1627⟩,⟨(R u113 Z2506 113),Z6334,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3412,(R Z7364 u16 16),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3420,(R Z7370 u16 16),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4556,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1636,(R (R (R Z5331 u23 23) u84 84) u87 87),Z1636,Z1636⟩,⟨(R u113 Z2511 113),Z6382,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z174,Z3672,Z7507,Z174⟩,⟨Z1104,(R Z4790 u84 84),Z1104,Z1104⟩,⟨Z1881,Z5461,Z1881,Z1881⟩,⟨(R u49 Z2694 49),(R Z6772 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u70 Z391 70),Z3875,Z7678,(R u70 Z391 70)⟩,⟨(R u90 Z1351 90),(R (R (R Z4938 u23 23) u84 84) u87 87),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u120 Z2078 120),Z5664,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u113 Z2928 113),(R Z7037 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z613,(R Z4268 u84 84),Z613,Z613⟩,⟨Z1497,Z5048,Z1497,Z1497⟩,⟨(R u107 Z2273 107),Z5805,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7294 u16 16),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3496,Z7403,(R u65 Z30 65)⟩,⟨(R Z959 u23 23),Z4604,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1677 u128 128),(R Z5370 u84 84),(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u49 Z2528 49),Z6458,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3718,Z7568,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u70 Z1140 70),(R (R Z4815 u23 23) u87 87),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1943,Z5497,Z1943,Z1943⟩,⟨Z2754,Z6793,Z2754,Z2754⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4008,Z7772,(R (R Z480 u14 14) u26 26)⟩,⟨Z1390,Z4959,Z1390,Z1390⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5705,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2983,Z7069,Z2983,Z2983⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z4336,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1528,Z5215,Z1528,Z1528⟩,⟨(R u109 Z2317 109),Z5866,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3207 u128 128),(R Z7311 u16 16),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3557,Z7425,(R u70 (R u65 Z67 65) 70)⟩,⟨Z997,Z4700,Z997,Z997⟩,⟨Z1778,(R Z5392 u84 84),Z1778,Z1778⟩,⟨Z2575,Z6562,Z2575,Z2575⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3774,Z7601,(R u78 (R u70 Z293 70) 78)⟩,⟨(R (R Z1248 u84 84) u87 87),Z4857,(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z1996,(R (R Z5540 u23 23) u87 87),Z1996,Z1996⟩,⟨Z2787,Z6819,Z2787,Z2787⟩⟩,⟨⟨(R u43 Z519 43),(R Z4060 u84 84),Z7798,(R u43 Z519 43)⟩,⟨Z1413,Z4996,Z1413,Z1413⟩,⟨(R u43 Z2212 43),Z5736,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3033 107),Z7131,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4390 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u90 Z1556 90),Z5260,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u109 Z2358 109),Z6150,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 (R (R Z3286 u56 56) u63 63) 64),(R Z7330 u16 16),(R u64 (R (R Z3286 u56 56) u63 63) 64),(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3615,Z7459,(R u65 Z128 65)⟩,⟨(R Z1065 u23 23),Z4748,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1850,(R (R Z5423 u23 23) u87 87),Z1850,Z1850⟩,⟨(R Z2649 u56 56),Z6738,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z360,Z3823,Z7647,Z360⟩,⟨(R u90 Z1335 90),Z4884,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2047 u111 111),(R (R Z5563 u23 23) u87 87),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u120 Z2873 120),Z6853,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R Z586 u16 16),Z4194,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u90 Z1443 90),Z5018,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R (R u107 Z2241 107) u111 111),Z5769,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3092,(R Z7177 u16 16),Z3092,Z3092⟩⟩,⟨⟨Z811,Z4506,Z811,Z811⟩,⟨(R u127 Z1602 127),Z5290,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R (R Z2482 u111 111) u128 128),(R Z6242 u16 16),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,⟨Z3352,(R Z7349 u16 16),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3439,(R Z7378 u16 16),(R u1 Z18 1)⟩,⟨Z883,Z4564,Z883,Z883⟩,⟨(R Z1646 u16 16),(R (R (R Z5335 u23 23) u84 84) u87 87),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2515 113),Z6406,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3680,Z7526,(R Z188 u84 84)⟩,⟨Z1113,(R Z4794 u84 84),Z1113,Z1113⟩,⟨Z1885,Z5475,Z1885,Z1885⟩,⟨(R u113 Z2713 113),(R Z6776 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u70 Z395 70),Z3892,Z7734,(R u70 Z395 70)⟩,⟨(R u90 Z1355 90),(R Z4943 u84 84),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u120 Z2085 120),Z5670,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z2942,(R Z7053 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z617,(R Z4280 u84 84),Z617,Z617⟩,⟨Z1506,(R (R (R Z5194 u23 23) u84 84) u87 87),Z1506,Z1506⟩,⟨(R u107 Z2277 107),Z5818,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3151 109),(R Z7298 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z35,Z3505,Z7408,Z35⟩,⟨(R (R Z983 u84 84) u87 87),Z4624,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5375 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2532 49),Z6494,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3733,Z7572,(R u65 Z239 65)⟩,⟨Z1213,(R (R Z4820 u23 23) u87 87),Z1213,Z1213⟩,⟨(R Z1967 u6 6),(R (R Z5521 u23 23) u87 87),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2759,Z6798,Z2759,Z2759⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4018,Z7777,(R (R Z485 u14 14) u26 26)⟩,⟨Z1394,Z4964,Z1394,Z1394⟩,⟨Z2155,Z5711,Z2155,Z2155⟩,⟨(R u90 Z2987 90),Z7087,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z4346,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R (R Z1542 u14 14) u26 26),(R (R Z5224 u23 23) u87 87),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u109 Z2325 109),Z5986,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u127 Z3250 127),(R Z7316 u16 16),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3574,Z7430,(R u65 Z71 65)⟩,⟨Z1001,Z4724,Z1001,Z1001⟩,⟨Z1782,(R Z5398 u84 84),Z1782,Z1782⟩,⟨(R u49 Z2588 49),Z6586,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z309,Z3797,Z7606,Z309⟩,⟨(R Z1275 u26 26),Z4863,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2012,(R (R Z5545 u23 23) u87 87),Z2012,Z2012⟩,⟨(R (R (R Z2812 u23 23) u56 56) u63 63),Z6825,(R (R (R Z2812 u23 23) u56 56) u63 63),(R (R (R Z2812 u23 23) u56 56) u63 63)⟩⟩,⟨⟨(R u107 Z545 107),Z4078,Z7844,(R u107 Z545 107)⟩,⟨Z1421,Z5002,Z1421,Z1421⟩,⟨(R u43 Z2223 43),Z5745,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7141,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R Z772 u111 111),(R (R Z4402 u23 23) u87 87),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1560,Z5266,Z1560,Z1560⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6182,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3320,(R Z7335 u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z146,Z3620,Z7474,Z146⟩,⟨Z1077,(R (R Z4770 u23 23) u87 87),Z1077,Z1077⟩,⟨Z1859,(R (R Z5428 u23 23) u87 87),Z1859,Z1859⟩,⟨(R Z2654 u56 56),Z6745,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z3843,Z7653,(R (R Z377 u6 6) u16 16)⟩,⟨(R u90 Z1339 90),Z4895,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2051,(R (R Z5570 u23 23) u87 87),Z2051,Z2051⟩,⟨(R u120 Z2882 120),Z6858,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R Z590 u16 16),Z4208,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u90 Z1452 90),Z5023,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2245 43),Z5776,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3099 u128 128),(R Z7182 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u78 Z816 78),Z4518,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1610,Z5300,Z1610,Z1610⟩,⟨(R (R Z2486 u111 111) u128 128),(R Z6266 u16 16),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩,⟨Z3359,(R Z7355 u16 16),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3464,(R Z7388 u16 16),(R u65 Z22 65)⟩,⟨(R Z907 u26 26),Z4572,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1657,(R Z5354 u84 84),Z1657,Z1657⟩,⟨(R u113 Z2519 113),Z6422,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3688,Z7534,(R Z192 u84 84)⟩,⟨Z1128,Z4801,Z1128,Z1128⟩,⟨Z1889,Z5481,Z1889,Z1889⟩,⟨(R u113 Z2720 113),Z6781,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z406,(R Z3988 u84 84),Z7738,Z406⟩,⟨Z1360,(R Z4947 u84 84),Z1360,Z1360⟩,⟨Z2090,Z5684,Z2090,Z2090⟩,⟨(R Z2970 u26 26),(R Z7058 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4296 u84 84),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1513,(R Z5202 u84 84),Z1513,Z1513⟩,⟨(R u45 Z2299 45),Z5830,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3173 64),(R Z7302 u16 16),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3521,Z7415,(R u1 Z43 1)⟩,⟨(R Z988 u87 87),Z4644,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1754,(R Z5380 u84 84),Z1754,Z1754⟩,⟨(R u113 Z2552 113),Z6514,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3758,Z7588,(R u78 (R u70 Z282 70) 78)⟩,⟨(R (R Z1223 u23 23) u56 56),Z4838,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u70 Z1979 70),(R (R Z5527 u23 23) u87 87),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u120 Z2764 120),Z6803,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u78 Z496 78),Z4030,Z7783,(R u78 Z496 78)⟩,⟨Z1399,(R (R Z4970 u23 23) u87 87),Z1399,Z1399⟩,⟨Z2177,Z5718,Z2177,Z2177⟩,⟨(R u90 Z2991 90),Z7103,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4358,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1547,(R (R Z5229 u23 23) u87 87),Z1547,Z1547⟩,⟨(R u45 Z2330 45),Z6007,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u127 (R Z3260 u111 111) 127) u128 128),(R Z7321 u16 16),(R (R u127 (R Z3260 u111 111) 127) u128 128),(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3585,Z7449,(R u1 Z100 1)⟩,⟨Z1005,Z4739,Z1005,Z1005⟩,⟨(R u107 Z1818 107),(R Z5406 u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2605 113),Z6638,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z335,Z3811,Z7623,Z335⟩,⟨Z1280,Z4869,Z1280,Z1280⟩,⟨Z2021,(R (R Z5551 u23 23) u87 87),Z2021,Z2021⟩,⟨(R u120 Z2819 120),Z6842,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u107 Z554 107),Z4088,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1431,Z5006,Z1431,Z1431⟩,⟨(R u107 Z2229 107),Z5756,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 Z3057 64),Z7152,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R Z776 u111 111),(R (R Z4414 u23 23) u87 87),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u78 Z1565 78),Z5271,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6198,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3324,(R Z7339 u16 16),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z160,Z3637,Z7483,Z160⟩,⟨Z1093,Z4776,Z1093,Z1093⟩,⟨Z1869,Z5446,Z1869,Z1869⟩,⟨(R u120 Z2665 120),(R Z6764 u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u70 Z381 70),Z3849,Z7657,(R u70 Z381 70)⟩,⟨(R u90 Z1343 90),Z4926,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2058,(R (R Z5579 u23 23) u87 87),Z2058,Z2058⟩,⟨(R u120 Z2889 120),Z6869,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z597,Z4220,Z597,Z597⟩,⟨Z1466,Z5029,Z1466,Z1466⟩,⟨(R u43 Z2249 43),Z5786,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3103 u128 128),(R Z7186 u16 16),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z820,Z4534,Z820,Z820⟩,⟨(R Z1619 u87 87),Z5310,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2496 49),Z6298,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3394,(R Z7360 u16 16),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,Z7398,(R u65 Z26 65)⟩,⟨(R u90 Z929 90),Z4592,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1672,(R Z5363 u84 84),Z1672,Z1672⟩,⟨(R u49 Z2524 49),Z6438,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3710,Z7540,(R u1 Z213 1)⟩,⟨Z1134,Z4807,Z1134,Z1134⟩,⟨(R u109 Z1924 109),Z5488,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2734,Z6787,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3996 u23 23) u87 87),Z7759,(R u65 Z446 65)⟩,⟨Z1383,Z4954,Z1383,Z1383⟩,⟨(R u120 Z2094 120),Z5691,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u90 Z2976 90),(R Z7062 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4314 u23 23) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1517,(R (R Z5208 u23 23) u87 87),Z1517,Z1517⟩,⟨(R u45 Z2312 45),Z5850,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3189,(R Z7307 u16 16),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3546,Z7419,(R u65 Z63 65)⟩,⟨Z993,Z4684,Z993,Z993⟩,⟨Z1769,(R Z5385 u84 84),Z1769,Z1769⟩,⟨(R u113 Z2556 113),Z6542,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3763,Z7597,(R u78 (R u70 Z288 70) 78)⟩,⟨Z1241,Z4851,Z1241,Z1241⟩,⟨(R u70 Z1987 70),(R (R Z5533 u23 23) u87 87),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u120 Z2774 120),Z6810,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4040,Z7789,(R u90 (R u78 Z502 78) 90)⟩,⟨Z1409,(R (R Z4977 u23 23) u87 87),Z1409,Z1409⟩,⟨Z2203,Z5729,Z2203,Z2203⟩,⟨(R u43 Z3009 43),Z7116,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z741,(R (R Z4380 u23 23) u87 87),Z741,Z741⟩,⟨(R u90 Z1552 90),Z5255,(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u45 Z2335 45),Z6122,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3276 64),(R Z7325 u16 16),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3602,Z7455,(R u65 Z117 65)⟩,⟨Z1009,Z4743,Z1009,Z1009⟩,⟨(R u107 Z1830 107),(R (R Z5419 u23 23) u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2626,Z6682,Z2626,Z2626⟩⟩,⟨⟨(R Z350 u87 87),Z3817,Z7634,(R Z350 u87 87)⟩,⟨(R u90 Z1286 90),Z4874,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2038,(R (R Z5557 u23 23) u87 87),Z2038,Z2038⟩,⟨(R u120 Z2867 120),Z6849,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z559,Z4112,Z559,Z559⟩,⟨(R Z1437 u26 26),Z5012,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u107 Z2234 107),Z5763,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3067,(R Z7173 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R u78 Z807 78),Z4476,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1578,Z5280,Z1578,Z1578⟩,⟨(R u64 Z2449 64),(R Z6233 u16 16),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3331,(R Z7344 u16 16),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z164,Z3653,Z7502,Z164⟩,⟨Z1097,Z4782,Z1097,Z1097⟩,⟨Z1876,Z5456,Z1876,Z1876⟩,⟨(R Z2678 u84 84),(R Z6768 u16 16),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z386,Z3860,Z7662,Z386⟩,⟨(R u90 Z1347 90),Z4931,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2067,Z5655,Z2067,Z2067⟩,⟨Z2893,Z6874,Z2893,Z2893⟩⟩,⟨⟨Z609,Z4248,Z609,Z609⟩,⟨Z1474,Z5040,Z1474,Z1474⟩,⟨(R u107 Z2269 107),Z5797,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u127 (R u109 Z3134 109) 127),Z7257,(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4548,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u64 Z1629 64),(R Z5317 u84 84),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2507 113),Z6350,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3413,(R Z7365 u16 16),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3432,(R Z7372 u16 16),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4558,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u64 Z1638 64),(R (R (R Z5332 u23 23) u84 84) u87 87),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2512 113),Z6386,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z176,Z3674,Z7513,Z176⟩,⟨Z1106,(R Z4791 u84 84),Z1106,Z1106⟩,⟨Z1882,Z5462,Z1882,Z1882⟩,⟨(R u49 Z2700 49),(R Z6773 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u70 Z392 70),Z3878,Z7683,(R u70 Z392 70)⟩,⟨(R u90 Z1352 90),(R Z4940 u84 84),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u120 Z2081 120),Z5665,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u113 Z2930 113),Z7040,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z614,(R Z4270 u84 84),Z614,Z614⟩,⟨Z1503,Z5049,Z1503,Z1503⟩,⟨(R u107 Z2274 107),Z5808,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u127 (R u109 Z3145 109) 127),(R Z7295 u16 16),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,Z7405,(R u65 Z31 65)⟩,⟨Z960,Z4612,Z960,Z960⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5371 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2529 49),Z6466,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3719,Z7569,(R u65 Z232 65)⟩,⟨Z1143,(R (R Z4816 u23 23) u87 87),Z1143,Z1143⟩,⟨Z1955,Z5500,Z1955,Z1955⟩,⟨(R Z2755 u56 56),Z6794,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z481 u14 14),Z4010,Z7773,(R Z481 u14 14)⟩,⟨Z1391,Z4960,Z1391,Z1391⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5708,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2984,Z7073,Z2984,Z2984⟩⟩,⟨⟨(R u78 Z700 78),Z4338,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1534,Z5216,Z1534,Z1534⟩,⟨(R u109 Z2322 109),(R Z5965 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3208 u128 128),(R Z7313 u16 16),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3560,Z7426,(R u70 (R u65 Z68 65) 70)⟩,⟨Z998,Z4702,Z998,Z998⟩,⟨Z1779,(R Z5394 u84 84),Z1779,Z1779⟩,⟨(R u49 Z2576 49),Z6574,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u70 Z296 70),Z3793,Z7602,(R u70 Z296 70)⟩,⟨Z1254,Z4859,Z1254,Z1254⟩,⟨Z1997,(R (R Z5542 u23 23) u87 87),Z1997,Z1997⟩,⟨(R (R (R Z2809 u23 23) u56 56) u63 63),Z6820,(R (R (R Z2809 u23 23) u56 56) u63 63),(R (R (R Z2809 u23 23) u56 56) u63 63)⟩⟩,⟨⟨(R u43 Z522 43),Z4062,Z7803,(R u43 Z522 43)⟩,⟨Z1418,Z4997,Z1418,Z1418⟩,⟨(R u43 Z2214 43),Z5740,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3035 107),Z7138,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z750,(R (R Z4392 u23 23) u87 87),Z750,Z750⟩,⟨(R u90 (R u78 Z1557 78) 90),Z5262,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6154,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u64 (R (R Z3288 u56 56) u63 63) 64),(R Z7332 u16 16),(R u64 (R (R Z3288 u56 56) u63 63) 64),(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3616,Z7462,(R u65 Z130 65)⟩,⟨Z1067,Z4749,Z1067,Z1067⟩,⟨Z1853,(R (R Z5424 u23 23) u87 87),Z1853,Z1853⟩,⟨(R Z2650 u56 56),Z6739,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z363,Z3825,Z7648,Z363⟩,⟨(R u90 Z1336 90),Z4886,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2048 u111 111),(R (R Z5564 u23 23) u87 87),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u120 Z2876 120),Z6854,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R Z587 u16 16),Z4196,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1446,Z5019,Z1446,Z1446⟩,⟨Z2242,Z5771,Z2242,Z2242⟩,⟨Z3093,(R Z7178 u16 16),Z3093,Z3093⟩⟩,⟨⟨Z813,Z4508,Z813,Z813⟩,⟨Z1604,Z5295,Z1604,Z1604⟩,⟨(R Z2483 u111 111),(R Z6246 u16 16),(R Z2483 u111 111),(R Z2483 u111 111)⟩,⟨Z3353,(R Z7351 u16 16),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R Z7379 u16 16),(R u65 Z19 65)⟩,⟨(R Z904 u26 26),Z4566,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1652,(R (R (R Z5337 u23 23) u84 84) u87 87),Z1652,Z1652⟩,⟨(R u113 Z2516 113),Z6410,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z189,Z3682,Z7531,Z189⟩,⟨Z1122,(R Z4796 u84 84),Z1122,Z1122⟩,⟨Z1886,Z5476,Z1886,Z1886⟩,⟨(R u113 Z2714 113),(R Z6777 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z396,Z3974,Z7735,Z396⟩,⟨(R u90 Z1356 90),(R Z4944 u84 84),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨Z2086,Z5672,Z2086,Z2086⟩,⟨Z2946,(R Z7055 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z618,(R Z4284 u84 84),Z618,Z618⟩,⟨Z1507,(R Z5197 u84 84),Z1507,Z1507⟩,⟨(R u107 Z2278 107),Z5820,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3158,(R Z7299 u16 16),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3506,Z7411,(R u1 Z37 1)⟩,⟨(R (R Z984 u84 84) u87 87),Z4632,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1731,(R Z5376 u84 84),Z1731,Z1731⟩,⟨(R u113 Z2549 113),Z6498,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3735,Z7573,(R u78 (R u70 Z275 70) 78)⟩,⟨Z1215,(R (R Z4821 u23 23) u87 87),Z1215,Z1215⟩,⟨(R Z1969 u6 6),(R (R Z5522 u23 23) u87 87),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R Z2760 u56 56),Z6800,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u78 Z486 78),Z4020,Z7778,(R u78 Z486 78)⟩,⟨Z1395,(R (R Z4967 u23 23) u87 87),Z1395,Z1395⟩,⟨Z2174,Z5714,Z2174,Z2174⟩,⟨(R u90 Z2988 90),Z7098,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u78 (R u70 Z711 70) 78),Z4348,(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨(R (R Z1544 u14 14) u26 26),(R (R Z5225 u23 23) u87 87),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 Z2326 109),Z5994,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u127 Z3252 127),(R Z7317 u16 16),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z88,Z3575,Z7444,Z88⟩,⟨Z1002,(R Z4735 u84 84),Z1002,Z1002⟩,⟨Z1784,(R Z5400 u84 84),Z1784,Z1784⟩,⟨(R u113 Z2602 113),Z6590,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3799,Z7607,(R Z321 u23 23)⟩,⟨(R Z1276 u26 26),Z4865,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2017,(R (R Z5546 u23 23) u87 87),Z2017,Z2017⟩,⟨(R u127 (R u120 Z2815 120) 127),Z6830,(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨(R u107 Z547 107),Z4080,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1422,Z5003,Z1422,Z1422⟩,⟨(R u43 Z2225 43),Z5750,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7142,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R Z773 u111 111),(R (R Z4404 u23 23) u87 87),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u78 Z1561 78),Z5268,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u109 Z2363 109),Z6186,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3321,(R Z7336 u16 16),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z152,Z3632,Z7475,Z152⟩,⟨(R Z1089 u87 87),Z4773,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1862,(R (R Z5429 u23 23) u87 87),Z1862,Z1862⟩,⟨(R u120 Z2659 120),(R Z6748 u16 16),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R Z378 u16 16),Z3845,Z7654,(R Z378 u16 16)⟩,⟨(R u90 Z1340 90),Z4896,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2053,(R (R Z5572 u23 23) u87 87),Z2053,Z2053⟩,⟨(R u120 Z2885 120),Z6863,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R Z591 u16 16),Z4212,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u90 Z1455 90),Z5024,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u43 Z2246 43),Z5777,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3100 u128 128),(R Z7183 u16 16),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u78 Z817 78),Z4520,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R u127 Z1611 127),Z5301,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u49 Z2490 49),(R Z6274 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3388,(R Z7356 u16 16),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3465,(R Z7390 u16 16),(R u65 Z23 65)⟩,⟨(R Z908 u26 26),Z4580,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1659,(R Z5358 u84 84),Z1659,Z1659⟩,⟨(R u113 Z2521 113),Z6426,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3691,Z7535,(R Z193 u84 84)⟩,⟨(R u70 Z1129 70),Z4802,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1890,Z5482,Z1890,Z1890⟩,⟨(R u113 Z2725 113),Z6783,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3990,Z7739,(R u1 Z414 1)⟩,⟨Z1362,(R Z4949 u84 84),Z1362,Z1362⟩,⟨(R u120 Z2091 120),Z5685,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R Z2971 u26 26),(R Z7059 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4302 u84 84),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1514,(R Z5203 u84 84),Z1514,Z1514⟩,⟨(R u45 Z2301 45),Z5835,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 Z3174 64),(R Z7303 u16 16),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,Z7416,(R u1 Z44 1)⟩,⟨Z990,Z4666,Z990,Z990⟩,⟨Z1755,(R Z5382 u84 84),Z1755,Z1755⟩,⟨(R u113 Z2553 113),Z6518,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3759,Z7592,(R u78 (R u70 Z284 70) 78)⟩,⟨(R (R Z1224 u23 23) u56 56),Z4847,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z1981,(R (R Z5529 u23 23) u87 87),Z1981,Z1981⟩,⟨(R u120 Z2771 120),Z6806,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4032,Z7785,(R u90 (R u78 Z497 78) 90)⟩,⟨Z1404,(R (R Z4973 u23 23) u87 87),Z1404,Z1404⟩,⟨Z2178,Z5719,Z2178,Z2178⟩,⟨(R u90 Z2992 90),Z7105,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z4360,(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R u78 Z1548 78),(R (R Z5230 u23 23) u87 87),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2331 45),Z6014,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u127 (R Z3261 u111 111) 127) u128 128),(R Z7322 u16 16),(R (R u127 (R Z3261 u111 111) 127) u128 128),(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3598,Z7451,(R u1 Z102 1)⟩,⟨Z1006,Z4740,Z1006,Z1006⟩,⟨(R u107 Z1819 107),(R Z5409 u84 84),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2614 113),Z6646,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3813,Z7625,(R Z347 u87 87)⟩,⟨(R u90 Z1281 90),Z4870,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2026,(R (R Z5552 u23 23) u87 87),Z2026,Z2026⟩,⟨(R u127 (R u120 Z2821 120) 127),Z6843,(R u127 (R u120 Z2821 120) 127),(R u127 (R u120 Z2821 120) 127)⟩⟩,⟨⟨(R u107 Z556 107),Z4100,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1432,Z5007,Z1432,Z1432⟩,⟨(R u107 Z2230 107),Z5758,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u64 Z3059 64),Z7155,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u78 Z804 78),(R (R Z4416 u23 23) u87 87),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1572,Z5274,Z1572,Z1572⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6214,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3326,(R Z7340 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z161,Z3639,Z7484,Z161⟩,⟨(R Z1094 u87 87),Z4777,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1870,Z5448,Z1870,Z1870⟩,⟨(R u120 Z2666 120),(R Z6765 u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u70 Z382 70),Z3854,Z7658,(R u70 Z382 70)⟩,⟨(R u90 Z1344 90),Z4927,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2060,(R (R Z5584 u23 23) u87 87),Z2060,Z2060⟩,⟨(R (R u120 Z2890 120) u128 128),Z6870,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z599,Z4234,Z599,Z599⟩,⟨Z1467,Z5033,Z1467,Z1467⟩,⟨(R u43 Z2250 43),Z5791,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3104 u128 128),Z7193,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z822,Z4536,Z822,Z822⟩,⟨Z1625,(R (R (R Z5313 u23 23) u84 84) u87 87),Z1625,Z1625⟩,⟨(R u49 Z2499 49),Z6302,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3395,(R Z7362 u16 16),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,Z7399,(R u65 Z27 65)⟩,⟨(R Z932 u84 84),Z4594,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1673 u128 128),(R Z5364 u84 84),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u49 Z2525 49),Z6442,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3712,Z7541,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u70 Z1135 70),Z4808,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R u109 Z1930 109),Z5489,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2742,Z6788,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z449 65),Z4002,Z7764,(R u65 Z449 65)⟩,⟨Z1385,Z4955,Z1385,Z1385⟩,⟨(R u120 Z2095 120),Z5696,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z2978,(R Z7063 u16 16),Z2978,Z2978⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4316 u23 23) u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1519,Z5210,Z1519,Z1519⟩,⟨(R u109 Z2314 109),Z5854,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3201,(R Z7308 u16 16),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3547,Z7420,(R u65 Z64 65)⟩,⟨Z994,Z4686,Z994,Z994⟩,⟨Z1771,(R Z5387 u84 84),Z1771,Z1771⟩,⟨(R u113 Z2557 113),Z6546,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u70 Z289 70),Z3764,Z7598,(R u70 Z289 70)⟩,⟨(R u120 Z1242 120),Z4852,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u70 Z1988 70),(R (R Z5535 u23 23) u87 87),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u120 Z2775 120),Z6812,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u78 Z503 78),Z4042,Z7791,(R u78 Z503 78)⟩,⟨Z1410,Z4992,Z1410,Z1410⟩,⟨Z2204,Z5730,Z2204,Z2204⟩,⟨(R u43 Z3019 43),Z7119,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4382 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u78 Z1553 78),Z5256,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2337 45),Z6126,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3277 64),(R Z7326 u16 16),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3604,Z7456,(R u65 Z118 65)⟩,⟨Z1051,Z4744,Z1051,Z1051⟩,⟨Z1833,(R (R Z5420 u23 23) u87 87),Z1833,Z1833⟩,⟨Z2628,Z6694,Z2628,Z2628⟩⟩,⟨⟨(R Z351 u87 87),Z3818,Z7643,(R Z351 u87 87)⟩,⟨(R u90 Z1287 90),Z4876,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2043 u111 111),(R (R Z5559 u23 23) u87 87),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u120 Z2869 120),Z6850,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z565,Z4114,Z565,Z565⟩,⟨(R Z1439 u26 26),Z5013,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u107 Z2238 107),Z5765,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 Z3070 64),(R Z7174 u16 16),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z808,Z4480,Z808,Z808⟩,⟨Z1584,Z5282,Z1584,Z1584⟩,⟨(R Z2457 u16 16),(R Z6234 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3339,(R Z7345 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z165,Z3654,Z7503,Z165⟩,⟨Z1099,(R (R (R Z4785 u23 23) u84 84) u87 87),Z1099,Z1099⟩,⟨Z1877,Z5457,Z1877,Z1877⟩,⟨Z2681,(R Z6769 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z387,Z3861,Z7663,Z387⟩,⟨(R u90 Z1348 90),Z4934,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R Z2072 u56 56),Z5656,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u49 Z2895 49),Z6875,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z610,(R (R (R Z4258 u23 23) u84 84) u87 87),Z610,Z610⟩,⟨Z1475,Z5042,Z1475,Z1475⟩,⟨(R u107 Z2270 107),Z5799,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3137 109),Z7258,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4553,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1630,(R Z5321 u84 84),Z1630,Z1630⟩,⟨(R u113 Z2508 113),Z6358,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3415,(R Z7366 u16 16),Z3415,Z3415⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32863 ok32863)
