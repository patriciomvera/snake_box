import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s30685 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408153) (lf 792711603501269006) (lf 57349)) (node (lf 127005875298439) (lf 1117005970372755534) (lf 1071954575231483954) (lf 127005875298439)) (node (lf 99135754527527676485877828) (lf 1008893186271871006) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8929278100447367282850) (lf 8855446074954330406990) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 84122371432583) (lf 3375445) (lf 8707664924895688933396) (lf 84122371432583)) (node (lf 130303739076749) (lf 837748699420852240) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644899552838074382) (lf 9150539918246993887276) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846250155) (lf 950373881590972452) (lf 16846250155) (lf 16846250155))) (node (node (lf 26939175854089) (lf 837759150552727568) (lf 15972810808) (lf 26939175854089)) (node (lf 33538930286613) (lf 774702702281457688) (lf 33538930286613) (lf 33538930286613)) (node (lf 1744981) (lf 1144050653250650158) (lf 1744981) (lf 1744981)) (node (lf 1085498367919587504) (lf 6567833598545164107784) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10330428896601853558792) (lf 13087244334) (lf 6936741474914936373286) (lf 10330428896601853558792)) (node (lf 34638576148511) (lf 1143997876692549656) (lf 34638576148511) (lf 34638576148511)) (node (lf 761883) (lf 8855337977568157040698) (lf 761883) (lf 761883)) (node (lf 136905708339416) (lf 8560054939110678544396) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 1597587) (lf 3227943) (lf 8781496933888400261134) (lf 1597587)) (node (lf 1400875) (lf 131949717749827) (lf 1071960072789655608) (lf 1400875)) (node (lf 8560262142083443753096) (lf 1144008871808188460) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676933) (lf 9372026976508780085344) (lf 15906676933) (lf 15906676933))) (node (node (lf 2885804043) (lf 3375457) (lf 97867541135396) (lf 2885804043)) (node (lf 25841409253391) (lf 8855274904083629555728) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434569) (lf 112155286732846) (lf 62127843434569) (lf 62127843434569)) (node (lf 8855504637150434525356) (lf 1098994319501459506) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 114910844559497) (lf 878296495538143256) (lf 134153572876356) (lf 114910844559497)) (node (lf 34638441930775) (lf 83571205586968) (lf 34638441930775) (lf 34638441930775)) (node (lf 778329) (lf 1117002666804314164) (lf 778329) (lf 778329)) (node (lf 66528305913909) (lf 78074720927756) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1269899) (lf 13087244340) (lf 8707655929791062081578) (lf 1269899)) (node (lf 140200551866551) (lf 837756396002197534) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056347) (lf 9371954898024021098554) (lf 2056347) (lf 2056347)) (node (lf 68727329366077) (lf 855760899175546892) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11074117765) (lf 3506487) (lf 103364025614356) (lf 11074117765)) (node (lf 59926672416811) (lf 8855121781696298680336) (lf 8781587031169715273788) (lf 59926672416811)) (node (lf 59928820162573) (lf 819749698503360556) (lf 59928820162573) (lf 59928820162573)) (node (lf 66528037642313) (lf 1004407179904008204) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11610988683) (lf 3162479) (lf 134151559610406) (lf 11610988683)) (node (lf 11879686289) (lf 9371864802941729341456) (lf 11879686289) (lf 11879686289)) (node (lf 114912858317001) (lf 1116994970222805038) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203773485263) (lf 76974940848136) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 29138736029715) (lf 918841536971112478) (lf 9002776810074652622884) (lf 29138736029715)) (node (lf 1531963) (lf 7822257240352062128152) (lf 1531963) (lf 1531963)) (node (lf 1728663) (lf 116556554731572) (lf 1728663) (lf 1728663)) (node (lf 8523817079) (lf 8707529812508821061644) (lf 8523817079) (lf 8523817079))) (node (node (lf 120958896783500) (lf 1144021519950659638) (lf 7231970447087142141994) (lf 120958896783500)) (node (lf 46734412161093) (lf 1116979577059967006) (lf 46734412161093) (lf 46734412161093)) (node (lf 778319) (lf 927851482723237960) (lf 778319) (lf 778319)) (node (lf 8523817057) (lf 8707908114877520871436) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 6567806583544469602324) (lf 11208351879)) (node (lf 59927477723149) (lf 7527046280379342618640) (lf 59927477723149) (lf 59927477723149)) (node (lf 121509793800333) (lf 9150485875051465343020) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638241481) (lf 14966669354) (lf 15638241481) (lf 15638241481))) (node (node (lf 113809185431691) (lf 3375485) (lf 114361021104176) (lf 113809185431691)) (node (lf 837769598262853778) (lf 9150666003643397701648) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709085524113) (lf 1080977167783411758) (lf 123709085524113) (lf 123709085524113)) (node (lf 7584194641) (lf 93467615510536) (lf 7584194641) (lf 7584194641))) (node (node (lf 2080579607) (lf 1116987276527599660) (lf 1071946878650089508) (lf 2080579607)) (node (lf 138001528610987) (lf 7822347312344609701912) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901705) (lf 7822338321638029361206) (lf 8120901705) (lf 8120901705)) (node (lf 2039929) (lf 6567779557548658819084) (lf 2039929) (lf 2039929))) (node (node (lf 303139) (lf 1008916280780783688) (lf 9002812845468741419056) (lf 303139)) (node (lf 6912794631) (lf 7600977379558972555294) (lf 6912794631) (lf 6912794631)) (node (lf 106994141370981130044981282) (lf 8265096220299510841420) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 134149948997646) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 846754799298215950) (lf 1138821)) (node (lf 11879637129) (lf 1080980471888609364) (lf 9002857882564526833714) (lf 11879637129)) (node (lf 110514274869385) (lf 9372026940224896368670) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258181) (lf 1117005965608026190) (lf 7047258181) (lf 7047258181))) (node (node (lf 84122371432581) (lf 3490133) (lf 1062930883168108564) (lf 84122371432581)) (node (lf 8707709976289488437388) (lf 954842291477315600) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405532717199) (lf 9150593961442522431532) (lf 131405532717199) (lf 131405532717199)) (node (lf 59930564993069) (lf 1098994318561935396) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 44531361882121) (lf 954852740864573456) (lf 114361826410556) (lf 44531361882121)) (node (lf 64325255864341) (lf 7600833261072361553944) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762089264516544363790356) (lf 1080963973643681844) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1990771) (lf 8707664918298619166728) (lf 1990771) (lf 1990771))) (node (node (lf 10330573028832560988168) (lf 102265520603188) (lf 846767993437749286) (lf 10330573028832560988168)) (node (lf 69823216705567) (lf 6862963501421172195358) (lf 69823216705567) (lf 69823216705567)) (node (lf 1007691) (lf 9150503897146556252218) (lf 1007691) (lf 1007691)) (node (lf 8389615675) (lf 6567833600744187363340) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1409359877) (lf 3375405) (lf 9002866869972572291086) (lf 1409359877)) (node (lf 58827831877675) (lf 1144050657881211000) (lf 1062957271447273528) (lf 58827831877675)) (node (lf 5302214667) (lf 1080958476085526572) (lf 5302214667) (lf 5302214667)) (node (lf 15369543845) (lf 1117024657305698416) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624254603) (lf 3490145) (lf 107763145932836) (lf 13624254603)) (node (lf 61026049810447) (lf 7600959357463881646096) (lf 61026049810447) (lf 61026049810447)) (node (lf 62127843434513) (lf 131948911951918) (lf 62127843434513) (lf 62127843434513)) (node (lf 1957999) (lf 122609505796152) (lf 1957999) (lf 1957999))) (node (node (lf 936845489248256136) (lf 1008913529116033048) (lf 134155988795496) (lf 936845489248256136)) (node (lf 105015642742935) (lf 918817891967991832) (lf 105015642742935) (lf 105015642742935)) (node (lf 679959) (lf 954875276826345524) (lf 679959) (lf 679959)) (node (lf 112434676543674628493180980) (lf 6936615359831718608908) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12550660251) (lf 900827140072210486) (lf 7010564482205951082538) (lf 12550660251)) (node (lf 12752224432) (lf 1080950779504082974) (lf 12752224432) (lf 12752224432)) (node (lf 6510321741) (lf 1116994970491748410) (lf 6510321741) (lf 6510321741)) (node (lf 115457101795695841518534718) (lf 1098955282677432332) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221798021) (lf 3391803) (lf 129752305074196) (lf 13221798021)) (node (lf 33538124898317) (lf 6346391609265000529936) (lf 8781713131959281877052) (lf 33538124898317)) (node (lf 100344827885064449117683724) (lf 7600896322462261133356) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13282196222757368004680) (lf 1004417075643023374) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 13758505101) (lf 3482023) (lf 103365502009386) (lf 13758505101)) (node (lf 1974449) (lf 9150512881256066826256) (lf 1974449) (lf 1974449)) (node (lf 132505178595529) (lf 1008916274136809518) (lf 132505178595529) (lf 132505178595529)) (node (lf 1080995317913796814) (lf 78074452492296) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10182836929063844724740) (lf 1080971123556745246) (lf 8707655926492527198244) (lf 10182836929063844724740)) (node (lf 94905178124558541550665754) (lf 7600959361861928157208) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023623) (lf 123153624596532) (lf 2023623) (lf 2023623)) (node (lf 7986896951) (lf 93467883945996) (lf 7986896951) (lf 7986896951))) (node (node (lf 34636696870935) (lf 954870335869190202) (lf 8781496949281563050026) (lf 34636696870935)) (node (lf 97926681115943859833552900) (lf 8855256897381701435422) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1827023) (lf 954873080487510088) (lf 1827023) (lf 1827023)) (node (lf 8389533793) (lf 90169483231246) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 7305658333200028598407) (lf 3457353) (lf 8560054943508725055508) (lf 7305658333200028598407)) (node (lf 103915460059301) (lf 8855211853688846254096) (lf 103915460059301) (lf 103915460059301)) (node (lf 8117504253868195217548) (lf 8855355984270085161004) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16712016073) (lf 15839420524) (lf 16712016073) (lf 16712016073))) (node (node (lf 113810124955787) (lf 3506557) (lf 134152230699056) (lf 113810124955787)) (node (lf 8929061901273685835922) (lf 9372062961325334003728) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8265082710607389065360) (lf 1008922871206674478) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 111225344864161882050265136) (lf 107761266884616) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10268893331) (lf 1144021519279570988) (lf 7674692301558441803812) (lf 10268893331)) (node (lf 9224227824150619963546) (lf 8855392002071987912728) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564368585) (lf 8855364996966898057270) (lf 14564368585) (lf 14564368585)) (node (lf 66528440295481) (lf 7674584201973245181964) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1351843) (lf 1144024269602144328) (lf 1071953475719856176) (lf 1351843)) (node (lf 15503843527) (lf 918821193724297246) (lf 15503843527) (lf 15503843527)) (node (lf 1876163) (lf 9371900864724097204300) (lf 1876163) (lf 1876163)) (node (lf 3195149) (lf 6936714440123032567822) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 1044913185855307790) (lf 1138823)) (node (lf 15637815461) (lf 1080987066810892384) (lf 8707746006181656166450) (lf 15637815461)) (node (lf 114912455598217) (lf 900814488306303020) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693605) (lf 9150666041026793046100) (lf 7315693605) (lf 7315693605))) (node (node (lf 10268844169) (lf 3424599) (lf 8707745989688981749780) (lf 10268844169)) (node (lf 61026184060971) (lf 79173159125008) (lf 61026184060971) (lf 61026184060971)) (node (lf 8781650092566125265038) (lf 1080958476891324460) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 59930162339885) (lf 1062965521945559082) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 10035389090457605734408) (lf 1080943082922860560) (lf 134153036005436) (lf 10035389090457605734408)) (node (lf 64324987297813) (lf 9150359763266782461976) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307415701) (lf 1008908577555300404) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662515) (lf 1098953083654176776) (lf 16443662515) (lf 16443662515))) (node (node (lf 118757524684948) (lf 116561319460916) (lf 8560136018197622521894) (lf 118757524684948)) (node (lf 69823216607263) (lf 7822194193255813709854) (lf 69823216607263) (lf 69823216607263)) (node (lf 1810643) (lf 927843786141843514) (lf 1810643) (lf 1810643)) (node (lf 17114816699) (lf 9002803818478277361676) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 2483200005) (lf 3162419) (lf 9003056021156922195982) (lf 2483200005)) (node (lf 1053944578930204834) (lf 6346364587667236257808) (lf 7674701321951836094524) (lf 1053944578930204834)) (node (lf 15772278987) (lf 6863008545114027376684) (lf 15772278987) (lf 15772278987)) (node (lf 16040927463) (lf 1004384089891045384) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476885643) (lf 3195235) (lf 130852890460196) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 9150485859658302554128) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192781) (lf 837769590141796398) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438094895) (lf 1062965523153518652) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 82814444134824463330082835) (lf 774708756708950046) (lf 6567806592340562624548) (lf 82814444134824463330082835)) (node (lf 1107986125593821334) (lf 1116976278525083672) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 103367511432038938879508502) (lf 112158508154932) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1117027414004498644) (lf 6051198665889813790732) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12684845197) (lf 1008906383028650038) (lf 9002812842170206535722) (lf 12684845197)) (node (lf 1556656) (lf 819741997224329246) (lf 1556656) (lf 1556656)) (node (lf 8389369933) (lf 7822338331533634011208) (lf 8389369933) (lf 8389369933)) (node (lf 1148555360443547838) (lf 8560136003903971360780) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 6567779561946705330196) (lf 2617319431)) (node (lf 26941055082509) (lf 7600770206279531741200) (lf 9003074061943710777406) (lf 26941055082509)) (node (lf 114912724082829) (lf 9150422824656682041388) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175145191) (lf 1004410478975811604) (lf 16175145191) (lf 16175145191))) (node (node (lf 13758734477) (lf 3342709) (lf 127554758180906) (lf 13758734477)) (node (lf 32439284441139) (lf 8855391997673941401616) (lf 32439284441139) (lf 32439284441139)) (node (lf 132505178595473) (lf 1144024264971190318) (lf 132505178595473) (lf 132505178595473)) (node (lf 1974385) (lf 8707502788712033533960) (lf 1974385) (lf 1974385))) (node (node (lf 10268876947) (lf 1144021518340046878) (lf 7674647265562168016932) (lf 10268876947)) (node (lf 138001528627387) (lf 900803496679899160) (lf 138001528627387) (lf 138001528627387)) (node (lf 1777753) (lf 1144046255204073524) (lf 1777753) (lf 1777753)) (node (lf 17114800375) (lf 107761535320076) (lf 17114800375) (lf 17114800375))) (node (node (lf 10551960982613777367054) (lf 1080971125435793466) (lf 8707800044979138199594) (lf 10551960982613777367054)) (node (lf 117111747289221) (lf 837756400431480862) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738600517712) (lf 9372026963314640552008) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195139) (lf 97866064740366) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40133852209159) (lf 3457357) (lf 792714902036152340) (lf 40133852209159)) (node (lf 130304812884139) (lf 79168327237648) (lf 130304812884139) (lf 130304812884139)) (node (lf 8707854109071898083468) (lf 7822347323339725979692) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449960491) (lf 950356289404665892) (lf 7449960491) (lf 7449960491))) (node (node (lf 927820697673220230) (lf 3506559) (lf 129754318340146) (lf 927820697673220230)) (node (lf 64325255864371) (lf 7379409281792660979736) (lf 64325255864371) (lf 64325255864371)) (node (lf 8855446076609772716176) (lf 1080987063388209198) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507192074449) (lf 134149546344456) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671546515) (lf 112163272884270) (lf 9002857874867945439268) (lf 10671546515)) (node (lf 68723570860085) (lf 9150593950447406153752) (lf 68723570860085) (lf 68723570860085)) (node (lf 16711950553) (lf 1008906380411404342) (lf 16711950553) (lf 16711950553)) (node (lf 8121032761) (lf 9002749775282748817420) (lf 8121032761) (lf 8121032761))) (node (node (lf 1351717) (lf 1008918479804039244) (lf 9002857881465015205936) (lf 1351717)) (node (lf 57729259987013) (lf 9150512888952648220702) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892547) (lf 9372026965513663807564) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 6936723447322287325198) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204363) (lf 3309861) (lf 7231970431693979353102) (lf 1204363)) (node (lf 127555161342116) (lf 123158389555296) (lf 9003074055346641010738) (lf 127555161342116)) (node (lf 7969930299079227113608) (lf 1008900880973807660) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443580645) (lf 9372062998708729348180) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379382255801213173892) (lf 3391835) (lf 9003074038853966594068) (lf 7379382255801213173892)) (node (lf 34637904994319) (lf 9150404794865009737744) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750412365) (lf 1144008871808827436) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057823949) (lf 122607492333618) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 114910844559503) (lf 107212048400400) (lf 134153170223166) (lf 114910844559503)) (node (lf 1499191) (lf 918817891967942680) (lf 1499191) (lf 1499191)) (node (lf 8117540287063797563540) (lf 1144016568389681204) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007157) (lf 8707709954294892953608) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 131954482479156) (lf 8707908129171172032550) (lf 1269787)) (node (lf 12819292319) (lf 774706005648179230) (lf 12819292319) (lf 12819292319)) (node (lf 2056403) (lf 9371900854828492554298) (lf 2056403) (lf 2056403)) (node (lf 8389566573) (lf 8560090967907697573900) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 10000343173) (lf 3522869) (lf 93468420816916) (lf 10000343173)) (node (lf 1417261) (lf 7526956208386795044880) (lf 8707746011679214305340) (lf 1417261)) (node (lf 1679437) (lf 7822239236948668891180) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 1004392886252634124) (lf 16577781927) (lf 16577781927))) (node (node (lf 42332338626571) (lf 3309929) (lf 11140530214) (lf 42332338626571)) (node (lf 62125695688721) (lf 8265060158517142978576) (lf 62125695688721) (lf 62125695688721)) (node (lf 53331750363153) (lf 100063880069166) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203907735787) (lf 1062972120357503038) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013723795) (lf 819744752982736926) (lf 7674611236765148987428) (lf 12013723795)) (node (lf 66524279136281) (lf 9150404799263056248856) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023641) (lf 1117005965339246644) (lf 2023641) (lf 2023641)) (node (lf 134706416615636) (lf 666609714423037964) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 14832607373) (lf 1116992774085738550) (lf 1044928579018096682) (lf 14832607373)) (node (lf 1614019) (lf 927828389891833886) (lf 1614019) (lf 1614019)) (node (lf 14832804045) (lf 918844283468480584) (lf 14832804045) (lf 14832804045)) (node (lf 8523849849) (lf 8560172032700990390284) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 10134560903) (lf 3227973) (lf 7674584206371291693076) (lf 10134560903)) (node (lf 59926672416781) (lf 711647914283483152) (lf 9003074071839315427408) (lf 59926672416781)) (node (lf 114912724033677) (lf 7600959372857044434988) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803301) (lf 14161313828) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 43432789811215) (lf 3449251) (lf 97868346441776) (lf 43432789811215)) (node (lf 63225878454323) (lf 8855446040869469945872) (lf 63225878454323) (lf 63225878454323)) (node (lf 132506252353741) (lf 112158508154926) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584211025) (lf 6493920521460625080328) (lf 7584211025) (lf 7584211025))) (node (node (lf 117108257235077) (lf 1008900885470511148) (lf 846766893926121508) (lf 117108257235077)) (node (lf 103916399583387) (lf 8855355973274968883224) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973385241) (lf 8855274924974350483510) (lf 5973385241) (lf 5973385241)) (node (lf 17114783975) (lf 130851279847436) (lf 17114783975) (lf 17114783975))) (node (node (lf 999903581552459926) (lf 107214866972730) (lf 801737494453698608) (lf 999903581552459926)) (node (lf 8412670170696942895236) (lf 8855337962174994251806) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123709958095056) (lf 7822347340931912024140) (lf 123709958095056) (lf 123709958095056)) (node (lf 3318163) (lf 107761669537806) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205138888510980100) (lf 3440975) (lf 9002803822876323872788) (lf 9740205138888510980100)) (node (lf 130304007577765) (lf 1080943082922688528) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929465414) (lf 927836089560449068) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726059) (lf 116009483042852) (lf 15906726059) (lf 15906726059))) (node (node (lf 1187857) (lf 107212047761424) (lf 12751192120) (lf 1187857)) (node (lf 29140480991253) (lf 8855148807692109463576) (lf 29140480991253) (lf 29140480991253)) (node (lf 1745107) (lf 1117024657037197358) (lf 1745107) (lf 1745107)) (node (lf 132507057856689) (lf 6567806576947399835656) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12282159239) (lf 131954482479150) (lf 8707908128071660404772) (lf 12282159239)) (node (lf 12685107373) (lf 1080947481775046680) (lf 12685107373) (lf 12685107373)) (node (lf 16711884953) (lf 9372026953419035902006) (lf 16711884953) (lf 16711884953)) (node (lf 1121531563521933528) (lf 6567806579146423091212) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10847144912193109418018) (lf 1144026468625399884) (lf 855781789896474674) (lf 10847144912193109418018)) (node (lf 44535120437257) (lf 9150539910550412492830) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925283) (lf 8855392031758801862734) (lf 1925283) (lf 1925283)) (node (lf 3277077) (lf 7674611224670521081870) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155655) (lf 3424537) (lf 6936768483318561112078) (lf 155655)) (node (lf 1035927981061849222) (lf 113262784905294) (lf 1098976173398360114) (lf 1035927981061849222)) (node (lf 99135164195684672269221896) (lf 9371954882630858309662) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876069) (lf 9150666037728258162766) (lf 1876069) (lf 1876069))) (node (node (lf 9731907719) (lf 3391829) (lf 9002812830075578630164) (lf 9731907719)) (node (lf 8707655931444491223180) (lf 900799095143563280) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405666967755) (lf 954857687324721196) (lf 131405666967755) (lf 131405666967755)) (node (lf 15772246187) (lf 1004417077119418404) (lf 15772246187) (lf 15772246187))) (node (node (lf 44531361898505) (lf 878304191582781456) (lf 16375513144) (lf 44531361898505)) (node (lf 64325524332597) (lf 6715389545532692463640) (lf 64325524332597) (lf 64325524332597)) (node (lf 48933972254741) (lf 139646433460270) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367919390896) (lf 792708304966385672) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10330573011789929414664) (lf 139648916504622) (lf 6936768496512700645414) (lf 10330573011789929414664)) (node (lf 69823216705591) (lf 774706000413687838) (lf 69823216705591) (lf 69823216705591)) (node (lf 778267) (lf 900822188377571386) (lf 778267) (lf 778267)) (node (lf 136905574121688) (lf 8707628891700623392780) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 9002857862773317533710) (lf 7158066364012550996100)) (node (lf 32438747504683) (lf 131954482577520) (lf 1098981670956531768) (lf 32438747504683)) (node (lf 1663051) (lf 837764092583641132) (lf 1663051) (lf 1663051)) (node (lf 15906676901) (lf 1117015861212676192) (lf 15906676901) (lf 15906676901))) (node (node (lf 9597722763) (lf 3408225) (lf 11006312484) (lf 9597722763)) (node (lf 61026049810471) (lf 9150422809263519252496) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523123217) (lf 113254932578350) (lf 44535523123217) (lf 44535523123217)) (node (lf 1080994218401956012) (lf 1099000916571226162) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 792713258540826760) (lf 107212584632344) (lf 129756331606096) (lf 792713258540826760)) (node (lf 34638307680295) (lf 1143997876691910680) (lf 34638307680295) (lf 34638307680295)) (node (lf 729159) (lf 109959484866612) (lf 729159) (lf 729159)) (node (lf 68727329169461) (lf 6051171644292049518604) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1532059) (lf 139648916504628) (lf 9002803834970951778346) (lf 1532059)) (node (lf 140200551866527) (lf 918821190502826014) (lf 140200551866527) (lf 140200551866527)) (node (lf 9224371956932425629850) (lf 9150666026733141884986) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852565098911132447113276) (lf 882782497342423052) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221601413) (lf 3178809) (lf 107762072190996) (lf 13221601413)) (node (lf 33538124898341) (lf 9150269686876188377104) (lf 8707908141265799938108) (lf 33538124898341)) (node (lf 59928551661581) (lf 9371765739143089799212) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807751488355205487820872) (lf 1062965519932293132) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13758472331) (lf 3285391) (lf 96768432144426) (lf 13758472331)) (node (lf 16174686381) (lf 7822347307946563190800) (lf 16174686381) (lf 16174686381)) (node (lf 123709085573325) (lf 102262903357486) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203773452495) (lf 6567671468958578475016) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46730922074131) (lf 927848736225869854) (lf 6567833613938326896676) (lf 46730922074131)) (node (lf 34638576115755) (lf 8855274908481676066840) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827015) (lf 1144030862041055284) (lf 1827015) (lf 1827015)) (node (lf 8121147495) (lf 9002677717688710758412) (lf 8121147495) (lf 8121147495))) (node (node (lf 990895282450497676) (lf 900827140340645946) (lf 7674692304856976687146) (lf 990895282450497676)) (node (lf 55531042054213) (lf 86869740519454) (lf 55531042054213) (lf 55531042054213)) (node (lf 1040479) (lf 9371873840927309676616) (lf 1040479) (lf 1040479)) (node (lf 8523751521) (lf 9003056020057410568204) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 13355835527) (lf 3375433) (lf 765693304271880212) (lf 13355835527)) (node (lf 90673421238059478307651596) (lf 7600833256674315042832) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886822541) (lf 900814491796176940) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905372803273) (lf 14161412144) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 87420906365063) (lf 3391869) (lf 127555160834096) (lf 87420906365063)) (node (lf 1089973376620322978) (lf 1080943083728535568) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 132505178546321) (lf 1117005965339246638) (lf 132505178546321) (lf 132505178546321)) (node (lf 7584194609) (lf 96766150443016) (lf 7584194609) (lf 7584194609))) (node (node (lf 3691192343) (lf 1116999921515298860) (lf 1098968476816965668) (lf 3691192343)) (node (lf 7010609527555859234970) (lf 8855364980474223640600) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 5973286937) (lf 8855355989767643299894) (lf 5973286937) (lf 5973286937)) (node (lf 8121147509) (lf 738667308461096972) (lf 8121147509) (lf 8121147509))) (node (node (lf 319523) (lf 1080973874818842696) (lf 882802288551723056) (lf 319523)) (node (lf 98531217785703672605851654) (lf 7822338308443889827870) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892581) (lf 8855392030659290234956) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 6125057700878335901710) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 855761998687174670) (lf 1204357)) (node (lf 15637815463) (lf 1117009268907638868) (lf 8707718984583891894322) (lf 15637815463)) (node (lf 128107132035271) (lf 1116979577328959518) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047258149) (lf 9372062995410194464846) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731907717) (lf 3539285) (lf 1098959680723943444) (lf 9731907717)) (node (lf 26941189349415) (lf 1008885487811067920) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125297862) (lf 1008900882853265452) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930637) (lf 1099000915631702052) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 44533509398537) (lf 954870333050617872) (lf 127555966140476) (lf 44533509398537)) (node (lf 33538661720085) (lf 7822194189957278826520) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400632852) (lf 100063880069172) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679219) (lf 8781451894593591590920) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330573028832560971784) (lf 109964249595956) (lf 1062940778772758566) (lf 10330573028832560971784)) (node (lf 34638307647519) (lf 7379472335485979164702) (lf 34638307647519) (lf 34638307647519)) (node (lf 614427) (lf 918836586887086138) (lf 614427) (lf 614427)) (node (lf 8523833403) (lf 792710503989641228) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 2483101701) (lf 3359023) (lf 8707800029585975410702) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 139648916504700) (lf 1098992666072973368) (lf 90068884532267569981440010)) (node (lf 13893214411) (lf 1116987273641361452) (lf 13893214411) (lf 13893214411)) (node (lf 7449944167) (lf 9372063014101892137072) (lf 7449944167) (lf 7449944167))) (node (node (lf 10403045515) (lf 3514795) (lf 114360215797796) (lf 10403045515)) (node (lf 34637770711055) (lf 7822320286348798918672) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750395977) (lf 136347495333934) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574799) (lf 129757338239032) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 936845489248239752) (lf 1116999920173121560) (lf 134156257230956) (lf 936845489248239752)) (node (lf 855784546461073558) (lf 954846689523826712) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 974919) (lf 1008918473160097844) (lf 974919) (lf 974919)) (node (lf 112434676557187076642734132) (lf 8707502790911056789516) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12550627467) (lf 918841538581725238) (lf 7231925411090868355114) (lf 12550627467)) (node (lf 12752224432) (lf 1116979577059917854) (lf 12752224432) (lf 12752224432)) (node (lf 8389402717) (lf 9372062984415078187066) (lf 8389402717) (lf 8389402717)) (node (lf 140204578824383) (lf 7010609501709550452748) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1105927) (lf 3440955) (lf 134150351650836) (lf 1105927)) (node (lf 59927477723179) (lf 711647909451644944) (lf 9003074060844199149628) (lf 59927477723179)) (node (lf 100344827939109294114947084) (lf 7822257251347178405932) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282196226605860044872) (lf 1098956382189281294) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 112711552868493) (lf 3195253) (lf 104465013653546) (lf 112711552868493)) (node (lf 16174686353) (lf 927820696397660176) (lf 16174686353) (lf 16174686353)) (node (lf 114912858284177) (lf 1080973869248479278) (lf 114912858284177) (lf 114912858284177)) (node (lf 1144046262788374734) (lf 639585917635510280) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 83418980840614172431630340) (lf 1116999920575774750) (lf 9002803831672416895012) (lf 83418980840614172431630340)) (node (lf 94905178124558541550600218) (lf 7822320290746845429784) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1630359) (lf 1144037459110920244) (lf 1630359) (lf 1630359)) (node (lf 8523800631) (lf 96766418878476) (lf 8523800631) (lf 8523800631))) (node (node (lf 10551960965571011592206) (lf 1008908582051905594) (lf 9002857878166480322602) (lf 10551960965571011592206)) (node (lf 117111747322053) (lf 9371765731446508404766) (lf 117111747322053) (lf 117111747322053)) (node (lf 2089183) (lf 8855446071655795523656) (lf 2089183) (lf 2089183)) (node (lf 8121098337) (lf 91268994875406) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 1122313) (lf 3375437) (lf 8707628896098669903892) (lf 1122313)) (node (lf 95119232770189) (lf 9150359758868735950864) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 9150503889449974857772) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9150666052579048063176) (lf 15839518828) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 113810124955783) (lf 3383707) (lf 11945836594) (lf 113810124955783)) (node (lf 33538930286643) (lf 1143993478646038544) (lf 33538930286643) (lf 33538930286643)) (node (lf 8855378520966094717072) (lf 1117009263874179118) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507192107241) (lf 114358336749576) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671562903) (lf 10939170862) (lf 8560136017098110894116) (lf 10671562903)) (node (lf 9224218816401005428890) (lf 9150539907251877609496) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16711885013) (lf 8855392018564662329398) (lf 16711885013) (lf 16711885013)) (node (lf 8121131113) (lf 8560027917512914272268) (lf 8121131113) (lf 8121131113))) (node (node (lf 1368227) (lf 927853686511222860) (lf 1098975073886732336) (lf 1368227)) (node (lf 13893165191) (lf 9371864810638310735902) (lf 13893165191) (lf 13893165191)) (node (lf 1876131) (lf 8855446073854818779212) (lf 1876131) (lf 1876131)) (node (lf 3244301) (lf 7674584203072756809742) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 1062927584633225230) (lf 1204359)) (node (lf 15637717129) (lf 1080987068958376032) (lf 8560226096787239862322) (lf 15637717129)) (node (lf 128106595131529) (lf 918828887084220460) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564549) (lf 1080980467123880020) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187435657) (lf 3473751) (lf 9002893894868871446548) (lf 110511187435657)) (node (lf 34637904994343) (lf 1143993478645448720) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092016033906830) (lf 9372026947921477763116) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68726792233005) (lf 1004400585250062384) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 79724190736521) (lf 1080971122617221136) (lf 114361960628286) (lf 79724190736521)) (node (lf 93091568025198314593337380) (lf 774702707113295896) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330671253) (lf 1080966172666970164) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880243) (lf 7231970428395444469768) (lf 16577880243) (lf 16577880243))) (node (node (lf 972861642219094152) (lf 123156241842228) (lf 8707709970787567370278) (lf 972861642219094152)) (node (lf 12819325111) (lf 8264916051025648255006) (lf 12819325111) (lf 12819325111)) (node (lf 1810635) (lf 9371873833230728282170) (lf 1810635) (lf 1810635)) (node (lf 16846315707) (lf 801717703244398604) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4630683653) (lf 3391797) (lf 8781713106670514438158) (lf 4630683653)) (node (lf 1053936882281627786) (lf 684626311687372816) (lf 8707718990081450033212) (lf 1053936882281627786)) (node (lf 13893197963) (lf 7379517379178834346028) (lf 13893197963) (lf 13893197963)) (node (lf 16577847527) (lf 1004400582565707784) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624500363) (lf 3309923) (lf 134151425392676) (lf 13624500363)) (node (lf 1450033) (lf 900799098633388048) (lf 1450033) (lf 1450033)) (node (lf 53331750395921) (lf 1008906378532012078) (lf 53331750395921) (lf 53331750395921)) (node (lf 110621361578709332567834702) (lf 1062972120223285308) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10134659219) (lf 878296495940796446) (lf 765702100364902436) (lf 10134659219)) (node (lf 1107989974220062870) (lf 83571205636120) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777875) (lf 1144026463994478644) (lf 1777875) (lf 1777875)) (node (lf 136355885498596) (lf 6272559594774731063308) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 12684796045) (lf 1008913531129298998) (lf 846770192461004842) (lf 12684796045)) (node (lf 1540272) (lf 837756396002246686) (lf 1540272) (lf 1540272)) (node (lf 15101305045) (lf 8265060189303468556360) (lf 15101305045) (lf 15101305045)) (node (lf 1148555359906676926) (lf 8707709956493916209164) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 738671706507608084) (lf 4764803079)) (node (lf 59926672416805) (lf 7822131135164449013776) (lf 8707800059272789360708) (lf 59926672416805)) (node (lf 112713566560397) (lf 837764097012875308) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835915977) (lf 1044957719029415956) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7527046280383705464964) (lf 3252619) (lf 129753781469226) (lf 7527046280383705464964)) (node (lf 30240126951443) (lf 9150539902853831098384) (lf 30240126951443) (lf 30240126951443)) (node (lf 123709085556937) (lf 954875276826345518) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584211053) (lf 9002650693891923230728) (lf 7584211053) (lf 7584211053))) (node (node (lf 14295408787) (lf 107213926858796) (lf 8707664933691781955620) (lf 14295408787)) (node (lf 103916399648939) (lf 9371846792941266337816) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510288981) (lf 136347764326452) (lf 6510288981) (lf 6510288981)) (node (lf 16712130791) (lf 114358605185036) (lf 16712130791) (lf 16712130791))) (node (node (lf 86441664369572064459407374) (lf 1116994973108994106) (lf 8707908131370195288106) (lf 86441664369572064459407374)) (node (lf 8412670172896167502018) (lf 9371783745845017919518) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1013431976714764496) (lf 1117002667073142856) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3252619) (lf 9529917454) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40133852209157) (lf 3490125) (lf 7231916391796985692180) (lf 40133852209157)) (node (lf 130303739125901) (lf 918813493921431568) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695823) (lf 8265069181109560524844) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 1004399484933111844) (lf 16040960235) (lf 16040960235))) (node (node (lf 927828394321764490) (lf 3539327) (lf 130853829984306) (lf 927828394321764490)) (node (lf 33538661834789) (lf 7526983234382605828120) (lf 33538661834789) (lf 33538661834789)) (node (lf 696403) (lf 1117015860944044078) (lf 696403) (lf 696403)) (node (lf 132507192074417) (lf 738665109437841416) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12282159251) (lf 113262784528430) (lf 8707718976887310499876) (lf 12282159251)) (node (lf 68723570860077) (lf 1008889887736987672) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101272217) (lf 9371954895824997842998) (lf 15101272217) (lf 15101272217)) (node (lf 8120901689) (lf 747674507715854348) (lf 8120901689) (lf 8120901689))) (node (node (lf 10773348927598900822020) (lf 1080976073842098252) (lf 8560172052492199690288) (lf 10773348927598900822020)) (node (lf 40136939708425) (lf 927828392979054622) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892515) (lf 1117004866096398412) (lf 1892515) (lf 1892515)) (node (lf 3522833) (lf 7674593210272011567118) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335435) (lf 3326245) (lf 7674692289463813898254) (lf 1335435)) (node (lf 127554490237064) (lf 1144037463741677664) (lf 936852081955274808) (lf 127554490237064)) (node (lf 8560226109437932765320) (lf 1080958476085477420) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241477) (lf 1144030862041382996) (lf 15638241477) (lf 15638241477))) (node (node (lf 1138699) (lf 3490139) (lf 91270471270436) (lf 1138699)) (node (lf 61027123601455) (lf 819734305340571664) (lf 61027123601455) (lf 61027123601455)) (node (lf 62127843434573) (lf 100059182432302) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057627309) (lf 950362887414054962) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 97316510998665) (lf 1144021517400522768) (lf 114362363281476) (lf 97316510998665)) (node (lf 34638441930803) (lf 1008889885857529880) (lf 34638441930803) (lf 34638441930803)) (node (lf 9003002018649834406036) (lf 918844280247222324) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 66528306159669) (lf 8781496930589865377800) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 3959676955) (lf 136350381572148) (lf 6567833617236861780010) (lf 3959676955)) (node (lf 17114325175) (lf 9371720695450234617886) (lf 17114325175) (lf 17114325175)) (node (lf 1728667) (lf 8855446063959214129210) (lf 1728667) (lf 1728667)) (node (lf 8389566525) (lf 8707664920497642422284) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 11074084997) (lf 3359031) (lf 96766955749396) (lf 11074084997)) (node (lf 26941055131685) (lf 7600743184681767469072) (lf 8781532987974186729532) (lf 26941055131685)) (node (lf 59928551710789) (lf 8264961094718503436332) (lf 59928551710789) (lf 59928551710789)) (node (lf 9076870068535266164902) (lf 122604942196748) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42334217707533) (lf 3342697) (lf 103365233573926) (lf 42334217707533)) (node (lf 62125695672337) (lf 8855355968876922372112) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843385361) (lf 1144014369366392878) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192090831) (lf 1071979320820219984) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12013756563) (lf 878301993499017246) (lf 8560054952304818077732) (lf 12013756563)) (node (lf 66524279119897) (lf 819738703387082776) (lf 66524279119897) (lf 66524279119897)) (node (lf 1777815) (lf 113258019799092) (lf 1777815) (lf 1777815)) (node (lf 136355885383892) (lf 6936642381429482881036) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 103364428988556) (lf 1116999922186387510) (lf 1062942977796014122) (lf 103364428988556)) (node (lf 1630403) (lf 954849988058710046) (lf 1630403) (lf 1630403)) (node (lf 1810645) (lf 8265069196502723313736) (lf 1810645) (lf 1810645)) (node (lf 8523849841) (lf 8707745985290935238668) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 11208302727) (lf 3260741) (lf 8707601874500905631764) (lf 11208302727)) (node (lf 33538124849165) (lf 774698303832293392) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306960662733) (lf 7822320301741961707564) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175145189) (lf 11006631972) (lf 16175145189) (lf 16175145189))) (node (node (lf 43433863553039) (lf 3539321) (lf 11811618864) (lf 43433863553039)) (node (lf 63225610002451) (lf 9150593946049359642640) (lf 63225610002451) (lf 63225610002451)) (node (lf 123709085556881) (lf 1144026463994478638) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584194665) (lf 8707529810309797806088) (lf 7584194665) (lf 7584194665))) (node (node (lf 14295408773) (lf 1008913530458210348) (lf 936838887815708708) (lf 14295408773)) (node (lf 138001394393259) (lf 9150503878454858579992) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510288969) (lf 9150422830154240180278) (lf 6510288969) (lf 6510288969)) (node (lf 17114783927) (lf 134149814779916) (lf 17114783927) (lf 17114783927))) (node (node (lf 999903581552459918) (lf 1144021520219095098) (lf 7231925414389403238448) (lf 999903581552459918)) (node (lf 8412670172895966150788) (lf 9150485867354883948574) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709958062288) (lf 8265069198701746569292) (lf 123709958062288) (lf 123709958062288)) (node (lf 3326211) (lf 114358739402766) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740205143286557491204) (lf 3457359) (lf 801722101290909716) (lf 9740205143286557491204)) (node (lf 103915728511117) (lf 1116971880478523408) (lf 103915728511117) (lf 103915728511117)) (node (lf 100948774286038799349235726) (lf 9371873825534146887724) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846282987) (lf 122606552809508) (lf 16846282987) (lf 16846282987))) (node (node (lf 9346855575561) (lf 89619861766160) (lf 13153894456) (lf 9346855575561)) (node (lf 64324987412517) (lf 9150296712871999160344) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728707) (lf 131949717749806) (lf 1728707) (lf 1728707)) (node (lf 132507057660081) (lf 765686707202113544) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6715326495144419672198) (lf 136350381572142) (lf 9003056033251550101540) (lf 6715326495144419672198)) (node (lf 1548461) (lf 9372026936926361485336) (lf 1548461) (lf 1548461)) (node (lf 9150593986187708924056) (lf 1116992771468492854) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 136905708437736) (lf 765688906225369100) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10847144907794593103878) (lf 954876383787122766) (lf 936846584397103154) (lf 10847144907794593103878)) (node (lf 57730333745221) (lf 954849990743326750) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990851) (lf 9150539936938691559502) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 8560054940210190172174) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473689) (lf 6936777490517815869454) (lf 77978150488493595035746308)) (node (lf 11879637157) (lf 1144027568137027662) (lf 7010609522600271380530) (lf 11879637157)) (node (lf 99135754527527676485877768) (lf 9150666011339979096094) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315726437) (lf 1080977168588996686) (lf 7315726437) (lf 7315726437))) (node (node (lf 10268778631) (lf 3424597) (lf 846758097833099284) (lf 10268778631)) (node (lf 8707709976289488486540) (lf 918813493921480720) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405666967751) (lf 9371900847131911159852) (lf 131405666967751) (lf 131405666967751)) (node (lf 9224444023324234301610) (lf 1062965521542905892) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44533509398543) (lf 900827137522073616) (lf 104466221613116) (lf 44533509398543)) (node (lf 31339638464533) (lf 6862963498122637312024) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 954863182198259764) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367650955440) (lf 7231925392399170682888) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10330573028832560988180) (lf 139651063988270) (lf 6936777503711955402790) (lf 10330573028832560988180)) (node (lf 34638576082975) (lf 774706000816341022) (lf 34638576082975) (lf 34638576082975)) (node (lf 680011) (lf 7822338323837052616762) (lf 680011) (lf 680011)) (node (lf 2056315) (lf 8781415867995595816972) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1089541) (lf 3326247) (lf 8560145012202737745934) (lf 1089541)) (node (lf 25841543503883) (lf 1144046259834699888) (lf 1062953972912341048) (lf 25841543503883)) (node (lf 5302231115) (lf 918828887084269612) (lf 5302231115) (lf 5302231115)) (node (lf 16443547845) (lf 9372063005305799114848) (lf 16443547845) (lf 16443547845))) (node (node (lf 10403029131) (lf 3440993) (lf 103365099356196) (lf 10403029131)) (node (lf 34637770743823) (lf 837748703850086416) (lf 34637770743823) (lf 34637770743823)) (node (lf 62128917192783) (lf 116553870114862) (lf 62128917192783) (lf 62128917192783)) (node (lf 1067481769849749676) (lf 116011093688376) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 936828446616682632) (lf 878304192119652376) (lf 130855843250256) (lf 936828446616682632)) (node (lf 93696104730989123407855638) (lf 837753097467363352) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729111) (lf 1144024264971190324) (lf 729111) (lf 729111)) (node (lf 112434676557187077582389300) (lf 6272532573176966791180) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10671579283) (lf 139651063988276) (lf 801734195918815274) (lf 10671579283)) (node (lf 1144019321196298398) (lf 954849988058660894) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1810525) (lf 1080966173472718906) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 1044912086343680012) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074183301) (lf 3277113) (lf 114359142055956) (lf 11074183301)) (node (lf 24741897609229) (lf 684626316519211024) (lf 8781695117560772362300) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 7379535393577343860780) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282196226605860044900) (lf 1062972117002059788) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9731940485) (lf 3342703) (lf 97867943788586) (lf 9731940485)) (node (lf 132503030833297) (lf 8265069165716397735952) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178595533) (lf 1144016568389681198) (lf 132505178595533) (lf 132505178595533)) (node (lf 9372026984762366017742) (lf 630578718380752904) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46732801122323) (lf 954870333990141982) (lf 792723698129174564) (lf 46732801122323)) (node (lf 94902964506261946789871642) (lf 9150422813661565763608) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2023647) (lf 1080987063388209204) (lf 2023647) (lf 2023647)) (node (lf 8121147447) (lf 90169349013516) (lf 8121147447) (lf 8121147447))) (node (node (lf 120958896734348) (lf 918841538850160698) (lf 8560136020396645777450) (lf 120958896734348)) (node (lf 97926681079912863791333380) (lf 1144001175226843166) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778271) (lf 8855392028460266979400) (lf 778271) (lf 778271)) (node (lf 8389599345) (lf 9003074034455920082956) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 11208417415) (lf 3408201) (lf 6936741465019331723284) (lf 11208417415)) (node (lf 97318390292621) (lf 7822194185559232315408) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960629901) (lf 9371846803936382615596) (lf 130306960629901) (lf 130306960629901)) (node (lf 16712081641) (lf 14966718512) (lf 16712081641) (lf 16712081641))) (node (node (lf 113809185431687) (lf 3416479) (lf 129754184122416) (lf 113809185431687)) (node (lf 1089971177395601554) (lf 9372026932528314974224) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132506252353681) (lf 113258019799086) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584161873) (lf 9127264264) (lf 7584161873) (lf 7584161873))) (node (node (lf 3691241495) (lf 94568939749420) (lf 7010609514903689986084) (lf 3691241495)) (node (lf 9224227824150620029098) (lf 9150512885654113337368) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8120901657) (lf 9150503894947532996662) (lf 8120901657) (lf 8120901657)) (node (lf 8121147497) (lf 6936714439023520940044) (lf 8121147497) (lf 8121147497))) (node (node (lf 352291) (lf 1117002671837872200) (lf 1044931877552980016) (lf 352291)) (node (lf 13893181639) (lf 8855355976573503766558) (lf 13893181639) (lf 13893181639)) (node (lf 1925349) (lf 9150539935839179931724) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 6272631653468280750094) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 882783596854050830) (lf 1335429)) (node (lf 15637733513) (lf 116561319788628) (lf 7674728338052042227762) (lf 15637733513)) (node (lf 119311039013061) (lf 9372062969021915398174) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852630117) (lf 1144027563506499662) (lf 7852630117) (lf 7852630117))) (node (node (lf 10268778629) (lf 3359063) (lf 7231970434992514236436) (lf 10268778629)) (node (lf 34637904994347) (lf 1080943082922737680) (lf 34637904994347) (lf 34637904994347)) (node (lf 8191291231262545068174) (lf 9371954890327439704108) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930605) (lf 950362886608748582) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10035389090457605750796) (lf 1008913528579162128) (lf 129754989428796) (lf 10035389090457605750796)) (node (lf 64325524299813) (lf 8264916047727113371672) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762974708232082422267924) (lf 900822184887795764) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577896691) (lf 846751500763332616) (lf 16577896691) (lf 16577896691))) (node (node (lf 84122707067016) (lf 112163272884276) (lf 7010609516003201613862) (lf 84122707067016)) (node (lf 69823216672815) (lf 7527046288075924013086) (lf 69823216672815) (lf 69823216672815)) (node (lf 1007643) (lf 9371864826031473524794) (lf 1007643) (lf 1007643)) (node (lf 17114816755) (lf 6936768482219049484300) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 4630585349) (lf 3457327) (lf 8781587005880947834894) (lf 4630585349)) (node (lf 129205167022219) (lf 139651063988348) (lf 1062977062656868408) (lf 129205167022219)) (node (lf 15772262603) (lf 94566321913900) (lf 15772262603) (lf 15772262603)) (node (lf 7047274535) (lf 1144046255204171888) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 3539297) (lf 127554355527716) (lf 11476787339)) (node (lf 61027123585063) (lf 8265042144118633463824) (lf 61027123585063) (lf 61027123585063)) (node (lf 62127843418185) (lf 8321925166) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574767) (lf 134154579509304) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1204243) (lf 107212585271320) (lf 6936723459416915230756) (lf 1204243)) (node (lf 1107989974220161190) (lf 1008889885857579032) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 581655) (lf 1080976068271767604) (lf 581655) (lf 581655)) (node (lf 136905641320661) (lf 9002650696090946486284) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10403094669) (lf 927848737836482614) (lf 8560090984400371990570) (lf 10403094669)) (node (lf 1556668) (lf 86869740470302) (lf 1556668) (lf 1556668)) (node (lf 6241820749) (lf 1144016568390221882) (lf 6241820749) (lf 6241820749)) (node (lf 140204310388927) (lf 7231970430594467725324) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1006706695) (lf 3473723) (lf 6272631656766815633428) (lf 1006706695)) (node (lf 59926403964941) (lf 7379409277394614468624) (lf 8781532989073698357310) (lf 59926403964941)) (node (lf 100344827939109294114897932) (lf 8264979109117012951084) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13282196226605860028488) (lf 950349691261059092) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 11610988677) (lf 3277173) (lf 107763548586026) (lf 11610988677)) (node (lf 16174686353) (lf 9371873810140984098832) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353743) (lf 1117002666804314158) (lf 132506252353743) (lf 132506252353743)) (node (lf 1144046262788341966) (lf 6936615357632695353352) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10182981059645083369476) (lf 89620801880094) (lf 801730897383931940) (lf 10182981059645083369476)) (node (lf 105016045559987) (lf 8855337958876459368472) (lf 105016045559987) (lf 105016045559987)) (node (lf 2023575) (lf 1117024657037197364) (lf 2023575) (lf 2023575)) (node (lf 7986798647) (lf 9395699724) (lf 7986798647) (lf 7986798647))) (node (node (lf 10551960982613777399830) (lf 1008913531397734458) (lf 8560145027595900534826) (lf 10551960982613777399830)) (node (lf 117111478853765) (lf 8264979101420431556638) (lf 117111478853765) (lf 117111478853765)) (node (lf 1826975) (lf 9150666034429723279432) (lf 1826975) (lf 1826975)) (node (lf 3162371) (lf 93468018163726) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13745036271623) (lf 3391821) (lf 9002776801278559600660) (lf 13745036271623)) (node (lf 130303739125925) (lf 774698309066784784) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132620) (lf 918828890305691692) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976939) (lf 16376389748) (lf 7449976939) (lf 7449976939))) (node (node (lf 711647915559436422) (lf 3441023) (lf 103366038880306) (lf 711647915559436422)) (node (lf 31339638579237) (lf 6346391613663047041048) (lf 31339638579237) (lf 31339638579237)) (node (lf 8855446076609906966672) (lf 116556554731566) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192107217) (lf 127552476479496) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10268893319) (lf 107214866432046) (lf 8707709969688055742500) (lf 10268893319)) (node (lf 1548349) (lf 954846692208443416) (lf 1548349) (lf 1548349)) (node (lf 14564368537) (lf 8855446061760190873654) (lf 14564368537) (lf 14564368537)) (node (lf 8121131065) (lf 8707601870102859120652) (lf 8121131065) (lf 8121131065))) (node (node (lf 1400995) (lf 954875282128011340) (lf 8707709976285125509168) (lf 1400995)) (node (lf 8486430125394151096454) (lf 7822347315643144585246) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925351) (lf 9150666036628746534988) (lf 1925351) (lf 1925351)) (node (lf 3375377) (lf 8707601871202370748430) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 1098956382189060110) (lf 1335431)) (node (lf 15637815433) (lf 1117015865977405536) (lf 8707908135768241799218) (lf 15637815433)) (node (lf 128107668971721) (lf 927836086473179180) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852564517) (lf 9372026969911710318676) (lf 7852564517) (lf 7852564517))) (node (node (lf 13490069641) (lf 3539287) (lf 8707800032884510294036) (lf 13490069641)) (node (lf 26941189316623) (lf 7822239221555506102288) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 1116987273910353964) (lf 1712209) (lf 1712209)) (node (lf 110016824881924623630630988) (lf 122607358115888) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 97316511015053) (lf 1116999919636250640) (lf 129755123646526) (lf 97316511015053)) (node (lf 93091568025198314593337364) (lf 9371720692151699734552) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 1116994970222805044) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315699) (lf 7674692286165279014920) (lf 16846315699) (lf 16846315699))) (node (node (lf 118757524684936) (lf 123158389325876) (lf 8781496947082539794470) (lf 118757524684936)) (node (lf 12819325087) (lf 8855211861385427648542) (lf 12819325087) (lf 12819325087)) (node (lf 2056413) (lf 9150539925943575281722) (lf 2056413) (lf 2056413)) (node (lf 16846250171) (lf 6936777489418304241676) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630814725) (lf 3424565) (lf 90169885884436) (lf 4630814725)) (node (lf 8633913990596238000266) (lf 6862873421732043227152) (lf 8781505966376422457404) (lf 8633913990596238000266)) (node (lf 15772246155) (lf 7527091331768779194412) (lf 15772246155) (lf 15772246155)) (node (lf 16040911047) (lf 1004384090159480844) (lf 16040911047) (lf 16040911047))) (node (node (lf 7453250302387237781643) (lf 3178857) (lf 93469628776486) (lf 7453250302387237781643)) (node (lf 26941189365777) (lf 9371846788543219826704) (lf 26941189365777) (lf 26941189365777)) (node (lf 62127843418129) (lf 1080963973643681838) (lf 62127843418129) (lf 62127843418129)) (node (lf 110621361578709332567834670) (lf 1071972722408276028) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10403094675) (lf 107212987285534) (lf 6936741473815424745508) (lf 10403094675)) (node (lf 31339772813337) (lf 7527091320773662916632) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827033) (lf 1008919572671742004) (lf 1827033) (lf 1827033)) (node (lf 136355885498580) (lf 6493920523659648335884) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 14832279693) (lf 1080963977066709046) (lf 855777391849963562) (lf 14832279693)) (node (lf 565315) (lf 900806791724957726) (lf 565315) (lf 565315)) (node (lf 15101305037) (lf 8855355999663247949896) (lf 15101305037) (lf 15101305037)) (node (lf 1148553160883421374) (lf 8781496932788888633356) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 6936714443421567451156) (lf 2617368583)) (node (lf 33538393350157) (lf 8855148803294062952464) (lf 8707908145663846449220) (lf 33538393350157)) (node (lf 130305886871693) (lf 9371783753541599313964) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712016103) (lf 1062972117538930708) (lf 16712016103) (lf 16712016103))) (node (node (lf 1171471) (lf 3375481) (lf 130853293113386) (lf 1171471)) (node (lf 63225610018867) (lf 954842294161932304) (lf 63225610018867) (lf 63225610018867)) (node (lf 132505178579145) (lf 1080976068271767598) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584211049) (lf 81372987424776) (lf 7584211049) (lf 7584211049))) (node (node (lf 10268876933) (lf 918841537910636588) (lf 8781451909986754379812) (lf 10268876933)) (node (lf 103916399648923) (lf 7600977376260437671960) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973385289) (lf 1144050653250650164) (lf 5973385289) (lf 5973385289)) (node (lf 16712130743) (lf 127552744914956) (lf 16712130743) (lf 16712130743))) (node (node (lf 105014031999119) (lf 1116999922454822970) (lf 9003056036550084984874) (lf 105014031999119)) (node (lf 7822338331541218279556) (lf 7600959365160463040542) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1013431976714764496) (lf 9372062992111659581512) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3285391) (lf 103363622961166) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133852274697) (lf 3359055) (lf 8560081965106489327636) (lf 40133852274697)) (node (lf 103915728511141) (lf 954842291477266448) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535523139599) (lf 8855364991469339918380) (lf 44535523139599) (lf 44535523139599)) (node (lf 16846266603) (lf 950357388916310052) (lf 16846266603) (lf 16846266603))) (node (node (lf 927828394321764486) (lf 878285499884830736) (lf 134152364916786) (lf 927828394321764486)) (node (lf 33538661834773) (lf 7600770210677578252312) (lf 33538661834773) (lf 33538661834773)) (node (lf 942163) (lf 123153624596526) (lf 942163) (lf 942163)) (node (lf 132507191877809) (lf 6936714436824497684488) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10671546503) (lf 123156241842222) (lf 8707800041680603316260) (lf 10671546503)) (node (lf 68723570810925) (lf 9371954879332323426328) (lf 68723570810925) (lf 68723570810925)) (node (lf 16711885001) (lf 9150666024534118629430) (lf 16711885001) (lf 16711885001)) (node (lf 113643491687329514818043960) (lf 6936723446222775697420) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1026915284114751620) (lf 1117004870861127756) (lf 9002893910262034235440) (lf 1026915284114751620)) (node (lf 57729259986953) (lf 9371873817837565493278) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990891) (lf 9372062994310682837068) (lf 1990891) (lf 1990891)) (node (lf 3358995) (lf 8707610878401625505806) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1597579) (lf 3162407) (lf 8560136005003482988558) (lf 1597579)) (node (lf 127555161342088) (lf 1117024662070427760) (lf 1044938474622779448) (lf 127555161342088)) (node (lf 8560262138234951729288) (lf 1116987273641312300) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241445) (lf 9150666047623862812768) (lf 15638241445) (lf 15638241445))) (node (node (lf 1006739467) (lf 3539291) (lf 93469494558756) (lf 1006739467)) (node (lf 61026184060943) (lf 7379535378184181071888) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535523155985) (lf 102258474123310) (lf 44535523155985) (lf 44535523155985)) (node (lf 1080994218402152652) (lf 1004417078058942514) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 114908697043081) (lf 878288798956634136) (lf 127556503011396) (lf 114908697043081)) (node (lf 31339772796967) (lf 1080947480969199640) (lf 31339772796967) (lf 31339772796967)) (node (lf 9002984002601856041108) (lf 1008916274136809524) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727597867093) (lf 9002893888271801679880) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1302683) (lf 136352529055796) (lf 792726996664057898) (lf 1302683)) (node (lf 17114325151) (lf 86864908632094) (lf 17114325151) (lf 17114325151)) (node (lf 2056395) (lf 9150593969139103825978) (lf 2056395) (lf 2056395)) (node (lf 8389501021) (lf 9002812825677532119052) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 13221568645) (lf 3408183) (lf 97866467393556) (lf 13221568645)) (node (lf 33538393350187) (lf 7822104113566684741648) (lf 8560226102284798001212) (lf 33538393350187)) (node (lf 59928820162629) (lf 8855256905078282829868) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908841) (lf 1004406080392364044) (lf 1908841) (lf 1908841))) (node (node (lf 9887797105876965343236) (lf 3244397) (lf 129753513033766) (lf 9887797105876965343236)) (node (lf 1450157) (lf 9150503874056812068880) (lf 1450157) (lf 1450157)) (node (lf 62128917192721) (lf 1008908577555300398) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735783) (lf 1099008066416705644) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7748434236364146507923) (lf 878304192522305566) (lf 8707628904894762926116) (lf 7748434236364146507923)) (node (lf 1405154423445291032) (lf 7379535382582227583000) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1728711) (lf 1080980466318344244) (lf 1728711) (lf 1728711)) (node (lf 2023543) (lf 7231790286609372577804) (lf 2023543) (lf 2023543))) (node (node (lf 120956615032972) (lf 100066497888310) (lf 1098971775351849002) (lf 120956615032972)) (node (lf 1663171) (lf 1008893184392462366) (lf 1663171) (lf 1663171)) (node (lf 1810637) (lf 8855365006862502707272) (lf 1810637) (lf 1810637)) (node (lf 8523849825) (lf 9002893890470824935436) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 13355786375) (lf 3293509) (lf 9002749779680795328532) (lf 13355786375)) (node (lf 59927477723173) (lf 6715389541134645952528) (lf 59927477723173) (lf 59927477723173)) (node (lf 121510062301325) (lf 8265042159511796252716) (lf 121510062301325) (lf 121510062301325)) (node (lf 136904835899593) (lf 14966620196) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 43433863667727) (lf 3187075) (lf 103365904662576) (lf 43433863667727)) (node (lf 92487031301390908245950482) (lf 1008885489690476560) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 132505178579089) (lf 954876376337989678) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129722695761) (lf 90169080578056) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 954846693886673028) (lf 1080958479508570156) (lf 1044925280483213348) (lf 954846693886673028)) (node (lf 105015911276715) (lf 918817895189413912) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120967257) (lf 9371783759039157452854) (lf 8120967257) (lf 8120967257)) (node (lf 16577781943) (lf 6272631652368769122316) (lf 16577781943) (lf 16577781943))) (node (node (lf 999903581552427150) (lf 918844288233209928) (lf 8560090987698906873904) (lf 999903581552427150)) (node (lf 1630279) (lf 900806795214782494) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 8855365009061525962828) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 129751902421006) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205143287027277830) (lf 3539279) (lf 7010564470111323176980) (lf 9740205143287027277830)) (node (lf 130304007577741) (lf 79173159075856) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644900102929465358) (lf 8265096202707324796972) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 950362886474530852) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175854093) (lf 107212047810576) (lf 15570108472) (lf 26939175854093)) (node (lf 64324987412501) (lf 711652312329994264) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990867) (lf 1144046255204073518) (lf 1990867) (lf 1990867)) (node (lf 132506789224625) (lf 6936741458422261956616) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1253401) (lf 136352529055790) (lf 9003074047650059616292) (lf 1253401)) (node (lf 1564735) (lf 1116976278794076184) (lf 1564735) (lf 1564735)) (node (lf 778333) (lf 9372062982216054931510) (lf 778333) (lf 778333)) (node (lf 136905708437720) (lf 6936741460621285212172) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10847144912192639614982) (lf 1008919579315667022) (lf 1044932977064607794) (lf 10847144912192639614982)) (node (lf 57729259970569) (lf 8855446048566051340318) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990819) (lf 954876379022393422) (lf 1990819) (lf 1990819)) (node (lf 3326229) (lf 8707628892800135020558) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 1106053) (lf 3522841) (lf 8560090969007209201678) (lf 1106053)) (node (lf 11208532105) (lf 1008922877850550356) (lf 8781496953679609561138) (lf 11208532105)) (node (lf 99135754527527676485861384) (lf 1080950780309930014) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852597349) (lf 9372026966613175435342) (lf 7852597349) (lf 7852597349))) (node (node (lf 110511187370119) (lf 3473749) (lf 936830091722686484) (lf 110511187370119)) (node (lf 8707709974640019669132) (lf 927820693310439440) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405666967695) (lf 8855446056262632734764) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941613) (lf 1062972118612672548) (lf 1941613) (lf 1941613))) (node (node (lf 26939175837705) (lf 927848735286345744) (lf 107764756545596) (lf 26939175837705)) (node (lf 64325255864357) (lf 7379472332187444281368) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632900) (lf 1008906378532012084) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085497268139327664) (lf 8560090965708674318344) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 84628054252196339615170568) (lf 100066497314868) (lf 8707664934791293583398) (lf 84628054252196339615170568)) (node (lf 69823216705583) (lf 6715389548831227346974) (lf 69823216705583) (lf 69823216705583)) (node (lf 679963) (lf 8855355991966666555450) (lf 679963) (lf 679963)) (node (lf 8523849851) (lf 9002776796880513089548) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 872488965) (lf 3162411) (lf 8781505941087655018510) (lf 872488965)) (node (lf 58827026571307) (lf 136352529088632) (lf 1071961172301299768) (lf 58827026571307)) (node (lf 7181295691) (lf 1008900880973856812) (lf 7181295691) (lf 7181295691)) (node (lf 16443547813) (lf 1144037459111149664) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476770955) (lf 3473761) (lf 104464611000356) (lf 11476770955)) (node (lf 61027123585067) (lf 7527172381168909221904) (lf 61027123585067) (lf 61027123585067)) (node (lf 53331750412305) (lf 123151745187886) (lf 53331750412305) (lf 53331750412305)) (node (lf 1080994217999302828) (lf 122608297689144) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 936845489248256140) (lf 927848735823216664) (lf 129757942218856) (lf 936845489248256140)) (node (lf 93696104730989123407757334) (lf 900803493190074392) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 680007) (lf 927853678659469364) (lf 680007) (lf 680007)) (node (lf 112434528969722038816768052) (lf 639588116658765836) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10671579275) (lf 878304194132918326) (lf 6936777505910978658346) (lf 10671579275)) (node (lf 12819341489) (lf 1008893184392413214) (lf 12819341489) (lf 12819341489)) (node (lf 6510321749) (lf 9372026955618059157562) (lf 6510321749) (lf 6510321749)) (node (lf 8523735103) (lf 1062926485121597452) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 127553281785876) (lf 13221666949)) (node (lf 59926403964965) (lf 9371630615761105649680) (lf 9003056046445689634876) (lf 59926403964965)) (node (lf 100344237589254090412032012) (lf 7527109346167288709164) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13282160193960349040712) (lf 14966439950) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11611021453) (lf 3457393) (lf 11408965674) (lf 11611021453)) (node (lf 1450129) (lf 8855364976076177129488) (lf 1450129) (lf 1450129)) (node (lf 114912858316945) (lf 927851479636181038) (lf 114912858316945) (lf 114912858316945)) (node (lf 1144046262788374758) (lf 6936606350433440595976) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 46732801155093) (lf 1008913529518686238) (lf 6936768495413189017636) (lf 46732801155093)) (node (lf 94905178124558541550665770) (lf 837753101896597528) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1826967) (lf 1117015860944044084) (lf 1826967) (lf 1826967)) (node (lf 8523800691) (lf 91268860657676) (lf 8523800691) (lf 8523800691))) (node (node (lf 1302559) (lf 927848738104918074) (lf 8707709972986590625834) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 6863008537417445982238) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843423) (lf 9150539933640156676168) (lf 1843423) (lf 1843423)) (node (lf 8389599329) (lf 8707529813608332689422) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 13356032135) (lf 3424585) (lf 7231889370199221420052) (lf 13356032135)) (node (lf 130304007577771) (lf 8264916043329066860560) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898132676) (lf 7600977387255553949740) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175145161) (lf 1826872) (lf 16175145161) (lf 16175145161))) (node (node (lf 113810124972175) (lf 3441021) (lf 130853695766576) (lf 113810124972175)) (node (lf 1089973376418857106) (lf 1116971880747565072) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8855446076609906966728) (lf 1144027563506122798) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 7584161841) (lf 103363220307976) (lf 7584161841) (lf 7584161841))) (node (node (lf 3691175943) (lf 107213927448620) (lf 7231970443788607258660) (lf 3691175943)) (node (lf 9224227824150620029082) (lf 927825094444171288) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101272277) (lf 9371864823832450269238) (lf 15101272277) (lf 15101272277)) (node (lf 8121147449) (lf 7010501415318493364236) (lf 8121147449) (lf 8121147449))) (node (node (lf 417827) (lf 109964250021960) (lf 1062946276330897456) (lf 417827)) (node (lf 13490512007) (lf 9150503881753393463326) (lf 13490512007) (lf 13490512007)) (node (lf 1990885) (lf 954875279510765644) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 6493992582353198022670) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 936826793187803150) (lf 1597573)) (node (lf 11879620745) (lf 1144030866671910996) (lf 8560172053591711318066) (lf 11879620745)) (node (lf 128107132035269) (lf 1144001175227432990) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693637) (lf 8855446078252865290324) (lf 7315693637) (lf 7315693637))) (node (node (lf 13490004101) (lf 3408215) (lf 9002857866071852417044) (lf 13490004101)) (node (lf 26941189349391) (lf 1116971880478572560) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781650092566125297806) (lf 9150666019036560490540) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722466349) (lf 1004417077522071594) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10035389090457605750792) (lf 1080943082922598416) (lf 130854501072956) (lf 10035389090457605750792)) (node (lf 64325524299797) (lf 8855211858086892765208) (lf 64325524299797) (lf 64325524299797)) (node (lf 134704738771141) (lf 927843783054671924) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846332147) (lf 1062924286098341896) (lf 16846332147) (lf 16846332147))) (node (node (lf 972861642219094152) (lf 113262784528436) (lf 7674692302657953431590) (lf 972861642219094152)) (node (lf 69823216672799) (lf 7600833264370896437278) (lf 69823216672799) (lf 69823216672799)) (node (lf 104576584825608356753915930) (lf 8855364999165921312826) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114816747) (lf 8707655913298387664908) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1409392645) (lf 3522863) (lf 8707908115977032499214) (lf 1409392645)) (node (lf 837764100167843978) (lf 5829855753602429288464) (lf 1099008059235991608) (lf 837764100167843978)) (node (lf 13758980235) (lf 1144008871808237612) (lf 13758980235) (lf 13758980235)) (node (lf 7449927719) (lf 1144050653250683000) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624270987) (lf 3162467) (lf 129753378816036) (lf 13624270987)) (node (lf 61026049777679) (lf 8855337954478412857360) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388905489) (lf 139646432870446) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856700463) (lf 134155384815672) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3422724115) (lf 1144021517937393688) (lf 6494019616045590200356) (lf 3422724115)) (node (lf 1107989974220161174) (lf 1080947480969248792) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 974871) (lf 1117004865827602484) (lf 974871) (lf 974871)) (node (lf 136905641205973) (lf 81373255860236) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12684845205) (lf 954870335600754742) (lf 8707664936990316838954) (lf 12684845205)) (node (lf 12752224432) (lf 1144001175226794014) (lf 12752224432) (lf 12752224432)) (node (lf 8389369941) (lf 7600977402648716738632) (lf 8389369941) (lf 8389369941)) (node (lf 1148555360443678942) (lf 7674692288364302270476) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1543577607) (lf 3506491) (lf 6493992585651732906004) (lf 1543577607)) (node (lf 33538393350181) (lf 7526983229984559317008) (lf 8781713133058793504830) (lf 33538393350181)) (node (lf 130306155323595) (lf 8855274919476792344620) (lf 130306155323595) (lf 130306155323595)) (node (lf 136905372803303) (lf 1004392886789505044) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13758472325) (lf 3309941) (lf 114360618450986) (lf 13758472325)) (node (lf 1466419) (lf 8265096187314162008080) (lf 1466419) (lf 1466419)) (node (lf 123709085573265) (lf 109959484866606) (lf 123709085573265) (lf 123709085573265)) (node (lf 1144045712696983758) (lf 7010402333927667777544) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10182981059645284720644) (lf 107212987924510) (lf 7010564478907416199204) (lf 10182981059645284720644)) (node (lf 105016045559979) (lf 9150485864056349065240) (lf 105016045559979) (lf 105016045559979)) (node (lf 9076798002143725928598) (lf 131949717749812) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712130803) (lf 103363488743436) (lf 16712130803) (lf 16712130803))) (node (node (lf 10551960982613777399822) (lf 1080966176089964602) (lf 8707718980185845383210) (lf 10551960982613777399822)) (node (lf 125908377247941) (lf 8855274911780210950174) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843297) (lf 1080973870054113352) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 96766553096206) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40133315338247) (lf 3440973) (lf 6567833605142233874452) (lf 40133315338247)) (node (lf 103915460059277) (lf 9371720687753653223440) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854107422429315212) (lf 9371864818334892130348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742763) (lf 950352990869733412) (lf 7315742763) (lf 7315742763))) (node (node (lf 7600770206283894702214) (lf 3473791) (lf 104465550524466) (lf 7600770206283894702214)) (node (lf 31339638579221) (lf 711652307498156056) (lf 31339638579221) (lf 31339638579221)) (node (lf 8855446076609906933904) (lf 1144030862041055278) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507192107185) (lf 129751499767816) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12282175639) (lf 109964249595950) (lf 8781496945983028166692) (lf 12282175639)) (node (lf 33539064504365) (lf 8855446045267516456984) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101272265) (lf 9150593966940080570422) (lf 15101272265) (lf 15101272265)) (node (lf 66528306077753) (lf 8781388846397831544844) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1466531) (lf 954875284275494988) (lf 8781496952580097933360) (lf 1466531)) (node (lf 1646665) (lf 8265069173412979130398) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 1080976069077368908) (lf 1990887) (lf 1990887)) (node (lf 3440913) (lf 6272640660667535507470) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597575) (lf 3260709) (lf 7010609502809062080526) (lf 1597575)) (node (lf 96768164659336) (lf 123156242071648) (lf 9003056040948131495986) (lf 96768164659336)) (node (lf 8560262142083443769540) (lf 954857684640055340) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906709733) (lf 1117009264142909524) (lf 15906709733) (lf 15906709733))) (node (node (lf 13490135177) (lf 3359067) (lf 8707908119275567382548) (lf 13490135177)) (node (lf 61026184060967) (lf 8855256889685120040976) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535523156041) (lf 9372062976718496792620) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057873101) (lf 116010422566962) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 114908697059465) (lf 89619862355984) (lf 130854635290686) (lf 114908697059465)) (node (lf 93091568025198314593222676) (lf 83566373748760) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834406084) (lf 102262903357492) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9224480056519836713138) (lf 8560136001704948105224) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118757524668552) (lf 131952334995508) (lf 8781587019075087368230) (lf 118757524668552)) (node (lf 17114325179) (lf 9150359766565317345310) (lf 17114325179) (lf 17114325179)) (node (lf 1810587) (lf 954865383906115642) (lf 1810587) (lf 1810587)) (node (lf 1144052310303654074) (lf 7231925394598193938444) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 9463472261) (lf 3506485) (lf 91269397528596) (lf 9463472261)) (node (lf 1053944578863022218) (lf 7379382255796850196496) (lf 7674728343549600366652) (lf 1053944578863022218)) (node (lf 8634004080183119200394) (lf 7600878308063751618604) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911015) (lf 950349690724188172) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 3211625) (lf 96768163708966) (lf 1155085)) (node (lf 62125695688749) (lf 7600977371862391160848) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192777) (lf 1116992771199516718) (lf 62128917192777) (lf 62128917192777)) (node (lf 110620845065368920025317422) (lf 1071979319478042684) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013707411) (lf 89620801290270) (lf 7010528450110397169700) (lf 12013707411)) (node (lf 66524279136309) (lf 8855256894083166552088) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777863) (lf 1080977167783411764) (lf 1777863) (lf 1777863)) (node (lf 1117027414004498644) (lf 6567707499954620760076) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14832607381) (lf 1080971125167358006) (lf 882798990016839722) (lf 14832607381)) (node (lf 581699) (lf 918821190502875166) (lf 581699) (lf 581699)) (node (lf 1843421) (lf 9150503904843137646664) (lf 1843421) (lf 1843421)) (node (lf 9408965512754617893054) (lf 8707718963693170966540) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9597689991) (lf 3195205) (lf 7010501419716539875348) (lf 9597689991)) (node (lf 59927477755949) (lf 9150296708473952649232) (lf 8781713136357328388164) (lf 59927477755949)) (node (lf 130306155323589) (lf 7527172396562072010796) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257865) (lf 11006533668) (lf 15638257865) (lf 15638257865))) (node (node (lf 25840603766799) (lf 3408249) (lf 134151828045866) (lf 25840603766799)) (node (lf 32439150206995) (lf 9371900831738748370960) (lf 32439150206995) (lf 32439150206995)) (node (lf 114912724066449) (lf 1117004865827602478) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856913489) (lf 6272559592575707807752) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14295441557) (lf 927848737165393964) (lf 9002812838871671652388) (lf 14295441557)) (node (lf 138001394393267) (lf 7822338305145354944536) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120901717) (lf 139646433460276) (lf 8120901717) (lf 8120901717)) (node (lf 17114783987) (lf 129751768203276) (lf 17114783987) (lf 17114783987))) (node (node (lf 999886538786652302) (lf 102265521143866) (lf 9003074050948594499626) (lf 999886538786652302)) (node (lf 8412634141899923931268) (lf 7822320294045380313118) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709958095064) (lf 1144024264971616328) (lf 123709958095064) (lf 123709958095064)) (node (lf 3293443) (lf 104463134605326) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9739988966106397196292) (lf 3408207) (lf 8707655917696434176020) (lf 9739988966106397196292)) (node (lf 97318390243469) (lf 1008885487811018768) (lf 97318390243469) (lf 97318390243469)) (node (lf 61028331806735) (lf 9150512896649229615148) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726091) (lf 1004400584444756004) (lf 15906726091) (lf 15906726091))) (node (node (lf 927828394254614662) (lf 878288798419763216) (lf 12616958008) (lf 927828394254614662)) (node (lf 64325524299827) (lf 7822131139562495524888) (lf 64325524299827) (lf 64325524299827)) (node (lf 679955) (lf 1144037459110920238) (lf 679955) (lf 679955)) (node (lf 132507057856721) (lf 6936723444023752441864) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12282224791) (lf 123158389325870) (lf 9002947946860493013028) (lf 12282224791)) (node (lf 1548475) (lf 9150666008041444212760) (lf 1548475) (lf 1548475)) (node (lf 14564270233) (lf 1080963974449463350) (lf 14564270233) (lf 14564270233)) (node (lf 136905775554793) (lf 6494019602851450667020) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 56628540137479) (lf 112163273277516) (lf 9003074054247129382960) (lf 56628540137479)) (node (lf 57729796874309) (lf 8855392005370522796062) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925315) (lf 1144026463994871884) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 6936741461720796839950) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335443) (lf 3211559) (lf 8707709957593427836942) (lf 1335443)) (node (lf 127555161325704) (lf 131952335093872) (lf 1062952873400696888) (lf 127555161325704)) (node (lf 8560262142083443769480) (lf 94566321864748) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443613413) (lf 1080987064193646688) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885787659) (lf 3318163) (lf 96768029491236) (lf 2885787659)) (node (lf 34637770743847) (lf 7822257235954015617040) (lf 34637770743847) (lf 34637770743847)) (node (lf 53331750412361) (lf 109955995041838) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080994218402152620) (lf 1062972119552196658) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 114910844559501) (lf 774708756306296856) (lf 129755526299716) (lf 114910844559501)) (node (lf 34638441930791) (lf 1116976278525034520) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002017000365523092) (lf 1080973869248479284) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727597867061) (lf 8707908112678497615880) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1269907) (lf 10939760692) (lf 6936768498711723900970) (lf 1269907)) (node (lf 105015911309471) (lf 819741997224280094) (lf 105015911309471) (lf 105015911309471)) (node (lf 1663131) (lf 1008908579434659898) (lf 1663131) (lf 1663131)) (node (lf 8389500989) (lf 846753699786588172) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 9932570644) (lf 10000375941)) (node (lf 26941055131661) (lf 8264825971336519286800) (lf 8707800054874742849596) (lf 26941055131661)) (node (lf 44535388872717) (lf 9150404810258172526636) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500755017) (lf 950363984375562252) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9731940491) (lf 3309933) (lf 130853024677926) (lf 9731940491)) (node (lf 11879686289) (lf 918813497142902800) (lf 11879686289) (lf 11879686289)) (node (lf 101553901350691461298487368) (lf 1080966172666970158) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 140203907735759) (lf 5460866824533992112136) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1220629) (lf 900827138461597726) (lf 8781415881189735350308) (lf 1220629)) (node (lf 1405189058262908980) (lf 7527109335172172431384) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 2023635) (lf 1117009263874179124) (lf 2023635) (lf 2023635)) (node (lf 8121147507) (lf 8559955859918876213260) (lf 8121147507) (lf 8121147507))) (node (node (lf 120958896783508) (lf 107214598537270) (lf 7010609518202224869418) (lf 120958896783508)) (node (lf 1613893) (lf 1080950779504132126) (lf 1613893) (lf 1613893)) (node (lf 794719) (lf 9150512912042392404040) (lf 794719) (lf 794719)) (node (lf 8523817073) (lf 8707800028486463782924) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 10134610055) (lf 3342661) (lf 6494019607249497178132) (lf 10134610055)) (node (lf 59926403915789) (lf 7379472327789397770256) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 8855337969871575646252) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712016101) (lf 14161362986) (lf 16712016101) (lf 16712016101))) (node (node (lf 87420906365067) (lf 3219847) (lf 107763951239216) (lf 87420906365067)) (node (lf 92487031319405306755432466) (lf 9371954874934276915216) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 132506252353737) (lf 1008919572671741998) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695729) (lf 91268592222216) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1237015) (lf 1080971124496269356) (lf 1062939679261130788) (lf 1237015)) (node (lf 105015911211163) (lf 9371864807339775852568) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288921) (lf 8855337975369133785142) (lf 6510288921) (lf 6510288921)) (node (lf 9372063017957968363702) (lf 6493992581253686394892) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 8191210140077751713934) (lf 927851487487967304) (lf 8707664940288851722288) (lf 8191210140077751713934)) (node (lf 5302198343) (lf 9371846796239801221150) (lf 5302198343) (lf 5302198343)) (node (lf 942183) (lf 927853681746493516) (lf 942183) (lf 942183)) (node (lf 3547567) (lf 130851414065166) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205143287027277828) (lf 3244369) (lf 7674647256766074994708) (lf 9740205143287027277828)) (node (lf 130304812884133) (lf 1143993478645399568) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644900102929432590) (lf 8855392013067104190508) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 1004406082002976804) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361898509) (lf 878301992559493136) (lf 15838576696) (lf 44531361898509)) (node (lf 33538930286629) (lf 774702701878804504) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728659) (lf 136347764326446) (lf 1728659) (lf 1728659)) (node (lf 1085498367919587536) (lf 8560054936911655288840) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 31337759285257) (lf 10939760686) (lf 765703199876530214) (lf 31337759285257)) (node (lf 34638576148527) (lf 9372062965723380514840) (lf 34638576148527) (lf 34638576148527)) (node (lf 761931) (lf 1144014369366966326) (lf 761931) (lf 761931)) (node (lf 1121531563521933528) (lf 7010528436916257636364) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12282290311) (lf 1080977173353726030) (lf 1062947375842525234) (lf 12282290311)) (node (lf 57729796874249) (lf 9150593953745941037086) (lf 57729796874249) (lf 57729796874249)) (node (lf 1597603) (lf 9371900865823608832078) (lf 1597603) (lf 1597603)) (node (lf 3375385) (lf 6567833601843698991118) (lf 3375385) (lf 3375385)))))))
set_option maxRecDepth 524288 in
private def p30685 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x62c29281808e2f1de438b9306a5f313e497c48c79192231a9c3c53b0a9a1df29c2c5cb0ea21ec2417c853105d20b6464882c865b10ac2d1432b86561534196538382ae05bc2b68190873f17341cf53738b8e4dca9c0c48701e54dfe93f81bc811302240408022a6fb0b341d952bf89f24afa9bdc32526f30d2441e884991ca21229bbc4f30782141a41dc8eb10754dd62db85cd26e715cc2eb53238b764c8a446c8eb111a14c29b8c7570eb218029b7c5cb26620e742a687b0a57b13e495e536d8b8e137c2b785d2a6d704fc0df536991de21ee464887aa6cf01d40c452658e8a0cdc932536589ca17629b1c39d0b9a1e449a987b0a4cf17341d19266a6c30ddc1d4535f833a4cb29aec0a5004512462688490a6b71d543be53598b6a13642e9535780ea060a9a8c5cd26a14d562ad84b90ba14d4e2a2854d26a30e5493352e789f24b9a409c853102517562da84db0ba9045e08b8194a69f2034192883f91b220fa9a6c18526972294401c8d910054d263a9874f0c014d1e0a98022a68b1afc24553438b960e740ec85a10f614cbe2df819b0ba222844758161070a4cba998c5cb073a4982404d33110114d063c7878d0c011c5e27e878d0e2d1fee27c87faa67f172c3c883a30f6d146e27c85b90a354cf627c851aa67703242de84c7085611a228bc4f90a2d22a645588a885c304dc1705339a4da0612983c659260d20062d384f302c2157c2e28800a66f1ae435e8600a66b15e40c85333866a0c92998c8eb11414cbe40481cca65b17341cc817703b14cae2bc9304a52305d49485329834e037c0eb53138ab213cc98953278eaa4c962ba86630f014c8e0ab81bea64306241808182873f0e7c0bb9266a5eb0e8497a531f83361e242e2816505a20e041a4884911ca202c0e6528b82aa054401148e38b8e16dc945488391ca238a400c50b1106239440588011146072c0c181030ba14c761688314a637101c98cc883262f2394432531585a20d22442c8d911094c4e28581852623220c4728800a61f1e443a8930d8b960e5c3d8530b82d60642984c6310f5d4c1e3a885cb0c9e18043c786b90f5d4c160b78190a6070364087530189f21cbc9408600902322ac40852ff82de1d6c19752fd8ad61df297dc5690b76146297cc5b907961462958c0a725614bde33f86c6a5eb1e443ad87b084df07b4053826f04694bce11c869e84e719e4053827304694bc630f86a4a5df02c42d144718c6e19fc2388202a5db19e411852eb814e08ba974c1ef05c14b9e2d9851aa5cb1d542ba86690efd4b8e0568232a5c307bc38882e490bb227c42e52df8bce17d435252dd88aa11942d1528388a6168a1f3c3e7004523461da8505078d1f7602392828f071f74468477b8ef614e43c152db8ce61a7a96cc7a50d691fa646f87e8a5af187496452d58bea1b1a3e6c7cd00094b4e03082330bda080a3e8c7d100094b46311869ea56719e411948d383aa03b245ec8d31179232e46588df116d497696786a4919f0ed43098505079120c60f4925c900f237441847df8fbe201a3ecc59d08d91ca6394814d0fb2233a1edc3b907b523361da83c90e521f5642d87cf918623320a5c12f0e16079c42a885b0f9e1f5441887f9119a0b743938339029520860f492b28d4f07a4353481d91ba20723e9c7d310414b3e33a86770b451d760db85a28403180401182010c02008c3ae8179066507d60f486270e2207d400582e4a59b07a400481f4a5970af4964c1e903e94abe0f492aea58f0ee4024862907ad4b162fa869ea5870ee4024862907b11fee2b5851c8fb31f643fd482791ba209a238c011046511ae238859308d54b0693f81c2a57f15a495ec5bb0a354aee4698858a5731c4417352b78d0602cc11a52b5826e1c441a982e6a567189c38882e7001607d2958c67f04654abe1a686a785c20b8c00585e703e91a8e35185e50d4d4ab60f28055054207ea953c7ed254723ac40440f5980a2b8406b8cf881e703cc00880f49b5f1c4439b4aa995524a9c95184ad092e2b1a554cdaf25462abc24d8aa89b5f36bc6da849d1b7936be25a84a91b5d4aae0f7819f03460b9a954ca8f15a61c8c57352a7897612bc2518ddca54b2a3c59880751a414a8e55b8abb09422a9a94fc76b253d4a86028862d03f54a7e36d87991c514a7629a853303424a6e05985a2815f14d429980ab015e168a94cc0ad0cf208da94bc6730d9d4a5616280c7024d21a64648868a527171c2b784e10ba94a460719278a51f171c27c85670a9d4a362e3928b8ae2175a93cc19d03ad39062e492789c7f38fc720854e8f5b1eb436552898d0208ca943c36b250b1e543c986008843069c011441b884214dc20d52838772145431283daa50319f433d85a2a4ff067c0d080228c9b15dc0ca464b91ca220a2eec64d0bba192a93ec1a70169111e2128446a4f717241f2842b0982123293cc3e5092149de3c887b2a4eb171c26985b50ba549ce2158466a4e31e4438a82e68d9b19fc11b46cb8d9a17b4365526f831249b640488eb0ffd49ae2bc8194832f08bc11981a30d021a0c2d1418d832e14ec0c6436586b202c411a436386ca16841b152698c5619c435b526783520762932c2d10649498e04b841c8afb26744cd86008a4313cc290857d0a1549860ce81d8814b029405485a2a4bf17e42f2925d808a07d292dc13705c9) (ReplayFast.packedGroup 6 0x2140b68192a8c3024c0c6545f8a7215340c7545d80860f52a2dc54d0321516631283d8a8af03640e752ed87be4bb2a2ac75128a715e4a28c6650f01513e2de80c9267610aca26c3d90c4211b2a25c061040551263b790fea88f16f493f81bea81b0f7ca065273898a49caa22c8090ba1510e048818ca88305ac45e9291251550fe3a887aea87b197c30041938af2064aa1dc62907b550e62a68194a86f21ec45354358a16192c45185d0a86714b423d54318702066c9e853bf82da4efaa17c58b039523762b388dca85b16d4946542b8cca1dea98dc3c10b5a4c6c284542987124e62a13c163066a061aa12c04307ad508e0b080d90306508640193fa81d703ac93c541f8146034aa0ec5b70381506e325850aa83315340ec53dd89be4f72a0bc3df01b24fec4338404a65f051c9979412a82b15bc2eb54138b5e051c391850aa8231674237540f82c2503606c88baa8170e8ca04c7910f61501e3d887af06fa1aa40e8847d280b21ec4075403828e4c4a988c46700860f620c0d3110301500605280d2a7ff1e5497153fd8072026298cd3190a0d4fd606193f4a7f7203443c88baa7f314b420153f7806e034c0088098a7eb10bc23453f387be11ea44ac645112a22da9f8c03d07a94fbe30f869ea7db10b42d148f191e220440e85347859603240958083011610ac2de80c9267649fc2368127037a1a64070934707b1132e04a85750cd2132a23cd36908f14fae1e0850927d311149f3c871110d4e762d683c1273a14229f2c0c503894c5e200931708894dfe2db937ea7c716dc2eb53e182e2008a975c5750cd24bac20e53df8782447a9eec56f0bb54f6e31283d6a7b31c6434387a28e7710ac24547358e76179c39a53d78ae2176a9eac5b70bb14f4e2c5847aa76705c409e53a3911a22023ebc7d7112d4d563ad87b0a68b186c1eb532fa622060a980c0490c524b22976c42508f14bae2a4877ea5a715243c048eb8d5611e2472c6690835237e30d83d291bb16cc2eb48d9807200f428c48cd80ba153a464c3cf0a2d231624d868b1187111423c887510d523063969300917717049d948b38c2623320a5c2f10295065e0f681969163157c99748af861e4e8a455c4c9268912462e48490913f16fc9aa489d83da4b4a429c26525d511c60f692ec85bb07b423841cf8b8a073a0f3c1e705b90b7e0f382de83f7078c0fd41f983c607e2115c1e504550f161da83c4878f0ed41e343c9876a0f22286c4f30a1911ee2e0847a8a1713cc285450789e6141a0e9c5c503a5072e2e281ca83a317140e847a98b861ea2240c5c1090111fe2e0847e88f3170423c447d8b8211f20f9c1e103e520e64298838912722ac449489591be22523e8c8df0fa1215e46f8856902b237c40a4871919221c23f8c8c90fe11fd646c87f4906b236441a488f91ca223a436c8e510d920ce4728832912323ac448413191d604c2423c8eb108d20ae475882a90a32144462489b90a222ea42fc85110bd0f8e44f83e28fcb227c3f24845918621123fcc8c30ff1178646e85e08f9b23743e6489991ba23022f0c8af0bc1225e45985e0912b22c42f0458f913a163a449c89b0b1d224644b858e911f22642c74531912614c2430c8950a611fd644885308fb7223c29843e390c20f8a098c7f5026100163ed800483fb078c0fe53d182ca07362e281cca79f157c2e8c5bf0ba14f361ae93cb846217d411793c980320b9a9e3c19d278b05ac0ec53098b964c222eac5c70ba94f0e2bc939685c307bc17052fb89f24bea467c033119d4b8e0f692e2a56307b495852918b9a4a4293cc5cd24f14a660f692989b5f189c6d752b983de4ae2944c1ed251149de2e59276a4e307bc93846cd83da1b321e9c3b907a50f661dc83d886cb07b41b2413d89fe04f2101c1eb040508be0f6822e8bb3171c2ec45d78b8e175a2e9c5c70ba5147e27c851e8a3313e428c451d89f2147221bc3bd086d0f561dc83d487af0ee41eb448d8b9212322edc5c70bb50fb61dd83ec846f07b411b423183da08c211ac1ed046908ce0f68232891f1724247448b8b92122a249c5c909251ede2e587b68f5f172c3d747b38b961eca173c1ef05cd0ba60f782e885cb07bc17242e383de0b8a92dc1ef24b54f060b7926a83bb17340ee52618b9a49820ebc5cd03ad07662e681d883b717340ed47b18b961ec23dac5cb0f6909ce0f68272a56f07b495b52758ade49d29dfc023251605a40c753bd8b6e4d962e39364a77700f423453b9819207020efc5cd03bd4ede34590fea76b16f406481bca767072c2c5847a89970f94265841ea763004c0ae5395a72a100a9d7c42b08d94eb63318778a757058c19353098eb24c229c9c14727254ea62dd80c502b606f29d3c5bb037e07040ad8153274b02fc01153a386120c448ac440780d6101a994c849101522f62e6932890b322f442c487391d222ac43953a1911223a29acc5c726b14e7e1ef844708064c5e98b886ca73b4c6420040e381be038c011526782d6499a9cdc5b50986119a9ccc5c502c20732433c8d910cd4e5e3aa8780a72b21d4431450989e614229c9c72126254e461ef8404a71f21d43f6538d8ea21df29c5c3c108011f5e002889f0fad06160b08184a5eb172c97a534587ca4d129c4c54b031d4ace4348804911322ac44447f390a61fca43ac8eb10e9062e0f692b28303)) (q (ReplayFast.packedGroup 6 0x420c8ab830920a1420e18383052105485e901907b062245328fed583242e1db48fe55838ee21dac9015581ab023d8411d8f88ab03091411f9142aaff3de48cd825122614ffe41e884906890d9e31b944a86c706a41b3836327fe076aabec7c7134155ee1ce9566aaf311f4abbc57f0ba116162c287f4aaeb22e43235573808a012428c55718be217dc364556f8446471aab6c5bb0a2d19462628650aad716ac2d48d30984b55ac346868b184955ae698868f185955a62dd94feaacf35543de8d52aacb07bc0f683631311558e407887b101a171406c83df0fea161423d556183460702aafc61f0e6555763e28d44aab70b8c38a87130f614bee17292faaab31ccc3128518aaaf16542cb8368aaab1ee46a55553873a55146a555518a9605d4246843300454be62b492f8aa9f0a3c14e90d4aa9b0a5485f554b8f8a3522aa4c39d075d11e61c68478aa8f00fc0218518a7cb16ec0ad93e488f31ac41ef842508f21ea29d3c19d0381038ea9980e2884349fc9d340e381c61082aa2c7b91a911086a9981dd03b605d42105543a6e21ed2140c5bb24c254cc0ce853b02ea076c0de85190146010c01140838342067c0458083004507160208280837706ec2cb81c4aa830e2c814465b814603c2328c6bf08561c1424586510cb61524a4e530d8f224c32437c3c107be169c437553f8cce1c12a9ec1a903b503961f580e5091954ee3e087c7170154e62fa8736a9f30254a7c531f86e24c7aa9bd32906914e9606293a4aa6b138c09553b3834a4eca9bcc19b06e21e249bc484187020594932819b108220440e9553382e2498298ec19d037d20de2858837263954c63e18b76aa5f094412f9076aa5b1f9445c552b890e13b2a94c42508f9549e3e087cb16f554965ba87bf16dd5426932950928614c4e0a39312aa47133435f848b0b3a1eca9f0c17527c123ae256842507be23aaa88c5b52a214de6168838126f249925a5c5570ac22d2aa90d4190bae547e29c853b268554766e8951b8f72373aa8cd51b2a3150662cb8595073a5064a8b551b8f721efc571551995d61f145725517873a1ec2437c44728f221bca8ac8670ed61002a6ac5b529a9544e2b784e10bb5544626d85d8aa1f01ac20c526582ca4992a86c7c5169952f60a394bcaa17067c21b85a2aa132044420550781ba5416a5f81d2aa07067c0df550180ea0dbc77354ff83460ddc0df547b8b5a0f04a3d54fd828e412a932c38124c94c4e2d79312a673059499c93d0a8470f7ca1154fb8a1620dc18a54d3906e534a8d4c37f044646a2a7cc66709c6106aa7bd4f71b5a1f046cf54f78f721f1c6d053b1a76253e4a7b919f04b63ddaa7cc23b04a2093c7be54f7848609147c653b1a762451c7af8249225d4ec69d88f5d04aa44d2a55c23b04a6093c8e353eb8486091c8f653b1847e08f47b24d5b800e4ec2660c04517a7189c9644bc797422f4c1c88387178d2f4e5cf838919612e8646d8383071e2e825e7cbcf1ab635f41c38cb6979f236c66083811755236e1c5837f071a2f4a46bcbd30f7e2f3a3bacca91a26088c61443f5801200640ae43f389e60fcc440888b0c9622343ef88d7030e0fd43ba48d582c24ce49cc4521808e0f6a286c5ad084a4e7436d93ea87e713cc290850d07e6061c3ff87df111a236ca5543f387e60ff444688d50ee9508e03a9422882b16b4285440b882a102c2a754f58b4e142a98ec36f26394f9e2d6844b27ce142aa79cd4b1a8a1efc6a354f18ed61772a6cd4dd21da0bde17b94d88503188c14092c8a9df17342e583a4a9db058c93254dda222537487a450987821422a75c721152153a615e9288a9cf1c4c92d54e58e22496aa71c55928261a4ca70c88529bf239c3d154bd8b5e52f2a6ec2f32165536618690a0a1db536487654db899a1762a6cc2fb21490a2615e8288a9af00fc0ae4837911220daa6ac4d90bb1534e1b8931ca9a31c8438f8b6c9e433c8476481071f9d4bee0d19488879b0f340ad92faa99f2024a5254cd86722e1aa65c5750cc6105aa5ec1630e4652f2a64c0090131531e2b8935aa98b15549f5489d815a2272a61c2b9021d530633f8232a5a319e4968549ba8fe526aa5fd40508fd52f619a9312a9770e1461053219016203442488030313060c990818929730bbc1a454b7814e08caa5ac4950e0d52ce00c800b01a552c61de85a2a95f52bca5854a9a9522c4aa58cc8b191a1ee464454afa95e32643e08c94a95f1f1c3de8c96a95b2c3458987c7162152ae1f88774a9531ef458a54a7893e22c2a52c5a70ba1528e35f848aa91b15d4a4654a18c624d02a4fc7b10f6a4e343c0878f0f1a18c430c8600a93b4d043d7549b99161f14644547f8f9651faa4cc19b292f0e140e7541b828e506aa4ac623292701049645491a54650a2a47c61f0ce61802a46c751290d225e44b885d0789522e3ad86c329014b0600492c0a9131e441b352c18b7a030c960542f81b250bc23e54878cd21e02a42c0d90395520e2de85a2a9030e6c9a087b0a853066ca14547f8f923252360c6c30d821802a3ec037283d4fce06c93f2a8f7141c9f3844ca8f316b422393e70a0d51de1e08f50a8eb1e244485433a866072aa39c5ef0e6551c631283d2a8df10bc237546da4fe008ca35c0c3037951a638787328f6f1e443db546782de0652a32c3e50915518e0b6818e8327) (ReplayFast.packedGroup 6 0x2874391961d059a58f44f286a513ea45f434984ab28f609448fb486f84720ee42fb85e90e421f1c3e08a23145a5874166960b13ce280cb1e86a513ee45f41e0886f04a247d2b1ec3b9077a16f406484dd08d158ee5068a0b0f8e281ab1cc5530aae155450a841913c915f64d085f70bf617c42f495f1132a1f1c2be95a70f7a2692b1bd6372c330decb0c5637abe2256c4b387c70f7a258cad38968ac6b02dc0dd556d8ad655b24aac9550d161a4c4af495593e61a344aa56278b7a589aa44c37703460e5ca4455a98b7656a29cdc3b9077a4e6ab19c5670b66145a20cc3b9077615bc270809508313eee1e086931f7558c64ab89690d56257ab17c5b50bad58b63a895c2ac571ccc28b56298f2e168ab13c3b9077a03242375625a2ae422c176905cac471b1c24956218d6225e2b0fc6af0d562612b0ec4e32c1910761dc83bb0aee1072b0dc2c90cca0872b0cc2c10765585e16483b2ac2b07c4ac9825d2b490d7e1af85a2ac270b2490b82ed2c23583c8dd82532339583e11d824723cd498e2bb83b90776199c93155ff8eb657faa2bc38928ad27764ee84990956277a4eec9eb093e2772ad4c56d2b5158361dc83bb012615dc20c560b89a24d327dccfbd0ed63ee2a65cf8b1f4e09047bd534d877a0eeca51507b87720eeca6542f385e61f0c3e486012bfa0ee401094cf145a4d34998941926de4d7c29d816b29fe268493889bf0a3224b44ec82d1066a28340a3907aa69b0ee40108a270ea24c3c173934d2c1315acb03c5bb0a314d364a789a1141a1ce42a985a70efa15e42ba892d13ce051c0b084b7286a529481e82f1269958162b58518a99f1f0c3e494ceac0715e427d83bb0eaa57fe0b7854ea99f18040078021144e28b4a67873902ba569e2bc938ca99f1804010930f05ce1d442b58157299e0e6c3c083b104160caaa67c92d261e27644d089bf05a24b2e19a90eaa40305ac99a51a7a99e07327e8c0d91fa145862ba948685e718041798994a2ab1a7c1b9868d238d0bceaff86012bfa28540078021003a005c90089cd05ce0bcc1d3915513660b4415e95e72b4e256a8aac32b0eaa0cbc29d820b0f010bce01082e7001e4b2c36883ad234e26cc1cd89770d8e286c35691552c0645841799220ac070bb4175916ea34f27340078021003a005c16882bd2bce256c1b791a7044625da900d30f2c0545568aa920105fe481aaffc601076657fc1d8560394361eec50c55ff86fa0db4afe8a150042007400b897714321eec50d839d261e0e6c4a389cd046e0ba44d9820302ca57fc1688994ac030adc8d055ff94321e240cd86d1077a0eec1a4884f1022074c06a80d701ba24344fe848d098e1a744f8868b23be46bc1459186abfb1f2c3e28a18abf727e44f483c1141d03860708433091957e626785d8abef16cc28c43478a2a0f621a2c3470b1a0d12a1ec655287957d6318867b0c0157ce2b88751293d57c62db9372ab9b573460a80d714c5573606e80d914b5357605694c097971efc6484bc7800e004406948db8b9617345e395cd1796236c1c28d5cabdf1efc67855ed8f9233f273fc97f1302180266fc0d919bd2f2e2e585cd2b9a236c5e38bca9c8b036c5f94e3d9cfe38f471c825d1c8957ae70e8e292bd31ef471552a183c64a82af3c1ed046a17dc0114eb99d723972af2c0a7045d3ae6732823b1cc138fe72e8e6b04a639922a1c5430a8a151c29a8eb91c7d578e74a82591d5557860cd93989cff39fc12f825b1d6539fe73f82611d0d3ae612f8eb8abbf28b43e08a18abbb036472355db8f8233faaecc5c90b9a29e45d495d781b23382aeac7bb19e157362e585cd178e2ebcae68cbaaba7013403c55d180a207f2ae7c05701ed572e02a82af2b9557361c08cc4ab9718bc0fd4bc78b9617345e355c98f82387aa52c5532949571e32395c591362092ae1c5790f0145c6180830522e1019e03380610919570633c826725c556fe33986370dda121c36455bd818e06eaaddc5730ba9421e1ef849f08f50ca62a687af0f6218dc1948202a0b34164843915b05f247eaadcc1d5076141fe18282ef2285416682c907f060a454282cc2ed05de4162adbd5b7060a0bbc8a955b7a2be0be48ff44138826186c01e83d8a8f71554a3d55b58c2e187c3bc55b3826a02ac01148098a4614b42e88809039956c60bb839903b956be2de80d1038556b60ab85bb0ada146499e8625275206f49da80bf07ae024c9df818eab5700f430d841307ad56a60ab8518ab4f26cc4e691a912ed0ebe16683ae90df12ac4375593ab4e564c7be82471ec9564e1269592ab4f3ecc8b68245238d5696ad2824904b644f2ad2cf8304863db2ad1c115023e1232ad0c015002e4dc2acfc6db0c0a1a52aced59b2b3a278c25889dcab3b12dc25589f2ab37284c4f084a113f950d62a99434ab331dc47cf55978fe622b2a67c553299d56567a482431e89564e12f9134ab2319fc137558f87020dfc5ce48398476090411f914d23fe07147c94317911620e418b517da28245f4120914aab1b3dc48be82592295562e65382231a21562633f8230ab0f02340428022ab0b091c82453ff9a8e36741688d6ea4cb066c932838127fd560eac19585048e09147cd5585a2a609347b05583a35e44c412f8f78a42f485cac191df0476454aac1c241048e450a90bd1af2336094c8985157a42e))) (q (q (ReplayFast.packedGroup 6 0xf04b7d92ecae2f536c35f9715899a164c2ca848b2e2715243d752ed892e4bb2b88c3cb2b515c261bc9708ae1f356c9fe5463ab5a15b40ab95a90342067c1e880230112518a29ec53d0b45032e065846aae1b0374814564b882611aa39dc5b50986592c39d570b879e58cab84c0d103813f5e06e8fd6ae0f13942ed57038e4234eab7dd6fb2e055c161e097038aae16b4283413d827a008a135c26b2d391ede11c940087431d6c1d087b6ab7b18841e947eb86f256f23e9c7d30fd54e761ef939ca71712b49c557018d0610da91bd23708863eba98bc3df262d4fce257842527e55bfe2db9662ade31c7c38e8ca4a5cf159c973566dade259b46a743e787760f9ab7ec4af0221350e38f8d42adef1fb408753d187be50829a7c5c5084a036424e92530396149c447c88f10154a6e94d8196a6731654b7b42f582c24ce49e882f5269d5b2e42e83c6a80b126c06e94048d9b1b34b6581a10b455bee43d8886ad2f1afcb4b56f98bd617f439956f78b42070aa39c5e328e50c2e911830b22c55bd69ed968b0a315bce2f485fb0e655bc6b3687211c255bbe10183e90c6e124a3afc5f10bf61d7cb2d56298bf617dc1de9628addb17a42f8866a88670ef4219928a9a871c746a156238be20eec2fb83bd2c455bae00380d2add3028ca9ac05701d9024e0499534adcf055cad4818d012e00f4b2c56e5857a0ecab71c04928755b861ea945d008e06eab6fc3d507a64b1c01e861b043d5b7637687aeadb70cec19c8d0aadb30114b5056d784461a3cb0056d5814603b2b69c5e50bce1e5ab68c13705cd5b3e2f1875ead9b15940b08186ad9702cc11b56c9a56e168a2bfc679046911361bd86a2889311242bf844cad8f14e429d8330ace70e5cb3985d6a68b103c9a256c58c5220c2b61c04502b95b0616183b2ad7f14e429d832ead1714ec29c83312ca65a2ab5ec70f0f2d5aee2f285f50e654d561cd9354ad735adc87f56778e8a59dab5bd04902fe3bbab5ac32b066605cc17356b384ca5a72b58c16129095abe1769080ad5b1d6c3da56ab84fa1a8ab54c5350b455a9e3889670ad4b187c310851e9277171449d56a38b92168ab50c62325915a7e1bb8397075d5a7605380d2ad370b341d85699ad320e241c88cbcad3336841c28cf6ad2f134424756958b7659ae95f966aad2716ec2d156918b764af6aac92bcad1f0dc4653568d8e3a51eab45c1ff004555d63149492876f0edcaba5689872e49dab43c37b2b795a161c295e0ad0753445995681828e1c8420a567f908e0d2ab3ec0d7056a0432b3dc6930176112ab3cc397075559de3a08d788267067493081db014604cab3ac9b5136e008ab39c539281114863108520ace3189c399566f891e124c1f284f0acdb1c7438f8d3cacd74b1c28f566989562abab27c56d2c9d599e111834aaccb599419c833b1a1159965978337166d598e0d180c706f20702a02c6af2a514966003800901d9494e21280d90396501423d5095a4b242542829252a72716b49c9415b82a6056c01156618d1e1a4c6d254d7837e535c0e0565fa29213dc8d0565da03e3fb41218ffcacb70eec27d854eaa17006427f950aacb356a42b693db2c9d4efe29d93bea2fb45f4b2c82530476475ab2cd1f7048e468a18bc317082904f60b4813ca8b714e4a2d56578b2a16840de56559e823cc41298f34aca707bc0f58330a99f05bca678194a71314dc9c453198aee56a40ab8411031d2b1625a84b109362b1203fc4f30b5a223a03ed3190801000603e800100fd51d62568641263524ee0cd9474927324e449d8022aca325344a78022810f05b4043818eac9f055c95e55398bca54e2b26c75b0eae0b92b25c5370ba559260a3939cac8f133c2e985370a761234a1ac59f03ad14262d68508826705d40998022a6271c8c989526585a249929f5c0ad045d4cbe2ac932ea637155498d539d8aaa4e728b8c5a72869420e184917097430bb484144f784764faa1f1c7a5174104c627b8130876f0edc1f1563f8b9658faafcc5b72bf10d1e3128346865301941944b4b8aca2d2a9fac5bd27e9504e2ac94129157172c455485383da214ab22c26708e14ad60f792b4ac87051c2af85a70a1622049519398abef05ac9a844098ace57da1f6c7590eae4d0499b87b280bb017420483ec9187109446148c5884a16c446256418352075aa61c075298558ae1dc85fb0bd216ecb155087884a421ab1fc4fb077615e43a8854eac7317dc2fd85ff0be217a417987c1144958de2af8559140d4ee62de93b88afb0ee4ad485fb0bd21ce4a2182c70afa584e1bb83b2a99f14e41984ebd92aa259c4fb868f144521be43789910e3a2682437c7210e3e28322bec3b92b52003c1de85f70bf613ec010801d0bd20b9cb1b8239046a4b242be886f11c615e4ad3879723ea1a94a6783752c2658e4b1d85a312aa3a7c74382fb1d7958ee0db81b52b2558e60d781ad2b25584e1de84fb059a0ecc3be81af036e15142d154cf8af21d8409f85f70bf617fc2f885e9141a28642a989f7299e1dec3be8a230c7a198c2a689e7032a12ac035931aa3eb17dc2f496272c7a1a7a437c57d0bee0074b1b8239046a17ec01082e70bd2003c11c92c9077256a42fb85fb0bfe17c4af882f32c7621bc50c8a130e460b34b1e86a52c2645f2437c3b92b5257c4b1d9639047217dc2f4886f144e) (ReplayFast.packedGroup 6 0x55cab4405380a601eac06c01d001e034ac05c01b001a034ac04c6252849601e2ba857109e110c62188492b00b004c00c80f0b0071f2460558018f8e26f2bffc9cd1366285450c899526f2251abfec7c713015fee3e28d9aaff35fd46b857f7994e4de467a57f58f8e1f146b657f3ab2e043202dc21f0432016c10157f1903a201cae885df03cd5fbe3e387b90f8a3882bf6d0f9218e0d0c87557eb82d61d449a157e9ac7e2672bf3c1950322015c01c95b2aaa74f1c1ce97e32aa55f96a2180911062085abf1c7c10f8e355abf0c71105c55f7e0cd81650702074ab90c0c92e4149f69dc80c90b7613e42e6819d25224e9c9da815b06f6037c217927d2f8a168abeec04d004e03ec03c57db8c0a18b41ff86dd0c8d465e30492a1078a215c40f429ba14a08ec864429385260a6c8cb57d9aa425edc61057af98325ebc60e57d78d0208d28f8c18d032a05542a0854702da47c26dec4a71b7955662e6819d2961146e2b685b92ab2146abeac5a1033e4d72be9c39b0eb615aca4f57d1833a4e9ca0f81d6aa8b1f04aa243eb8916123c1f580ecaf9f15e43be57cd8e72581439957cb80aa0a540fd5053a0a60bf48b157c9833a076abe3d0b3206a141485457c58d0208c2be1c4f909fa1ce2a61c4bb29855d7625c975cac8f039cb2385930b2e12342c6c54b03ad14be2c381d28a5b07440e7852d0a5e162c2c6848126d21ea2babc4a72f32148c411c8a12ead1f463c887ae81730ed440f882310ae1f443f283c5017201e2be0c00b00120d4c13482350bea0b9abdfc0270c0a110cbdec3fd07895eee842908b061a414a9e0d3c1042a4f0abdcc6a92df55ede3dc8c1eaf6b13949eb46838d0608cabd9c7c518355ec6ad3962d0f621ed438886192be95ebe3e38c1ea4e349c43d8565382de1d54b29465d882611ba329c65d0ca64d02babc1d1039e1494bab5763a7861df430c97a8aaf321d495197628a47203cabc887b0a4611faa17c0d9254621d49e9837d0f6a1aa4a1757ad802a006c0765563a87a1e02158c0d705612326397856b119153d61798a1ca68f154ca7a45098aaa1422043c577010d0fce2b183f2898f131c9a3450d894214329f2c4a32ac511e63a5847888434f94210555182e25542a06c4a3281952063ad9480a73f125c9cf56398b9e58e26dec4bd097236f2b9fd73f08d15e7e03a8188aa1f3844a098d4ca9731f2467f54578f92368a404c389033603642539457101255da9fac669272d4be62b5872d0e9e1df21f3c55b2f3d060e1b794b882a70f2c1e692f90ad24fd409f815307ce543c0c1452b8a561ea2bcfc4b901b25e7abd5c75528a11a162168684af531c4439c52d38a6e4b4abd3c7231b295e9606c80d719c55e8e31b92f6af431e44a1f579f87be55dabcec69b08dd5e6e3aa94528eff104c01e83d90c4a1dfabccc4a727a55e5e0d183792b5d5d6606e9758aef75dec5c0579585e62892bc9c14722e15e4625c80751dd522ee25380d90ab6227c1ef88a12aee21d445d578f89fe0572bc6c6270e715e2e3a98780af130084007815caf0f187441857858ca61e02bbbc5152eed5e0e30f8738879f2f4c1e792c8af030ef41dc846eaeff2b843e48ae6aefb5df46ab87c91aa15df63e187bd1a9d5dee3e187bd16f15de65bf87bd16f957a6af487c90f862e02af4cb790f7a2deaa98d53116fd38be71787c92bd138be71487c31c5d5dde9f7846eaeeb005c00e83bb01da12329e9c875254603640e881cf0a5a4f4a135c04104d55d6e2ae975aaee71a4c22557718e4232b2a58c4fb29615c0eb818dfca3e349fc2d1446b88de11ac21584eea397492c8e5824123e11cde2f485fb0e6d0f761ee94a2aedf10ac247453d885614f4249576d897a129c6b444178cce105a196c5c906595dae1e88518aed30374565576788be1154245576590ae22dabb1c0d9285f50bc296847eaec3035ca6154978336525abafc38519695d7603a810eaeb70cec0c25577901e4a8c43d88a12aee11eaa9fc2c92a7d0ac61c282b0aeb31ebc3d886a906fa55e40e785810b161744a1b847ca867129c2d485d111424a8c43a9432aeaf16042e857558eb60e6c3da5433884a0364a1942b1856a088c1585753839650bc2c0887511424f3aba8c1cb2af3203c951887b114255e2a51c42b098a528aa4bc0d7292d5d3e21588aaae9b1344a51550787be066ca83539386764e4aba5c59f03794d762a0816d26b90fa61f4854ea87314e4a1c5743816e5d0a1f6c3ed0f6120b641682b0ae93091c864402b805618440f94347808e0d1aba3c25f21c95d1631483d890a32144412533d8a324f6c99e544f898e513aba1c1230256035424a847aae830f7c24b8402a62f19042129316a567188430f8516830f061c9599390ae6312841ef80dd2e615cfe310869eae7b17b434f53b983464ee2b9dc39b2d355cde0489736ae7319e41b253b986ee4ee2b9bc2cb02554eee2de859f277649fab9ac59f03815cce2fc869eae630e143579504ae5f1a1ca65824d04b24672937c16124de072ab3fc223070a59fc440572d89561112b95d32906955ca626e812aae4f00ac0f9572595aa2acc1e08abea89b5134234572399ca036453e408389ba020a1e7c3cf0a3d5c8626e8126ae3f10ac263846cae3b1a4c3458c3cae37066ca2b408381920b2c9da808302555c6603080ecadf7)) (q (ReplayFast.packedGroup 6 0x2f02786cf0d17852676437899ca0834104605872317f1410638f872117f53c467a580fb1dc53c3638e8bba9de7172caff4cc982da233202ec5b7304a15cc0ab964f2d222364b2c94730e1a130c02e40ab815606740774c199832427a658c24d225d30862f1973c9833430c1228f4a97074aa45c18908982316dc0b68c1126fd01762db98250ae656a4b15969111b2104402e85fd2cb24a3c22c816d26fd185630a9726933b282c4ce8723144d305eb368e291a9a1c8c7084c15ade25dc46764c1386860a7c1918cb0982305a49ae4b838e3a53aa57fc6ad0d6231d252dcc192be22bfc60992750b6a30442b18c17183654442eb85d914b615c424a84c300ea307460a864107be4e4443192a310ea503cbec8b82982f5354609ccc911ba305c6098ef327ba30441e095f115fe1564bdb8c21183e1c74b828881110e21d44348f110b2a3c342ed85390f5e1aa435f92ed18293c362668f0c9e23237460b8c131de64f7460883c12be22bfc2ac85d929b63c362728c1514b601d4ba04ef3983e238cbd98c1c9993238c60e4ad7a5ea5f14ac487ae94ef4bb42ad85a9286d13de53b94ab09ee467a53bd14722da090489a427981ce56c20c1c183197a0e5c67b82c91991060e53b8cf304f20e9c1be8ad719660e641cd93c1174e33dc58d819b0f160af460c8ef321ee578440588490692329c0c182ed19824292664c30119e12b5e67a8ad7199233da56bccf52d1e1e2453b8cf31e1a2c6c3a895c315ae0e745d383a706fa066ca18880b10920d2418e820b21753c3656b8335194d2b5e1d38cf52d1e43da56ac6f3306529de4578cf7073a0e5c65e839b19665fdc5d348af8f7233d201ec56d02ae55a4ad493230b7606340c881bb29de00f4bea47138f8a33d2185c77114ed0c063dd8cf485ef5eec457830a84f30e9c65383010e2633cc65383a705ee3c3458d833b15aa09e460c82112db22b5c8fe922305fa4212786cca71e1a2b5419b8cb3040a083ca674f0d84f25b64107818c95ab33d456a871f245d0bde65383a729ba0bdc788430d861a4532389cf0d057a3062180c71306013c4665383a721da3c42786c77b194e0e9c56b82111e1a3c44820871321d941061d3818321093c461d38ca71e1a423ca6e87138e262b4a786d083115e488a664c2c92ba91c4e15e8c1919921c4a779c36f194d33266538ad786ea33d2389c71315ae33cc653833719660e6c16495ef19ed2b5e1d390f694ef1db49234713994e1c44389877d0aea3324be78b1b0ef629dc1088ad694ef0e9c19a8cb3058e0af410a839314ee3064a808cbc95af1c4c38892fd19d25f3c58d81470efa15d466483a72f7604dc0ae8039058e29dc03a8f111de60c347864ad58e3e1e7c9114ad3826e496c1c982e68307060c58d8ad1831a516c10a95c283070e9c1be833519660af41cc839b072630645d38cf7197a0dbc3c5819b28524104405884903052b3e1cd875b24e24bfa561c5cb07361d6c2a785990f612aae1ef84a301b2541254fd5c30c32569a54ac579290d181e014860707fa14141e38a89aeca192253ac35305cd1da62b084a310ce200c9c8876926cd294e349868b18fd28f62db93a7037e04ce01f813292132a2451e8ad31212506456b839715aa1c7c39a930d0a924bd454a87c50f8e2b4456795232a4229d456180f314a60374aa04a65872a0eb251ec8e3159e242498791a892170e740b593c503ba4d0c29c97e6921328f4568970d14ca24241cd982c92132b444858909153e57cc56a87c9159d2a7ec168ad0947b299451e935f14a528f6b868a65147a0e6c56b8ad50f7a60ba51ecad514ea2a7cb868a65264e2aac51e8ad7306a1d542b89450947b242c48498312be60c3c51e8acf0d7e16aca538ac2ae1b29945448a9f15a660dc5298ad50e6a1c7c3dc87c515ae2b441cd96ad0d7e29d456180f3070a5c32c1bd35f14cb2994c1b8a5302d64dd499891a9159d60de5328a9515122a7cc1b9839159d60de54f9837306246a68d48ad694cb2a7c5328a53152a2a2498f8ad4b073238cc1bcad326f22b52532ca6515ae50668d48acf11c62b4c3dc8ad4a3531ef456a4a65953e2a2454a819d05a24cc41ce81712f924ba4a0c94d706f629949f591a914e9599e3c483732ccd50dea1b85d0b06b1ef4567452f8b8a21e443e87f5102614bac19d3070f1a50fac18cad528aa2b443e4982f91c62b3ac16cad711c61f0c5674d5b87ea356c07846998d32180299ec8d9267906060a38335030160ae30b877a912f0ed444b430f8ea21ed2180c3012082444418490f686030c0481f830320950c06180830f22051f5630987d4b053186c1ec5827887a0fe41e258258ae6176a3eac50511a21f5439558238a0a23443ea8726b0433f2485382a521395b2e40c85052d955536bbc90e72a9a3f7abbcd779053a0abc85b57799f9e0a5c7e555a596ea2dcc3dc8b70aa7754ecbbc5593ab261f043e38aeaab272b7c3dc8adca11b564cad2826104963d7201ad821006200d48465821a0aa00cc8b3581f8c2a0c4401881f2b03b182c0f957f1863a5fc20e8c0dd02ca0742c0dc6bf26e252729b3c56326cd60662d484b3279d605e1bd80d1274d031e06382c1025560563a5816503360dbc3c582d126f506960d281d6b02710e428083c12dc23ba20c0c1810a1160460a381812825591e2679646b01f) (ReplayFast.packedGroup 6 0x128c23f49b5884a59ea4d1d3c7073a268a38bc7510e2d268e9e397e32af65df433e815526be2396b0b94530cca0b241bd87530ef62f4c02d467dabe205ac99893350cfa05acaf888e5136919762d385ab1a8103ae17185f50e2a542a074d5f102d649e407580e90cba268c4ca8993251626d6aa293351a8d268e32e816b24f203a407587bd1346267c4d0928a93471974472c7c102d64f1c99a957a914b055c2b6930a8cfb554c6aa465d8cfa4f1c32e839d134519f6af8816b134a2654abe97e88cbb05ac93c80e901d64a2c32e839d278d19760b595f11a96355c3e393351aa915de440887525d913063a89408883f19a420f44378ea2502a211c16b2c81064601d818c8313525c259944482bf051c46a40cd8cfa10da063c3c1018b1a4c88f405d9aee02fc5e480cd1ada1f1c3de8d751af24c3c6ac80c52ebe34246bb930f1ab20dc405f8bc90336017459b910527320dec4058c3d1092599c65a40c59aee03346b687c71aea1ef46bc930f1ab21e2405f8bc9033634242d5805d166e157c0628a9702c20df49cc8cb510162034458884910061254b338189187a01ac0634153a652599a066cd77018a2a5c2db92931abe238c6ba80bf179203346bc967311ba35646b595112bf213cc2d7871d1ac635a4b82842512762202062cd77018a03346bc40c5818a0df405f8bc900ba2cdc1cb8d59196a066caf0880b1092054c1bd8d772cce30f20a9c15f032235b405f8bc900ba2cdc062837d072e3564af0880f0fe232d406b842302a6357a0afc05d166e02fc5e480c506fa0e5c6ac95e1254622840c88d6d2eda4f3c2d58d7682a7017459b80bf179203141be83971ab2578495188a1032235b4c0c8d630abe20344018161136a13040a98d6b02be35da211d75d080f0acc1d9419180ba2cdc05f8bc9018a0df41cb8d592bc22034401816111c616dc6ba94151abe59949b340c59aee02fc5e4805d166e05840668d79018a35ac0afcb371a124c4c997966500ea35d4a468d5e819b1ef43dc8d6d11c635d2062c5bb136a26dc2e588dd2fea35d42b58751061e03143d886c30b4223049a085170c361de2062c0bf179235a406c805d166e0584471930f061e35b46ac86a90abe5db40cd9750817f017459b89b5136e03146b680bf2f92498429d815f0a9a05d46bb8d090f7a1f1c6bc8d7526de0c3c3c6878f019a2a5c0c88d6b0502056c07486c90c621e020c8c9b5136e1c8c997979300d601d424a976d0f02357c472861b0d810336930854d0a765f240ce80e301ce4ea436485e30c621ce43bc40bf873a35e405f80c591c635d4a908d790f7235da060c19d06ee0e5451e40898a764f8a02ed487018a35ac02e8d630182357c1e080890b9e13c454b84b322365174b708f5306f602ec61e40c181822f240b59331277235e2060c05d1ac6022454b84b3018a35ac060813f22e234243918d76818303146b5805d1ac6022454b84b3294a22b43f988a3114215dc2a98087080e108c0dd865d01820334b3a8169032119760dd80b701122a5c61e967d1969108e6bb805d1ac6022454b81b906f6113461e971d01763d5a203c05d1ac603146b585ad09e653fc6ac8d091aee24ec3c488830c9616b439183710a0e10ec3d140c5adce01760448a97018a055cad49711077e357c02e8d6d0ab612e46bb87bd0f8e16ac6bc8d750ba258b4452818d0c7a219c203405dac9e171c471805c818b031409ec37b2dc903162de93731ada03145e48d770f8e35d43de8d790ea22a7c9878d592c5a569c2e589b5136e04f421187390b3e16842fa941927de197209ec579019e030ca5397c30e723324388927f251604f29dcc7bd1aed4d1e2de9816811326d44db808928c64ee2062c16b26624dd46bc80bf9aee1ef46b64089a81e358ca4389b5136e02249a385bb1ad65864a3040898af202fc06294a70102022494594cf82d24cd2a53d3bf032951862bc85530b5a30f46bb971d0f7a35e4987938d1ab21c641b987890f4623a444484150a0e04fc1e094611abd4d1e4da89b71a12529c0e081bd2b5a0db41bb837b027e35ac6ac8d772e3a16b43c487230f4623a44448509268e357ca898d6ca94f26d44db859f0b42067c0d080892832503ea079487abe235b2a07d40f1ae950662bc91f0a77326d44db85bd27720324add8d591ada50dc5e494190af2108c2cf85a1033e068404491f0884715e46b585530b4e342427981bd027e35dc391850b0f7a22046bc893b0b964e343a88423153e5f0c39c870f0b4550de06485bd033a51040de54199aea56ec6b6940f8f8e35da9e0d4392f9d4dfe1c386b10f161ea220fc575083d4d7624386caa3fb16f48fe53438b7a5cd42374ce1aaae5582665c1ef03d60caa663c6092f79126e24d84ad092e338224dcccb0936331a98dd1c523220a8480e531983f6571432252a9a1864374121909e8b0b2ba43de8ada8903203c43d880d0b8a0f7c06e858509014a3e3aa85792ec5193604b864c81d705b40755271a8b650e409f806b2635491e3e38b98a3530bb490c44d39a2a5e9c6d4405db04a134c2b987352de6055c02e85fd2d213c368208f0c98232ed41e08bba87a313f4173405d8ae656a40ab91a900ba0f44b2b8c11031d47f60d19708a35316dcc1285732b5258ac0ab964f2a8e5a4422c98090bfa1c3c6089318a28f1c8c6f25085a082)))) (q (q (q (ReplayFast.packedGroup 6 0x1b65ad80bb148500161da809f049207940138239000a4444881817f042244a410283fd218218b4028807b0fc220743e692a103fa04bc14f831921ea4abc88c4005876a027c0f2802700d6141448480bb119e217c0c68b5700da00140a08d288e4f141448480bb16ad184e03783e10c26084439486030c521c9c193c211004e0c9c102874d049a449c88f870b217a18b40288649116e22e442b87e5078a02ec03c474da1a6434486690b52f7e0ff43168a888e4f01ac0c687268e5308e4108806b10624b240c680490e4f1c9c126903921ae4344863817f0ede0c245984727831a0b7c89596b9223e41242828b6a8c2701ac11c8cc11b5e2f4c1088049031a1c9c309824d2d7243fc82490f105de2cc2309c06b031a434c81c90c7219a43140bf844305de2ca21f0c06f07c218fc309869104221c9e393824d21a21dc48634727a24e1dc487f46918c4e08e4288463f8c4e08e42b592c90c2b16ecab946138472330405b806f0b7606ecb2b81bd17a606740d180492ae6208410284090a7214ec19882c9074e1ec47178bcf27fe43ba288d6bb0d490f861f0806f0472184c348863f0b765a5430a96d9042215a42888ab10e16093422190cc8e17449c1fe911e8c7f08e42b5863e8d2308e455e856b0c2a16cc55f8ab90f7a4e345604613847202ec309863f8b761856b3596c50a2d184e2b4856d0ad62d6c03a8db687c35a54193c239064e20c430e862305bd0c9e11c824d21ae20c430e90d10ede431a16fd12b2892449a085c10b21a60924886410b84c2093486440ab8156440c3b8912881571db43b590fc80df08e4114806f005e0a6c31180ab10620094024803b021608fc81c90cd1dc2041c11590d70a0a5a54484422b8c461a8c35286d10bea5aec39c87610cca140411590d0821701bc017829b015600ec02480250452188c11c8f511d82042c7ad86a30d4a1b442fa96bb0e721d84332850104563d52085c06f005e0a6c055803b1d8201247a882390452188c4188f2f0a0a0b7c48482bb02163d4c1938d3d06123d32193c6ed0dee3d647aa862b0ed6181a16fc7190c4620c4b4a429b85363d2411d8f448537094411f909c815708e4b508228805f01bc114823921863d2c122909f015600bc02496a0805f08e4122909f0c4620c481d802f0d461a9414d90e921be14142dd8909017634a418490da853717d43688bd32d761ce4024803b0ec2199428090df1dc6438c115c60907fa0f1c0f3d7650bb9059e418816681573d2c122909f0472188c41881bd0d461a942fa867321ce02ac0b3cbd30e725f34287957281573d2c122909f04725a848748f4b048a427c11c862310625a5436881a32076001c024803b21be3b8c282890901763c4408488cf1b0a3f3c8708855044602ac37b889908e649a4871406f845208e40b38eb903ce08ac14d81b9036201bc92e429ba55208f414d406f845606e4037422b9cc608ec72c406f836608ac310806f215208ec86f422ba07608ec81a406f8c3e185c3018239006601bc874909f21c60c440fb8ee30c2a0ff4b6541f7862200dc0698011303e1414019881710321fe442e814f11a205f41f7809880df08e4351861f0c2e180c2f3823b215a42cc0fb8edd006e034ca00806f00320bf46ac90a083ef00cc36883fd11a2217445c94f080df08e40d996a50c42187c11d97c712120ad48598617215a1a8c36886030bce179406994010136028c7e4810521561bb4858876b0ce218ac0378645214222d41ab889925b21e5a0f3c1671d7208e41148e5f2186427412790c9036606e40d8903900624b3c35286030c2e187c31090d121ae4334188850503e6205c40c87f910ba053c468817d07de0ff49fb8ee082cf0714114406f8e16184c1da81e5006604bc282814d12121fdc3fe82b5104e201c3e685e110be1e0c11581e702ce07dc3a683e1119e234439383430ac201bc257863f080a218c41d876d064d08a611c8d0919921a443948e6b1cd2434c0f2823d0476443485781b303720104824940101a62f4c00c80a322565a544598fdd287643c488f812f0e160bf41da86130a0a00cc484814d02021fdc3fe8eef100e217c3c1821305be23443939127045218fc2f047298472095c1298241213a39848648e5f008206cc0dc80d32072500400c8bd32d2a435c30688b3218a1ca417e8693292634a43148505219922ce1ab871505cd1ca681c969521ae1ca4a1d90cc8d2308e46848cc9218643947328e63048e092c84f90dd008206cc0dc80d32076500400c8d1d11661a446af47298a0a00cc3944d5f8082524c5e985e70c5243a486f850500661ca486c8d5986ae0b9a394c12f0e160bf439448b3836640ec0208d5929262f4c2f3862921d20b9c86f90d90a0a00cc38582fd1165347611c8693036640ec020949317a618a4874969521b6437c1848d1c9ab306cc81d804106ae524c5e990d90c5243a4b4a90df05fa34762828d289a13342412c824d21853426869823f21c933267a58f5704823d2265ac09124d52f2694893a4966f59641ea4a978aea4fd24d1c5bb037923be9fe8099006e06f22bbc5770a1119f63ad8332888f0f7c2129743088d19361638091024503a69e3816b24f20df406a95f101d219f44d18995132634d4a208ca715164d7cafb93311a0e34446a5874b0f161ac43d488ef10f6193468e8a3d87be) (ReplayFast.packedGroup 6 0x524c30e90d10dbe1dbc2ee88b710ae012c0a7c03311a1052e018909d025b08e498040298062427411c802926024332014c687006242740968029042243440a590c91dc20ff4863804921ae0c0c3b7877b1a41052e77083fd077e012486b814b03fa06cc7a4414ba0723b84863818d02fe0c2459340298d0e342466490c304ae43240d98239006242743438d09199201040968ee1207200a486692c72e8a11841e74029805208e4018909d0d0e3424664804117a6435c0a5885b10be1fe43f390c702fe0c243f083fd21a2053630e9492829700a411c8031213a1a1c6848cc900822f4c86b860d11a20ff496b90d0825b00c484e8687047200ec10990d10c0a04b468490c319921b7c12b90c917a6435c10390b5218e18b43b78645116a22dc40e88572f963f34089805704520264b2781b308725d1481c88cf219904b6018820f213901de21c83c4806307c41158253048e430c12f8f4900ee3b8430886870e4e144c11c814f0d2200c4182814b219e07dc096870b087a07cc40c885d078a0fdc10a90d0825b0c1401881f3102e1fe431283050062046c01b8e61037206c41eb80d308a6168c38787390a020534096812f218a0d5c95c41f7848e1a1c30882532186097c7a480771dc207c4115814f0296433c348830500621ca410a85210ede1b740f9881b1136191431682092169052e348811b067e1ca41828031006e1c9c28981f10472052c06981f700221bec2088b370131052e0d881b91cc210e422c84510e16168c28288cf10b6052c3fc90c5029a0d5c38a812d05cd0cfe34883050062046c01b8e610e4e144c0f88239037206c41eb80d308721164228870b0b461c3cbe686190a420cfc0f98013025a205c40c87f910ba05241e2817d07de23ba1ebc1b91cc2006406180a50e1e0cfc86895ab0c325f3219fc70f060a00c40f98817108a0e9c1bb90cb05ce1dc4862831b067d053e123825f1e921a1c0d9851280ef091c12f8f490d0e144c02581f104560c1401588190fca205c3fc813f00d606340bf80310a1e1f84123825f1e921a1c12990c300620c140bf802b102e1fe440c8729029e1bec02187e50f9e04fc1f783d708b2433c1ff90d1041660a485a92e700a22cb425c807687af091c12f8f49008618443438b2928ba0f5c34985010c361cac3b78520829f14140a7450f845605fc182813f00d6063401588190fca217440b87f90062091c12f8f4904a6430c30886870fee434430c820b216a014403d80770a1e1c2cc1390cf0dfa2cbc3468b328a1f0fbcc04804307b2118422c850f0ba6433c25c8b2c8fef00c43f083ef07fa0ffc37d90cf08b260223f0c07b00060522385c6fb215108ae8518247218d012611c8cc10c4e2f4ca498025009200ec3fb8d090456084410287fd21a6412488f870b224e5ae485e81e5013e0ed4316805100f61f8440e87cd2ba204bc18c81f521e11ff61269039219a434486390b507fa5efc0bf805110be1f9c03d47f79e5e33247ab8f511d820844102860f1eaa3d1c7a683fd0c5a01440bf807b0fc61f9c3eec85711360f1434786468217042c7a78f4904963d5a3c1d09d215e092c8524729a1ae091c89547279cbe091c73446fba23e091c8664691ab0a40e2301d2a507823ba2290d0d1048e449a1edc04307ae4afc1ed45138a260974ba44513a1a6090c88641418c5a4c62025c1b320710016002804b048a08e4037825f21a60b243514005800a01bc0a0820f04573bbc1268ee08283001403782390c46083c4188ed51dca0844b5080491dd2050477883090455050611c81410c7e180a115cee51dda1dc476a8ef10ef61414b4a8d3e809701bc11c806d213a0934857804b045642b2025c239049a42bc35186ef21461dc4025841ba1620e9c85382a70f4e29ec1878a7e8097093485782390d461bbc85880bb074e429c15387a719ae0c3c66d400580de08e4002841b049a09148578691215a1a8c37d90ab21460ffc08486a30da2397472c80270ee2177445b88b910ae1f9403c80012fba012c028817f1f92426c81a81eb0e4e42a41dc8621008e148435295b30a264b3a393c027087e331a348c2390455106e002802700de08e484e825f21a6106c81c86a30da21be437786fb21a24354867860b0c560ffc32388b7102a607418290c68837001484e825f21a601ac03782390d221f7486686a30df21bec868841b219e0ff421f8109154d1a4611c806f000a427412f90d30456435c002909d21a21dac863877b060e2a3c05d8d2e87c318b4ae8422b8df21a8a036c06d213a096c864406d84920914852400580da00141f096e300de08e40fe822b0c06184e108877a8c07188c35283278bea1ce2115c24d0ec25b8c013806b223e0844b5c91270e16081430490bd0c5a0144324952d00f507f611c81fc80db0f84b71806f047201b40feccc11062180c311832680db431c1f096e3219a00143b0802700d601bc11c9039031a05fc036822b0e4e435a036d6e3219a434c3078211040a1d32002c23900de0f8430980052dc6433410890d10c4601ac41881412072063486390d70a0a05fc3b78b6a800b08e403786130422188c1f096e300d61a440029121223a20c4821818d21f605fc3b7806c8283188c2884005847201bc30983e12db208e410896e300d60014825903f0eda411c1fe86a30df6106c822843f1b6d)) (q (ReplayFast.packedGroup 6 0xc0f88029048200c4024909f045642b4025818d009e082c84d404f849a3d14120909f077e40d40bf804f214201dc85997c700a60c2459540778c321c440dc97cc809f05fc09782ef009e210c18e833c809f082cbf8909a809700c40248029049a3d140d981f0809300bc00181f1005209340248f55036608e40208bd3225243f403583bf208e06340bf83090a0a02ac027404980520934343803304223322019c239029900be0018029048200bc0198ee304223bb2019c213041e438a017c03100520904001909f1dba0854856400383e200a412682410062000c1fe802f006606cc7a24033806606cc7a54033841e06cc760402f80060ff40148241006200bc81a8ed5041e40ea017c031005209340248f4500060ff476e803707ee090484f802f045642ac72e8e5900660fbc0f8860f077e08e4025807b00ee0bbc850871101421cd408695a927ed04362808edd0872146c1e4809910aa052402b881d0c5a4ab47e440a18e2200dc0dc81b1014211442d1835705ce0b8c009932b0131028601b80d327ee006499592e080ef08e41268f4507ee0ff4120909f005e3b741f7866f00ee14041e0873501424fdc612945b28a634b2050c24d1e8a42ac22e82410db64a347a290ab213e00bc05086f5021a529445687f30222106a086c3772b1502865468d450222565ca52407b8ee208aa03bcf4507fa0fdc84f802f07e20fec1f7807707ee0ff430783bf1a7e2a3c20481111a8e1fc4453889f0b5616a4acf8859079101de7a283bf00ee06e4b024077a13e05243168f45005e3b7472b8e5b0c7a183c11c890902221fcc03b95c30db64fdc3228439116e215c1e440778e7a516c3aa88611656058c682404b9e8a18f485997c700ed012600183f707fa07c430783bf0052093412086870092012c282807b1e963b8c87090db023a1dbc1848207045242dc21c862d119e216c42e87cf11721cac346864480f7012c31e820f1d823b9403bc76f0612014c3bd8d3e80a706e428f404f96621fec595404ba1d2083c778402f8236047c775400383e200a41268031000600b401983b7005e093410781f6805f0934120814b1dc5000e0f88029049a090401882390006177c316804f213e3d2c85b8041040e2f4c86d8ee321d2012c184802e809f000c31685df03e200a4126803104720524029803100520904337824d03e2000c027862d0292013406a862b0c1e3d14858822b00ee0f14c1386930d1e42ac37a83a7304233ea03bc85f0fce01ec0bf833e809f18ac316860f009e052403b8f451f92426c858811500c2196c239848721561b7421e982710ba4aec45f88b910fe1a542ee87c7097d01de31685df0472014e10290b91e8e01045e990c10366012c1849036809f18b42ef8239213e3d2c7e7814b216e07a402080a300c207dc5e990db21d2012c18482f1292640ec86c85e9026e008a001c1f10052093412080310472000c84f8f4b029601040fb8bd321b643a43b78607005f06cc81d4003805e000c3078029049a08e4027820503f23d1c7e586490082028c08a88b701a6215c03b404f806200bc001814903e2183c014824d0cde09040f28f451f92426c08a80610456196c02783c510ba22e43b88648809f11cc7a28fc91cae396c30783b5087a1a3c0d990ab0c8e40d424388b5116e22e40bf90b11132178442b87e50002014c35983c700f604343a38503009e22343f6402f826207c430783b5005209340f2803101424ab40fe88b5116e22e442b87e5078e0f1421c802f0292013403d87cd02860b6c10283b79e8a0cfe0d9903485b73d1c0d99036805f00a41208031213e42dc017820701f2574c77141fd8c1e1b6c32341f9840a42e47a3876f00822f4c860414982923b7c1028edc82930824107909a8263183c40f87dd1049000e098814f03e2183c014824d048200c411c81f70296083c0fe8f45045610e41e281b310aa216c42e9035103a1fe445c81fb03f219240018339066e05220a5c239213e3d2c01d8bd321b606cc874814b207504c60f8860f00520934337824103ca00c411c822505420a8c14f813103ee1b6c32388b710ae0f1421c843d03fa00bc7a5811d21c107f61078f451f9200dc08d941e83ef08e476e8ec100823b945e981b31de23b540a5c76f0612052a098c60f076a01440fb88b5116e22e440e85e10f9a215c3f295d109ea609c66383c700f601e40b182db0e921a3c21d8559028604343f687f110ea04c423e8583076e14c20fbc0510c1e0ed432486472fb61a3c663889710aa217c39f881d0f9a1f9cae8807b00f2058c16d8339021a0c9441f87ee83e3183c0148241049600c434382390f06042c86e8041041e084410290f71dce442c85d802d07fa0144316814f05423f54051811501a610e4663885510ba217c40e88b90fce5744324833900f5053e31683fd005a183c8cb92a10d1e571a0a5c0330c1e053c3ea982310ba1a342ef88b90c85012e3b7860f005a012c1e286930d1e1c9446585dc8097216c42e87cf11721c9434685dc8053431c018909d0d0e0124018909d0096432412b90c3042243440a5820f0052435c97583030f421dbc6a9404b829643343078031213a1a1c0f880490422083c10290d721a23b8485a876f0c5a1d34303804b1e9107c6018909d02964334307802907de1a1c11c8d09218633240208bd321ae) (ReplayFast.packedGroup 6 0x1e3c3c6830f0de625744af943c8a1724c44998ad51729132626487510ef61e0438c85750ad6547c5ca8b8b17220b3452484b92f262e12264c75115da1324282d51f0f010fee230808b0f920ca41fd850505922c3a282c7c905920e6c665930f1836313c4af83852bc25f4c4058c7f0c96504c61444c99242247c56a8b0e87f7022c23081c7261e1f2416483fa88c3022c98787c90ea20ca4264877b0f021c642b5951f07660ec41be839b07f611842828b0516064c7c580450586da135c6258c31297a308a26bc5ab0f12578440592a3110622843d193cf0d0e52d2230caed17122e1c5c884611709132604587c909ae140c26485050a1619944ae450b8c32106c1ce866517291416332895e8a070e6c1d844f5802e00840bd965a8993071c045930f0f92132226bc08b07620e6c3e4930f271a547c264c66507f5022e3a8832912b2256c586808b25fa1dec63e865f0caa4c3ca408c4d1876309c240c72308c3051ca09833529a5022e1948b0d0ea2022c533846100ea1202230c75108c212068b08c5c88c3132452d8329161a022c5338481261e31344ad89590ea2172c23087b10b2a16843c684d718e61b0c36088c10c32309c63e87812826547c4408b932546525a26bcc870976296c35483df01b611fc43e87f32985132624086a90116299c1948b0d14b61d4499286bf18ba31cc2b18c2707be036c251847f10ee21e4325886728264e4463e863d0ad61e0225fc07507be036c251810f271e11fa240c08b14ce0ca4586895b12b20c3ca1f845318ba158c03a84812682309c3978c7d028e504c44587df284e0e6c61d448194b60ca4586808b14ce0c3c3a887d1189a25644ad943f08a63174230878d0bc6193c23ec7810ad61ce2230c37d190e12ec1ce8b9303365d84953939888a71d442ba86530f01022e3a8808b0bc617bc1e7c7390ad619543c0408b858e0f3c1d8839b00b62f4c003808b040608721e7d30f189a256c4ac8619083652041ce8c3b17264c7c613432988a625644ad83cf0ea25f3cae186190caa4d0423e846114ce0244bf2832924d511861e7845312b625643a897cf2b86186432a9341287e1aa454a8c5d08c2242c5c9841b073630ec9878c4d03361e24643837d0c7a296c15c80d709765f7c405880f1092231c3748c270f3e4c5223ec3cf08a6256c4ac87512f9e570c30c8655268250fc3548a9518ba11844858b9308360e6c61d8165261e31340cd8c8706fa18f438c8a5b05660b1c10a8a67031a035c25d8aab027e5f7c639880b101e1b0432588c70e5a1ba463e879d0aaa142a230d455079f114c52d895b12b23224a4d8c8712162e4c1e7847d08c2313497a839724ee30ec35f838b01e6402c19b8c2688c311f42298a5b2936321c4ac895b12162e4c1e78c89070a12042308c3b02de1d6c19996ad0f6218dc35f934101e6402c3b8876d204a1864814448188a60e6c61d846188a6526c643895912b6242c5c98c8914b60f3c230447d88a6296ca4d8c8712b2256c4858b93079e3224b4d839b072e30ec62684619082309a229c7c90f8e114c1e28357076e242c5cb8c2b08c229acb4d839b072e07e498f8c5088c3114c3e38c2b076e0d5c4858b97183a1f241e281f718a20e143c4819b292e0dc498f880b187e21241cd8349059e4bfa0fbc0d725ea0e5c93b81f90d521afc1c5975718ed06260c484a7113e07da229c7c908c2114ca2a895c88c31d4454f97cf077217ecad4873888a75154bf587c92c5a1d4454f841b07364c3c1fd443b89ae11b220dc751061e52843d843fb985230f4627931f17290fc61e0939e87ab13fc27c859b29ad0e3e02383d480ef0e3c3a581630f160b4403b43d798820e0c62943cf81aa035c06e8a6718e60f2635f969709221674b8943c5991e1f1c64343bf972e491c5c943b792b225843e3896486af256c4b387c712c50cfe0ee81db0a9a1684a8b433d8992519217acb0f0f8a2c4a16dcc8119061f1463f422b98c2318c3e28c5e845330fc62087c500b9081e0ce93a72fa200fc0df41fd990a1efc63f41f9987e30ec3e38c4083ef3184635974f18ed07c606c95792ded060646e8c80829b31ec3dc8c7882974ef462f4149892a4f520a1cb9b0f722e62098ca6f0f7229b2097c19b24dd047603a818082230594240943080ef066c03b410d821a30fc6288b97263e3252086c05318762e4c62693791915014e3e38c5300a63102050c14729a6504a03dc5a90ba101de17a937a80a754245cc404fa77a29aa026c6170dd61a7a024c04d07fa01e4a9685dc808718241fb86d7078a5d9432140318ce61bbc9f7402987d603ca001c03100921a1c3c18029049a3d14120909f0456000c85481b3206a0e9c1bb90a70086013c850834305de0b24689404f80620124014824d1e8a000c8548241213e1a1c3c1804304720ddc1d381b10372397472c80533042013a029c0a3022a00bc38a82e7002654cc076404380861b6c37090ad215611649a2404f83de5f247e4824d1e8a090484f82c9214e0ee467d8ca9197e2ea43498799263e0e2466a90b300ba33f406486252d5a29e4a4595d68097186ca124049800600a41268241009204b486f8f5121f608e40208bd3224206cc8218309042244743b7820f1dd206340bf877b16610126001802904961a1c11c810b2aea441a017c04325065002001c02f00d6))) (q (q (ReplayFast.packedGroup 6 0x318c62d8c450b6213cc3c4819b111e5f7a297c3df0a5e4bb2290cc332df630e228dc0532a4201dc5cb8c7701ba0ec49ee94d506fa0e5c1cd8c6118d6314461f83df092e066c0b295048a1f01dc265805307620e6c11484d789ae57c458844d7866a30aa265c4cb0f8a014c03b83b1073608a419c95f116250a2e2da9372823b0474145807700a6173c2878a6b09ae323a287c0530b9e132c3e28a6d09af0ae452d44cb85322c3c19c850300b90a66af88052851b2e643e28b94823b014caf880532a420a2c35f80f300ee4f741468501076253541cd83c92b9a16dc2ec87350de20a645888a6b18c231ac61f811d18550a663b8876d20610a36029828d051f2374585428d80a601dc0c0805327ba173c52d95210d7e03cc03b87710ee60ce4264875b26aa0e6c56b859507ce1bc4146828f05324732146d025051a3fea264c3c9186630dc52e816100ea128ca0b428b80a60ec41cb839b0f5656249de80532a262374a8886a900ee0b6c115822905161b8c6488c8f18d21e6419c96fb161e31d42679824851701dc26480532a221a8c2e78a5b2a260a2c984866b0bca57e436444c98ee21b9c647428ba3a60a2c147919906ce40ba230d57317a50f9e2ec805287bb158c03a941687932e5ca668aec81432e545cb8641171501f62aa83c1092e0f7c03e407791c6014e0508c8b00a632343dd8c87295e0f2403b43d781b20f9cbcc8822878b1d4c3a783c4814301dc02994af01420f26a29854d0eaa0a4499a43c58e0e523c38243bf85a2480a148c2c928a650ac33287531982016a03bc053052201dc050c0a10f7a1f2464940a199321f0c648407780a60a4403b8c2f0f7a30b203bc053052252bca1587190cca0b24a5483bf00ee326462a837101422e6ca5d84d681433264a1587190cca0b249af8c43076e0cd42b580a1190901dea1587190cca0b242af87bd18a601dc3c5935f2c2e31041eb83b706da058c3a5833505a215ac192937b190620f42c0941a877f0ddcb0b40778f7a2e64629807703360e243aa96430f0215ac64140778abe0efc3de8c5318822e6419a8076877f326462a8c43263e2e6a148cc2705222e4c0298c8d19161eec64394af285619941648b0d076e15ac63e961728260ddc440949118990ede3c087550ea61d3c02d862717a6185439c4357827e58d2148cb0d00a632349af8c3b19161eec6438a5b071a1d2c0b18787295e0b24a15961706da0ddc61397e1189a0cd4168832523b220f441f884911da0d1414887a883f30b9c197408ba54e530a029c35700a6022c4b2896703f23244a3f8751076e2e641ce951f293d0ede0fc8c91077e29b41db947f094a12dc63c84cb18c50ede0fc8c9128fe4c3c629875112ca259c2d394a511424a8ca188c4107361ec42d08c1f076e5ec497f43bf83f23244a3f930f18a6169c25e83bf1732529445092a3292e307a1dfc75112ca259c1ce890b2a2e2c4c22993cf067e0ec463188ad01aa0acc3f9975c83f3169c1df8c4103f20f2458983c517320e749b1951f18a6307c9c6837f192a0ce487c43c587922c4c1ee8a6d0b4e0efc6208163078a1cf43a2930d192a314c99283810336318c25c91a687bb0f2458985a7077e31042a9969b06fa0e5c1ce8c531732066c616833502bd0f262d383bf03f231044b289671216569c5cc8c950e8a0f14536969b072e307c62983dd01aa03741e48c7887bb210461643c581f20f1462996890d521afc60f95cd18f20e2cbab43c582ca154c27985bf0702066ca1891a7101a129c25987f518f20f7463643bf92ca259c97a875b0736314c3da87b1183e1aa435f85a118f25a6c53684a701b60edc4858b99070a5d5a1dbcb1311624cb45cc41f98a02169c4b28967185a1cd43a8930f264a314c60f8c6303f23104bf0837f076e1ce42f785f50e1e606ca8b943f18f22e64354849f02ca541a1dbd30f18a60b443a88a9f25962c4a0fcc751264a318c60f930f18a61b444b289670736142cb56979b0cb21afc5898c790762127c45884c880a7022c641896512ce014c64a87510ad64bf43968781185a4c3cbe98c5318820b8c1688c2d0ad616ec4b2896725962c4cad48157266a06340b4816d11b251b4ad540538116320c1ab8761076e593c58983bf03f20ce40298b99073a4dbc9b197c52ab65fb4629405396260ce40e383c5072e014c61643c5875a43e41bb838118a50efe04583570f9632443ad839b0f6a0ec437980aa876f022c3b08c83076e4bd49af839b2706314c1df8c1f16260e14616833b21f10ede04583570f9632441db846117310ede3b081f901160d5cbd7838b076e0db41bb8c2d2fc2314c19b884105a2499414791f9074e47621dbc7cb2c2e32421abc08b19150ca6a8a887883135f84875410d805a331a045c08b29360f141648189021a2e4c0fbc39d076104360c4808b03ee140c0e3810d184d07de1bb96788313022ca4d83c50f8e062453581f72d3e31420fbc32901160d5c1db949b078a1f1c0c48a6b183a16aca568461172e07dc458450b87365ab435e948083ef125416681f718c2199c04a94f92a7e1c1c35c86210d4a118c09541f7893e12ac63b865118d50626194808b295a1f1ca4d83c50b5611845cb8c1d0abe07dc06b8c51293222c495188a1031111861ce83fb85920ec2045c3290ea2022c3e4846107f613242859517073a) (ReplayFast.packedGroup 6 0xe641ce8cbb0f7a32e208bc16b0286045c99a857d2881045e1ce81171a0207f43de8cfe83fb4dd46794117873a045c9ba829919ed045e3e0811682870e744c1814303f90b6e14c87bd2bb50a6668087c71a050a3e3de8980822f05ac93c857d022e25d4a209442822f15cc08b982483fb25ec3dc897e830356dc844414d99de2c8c65785af0ab2051c3918335106d052e47193bd19f1050e0b58cb48263168c22894008223058c16893328143039c93c407790d6112a029c077009e044402980a1193231943e293dd19250286027807700a61ee43df8c6327ba324203bc05311ba028402781112be216dc2ec81310286321463d84cf098613345378077192601d4a3a8147185d050e05080530b6e013c088814329b605320a1c04f0f722f2a098c04f0222014c58a8b090f7e133458740a1809e044402995f10262028458a87b9162504c60a480528143013c08880a102861ee43df813100a64ef4648414380a6028446e83df009e04445378c85277a544464980770c82592461740a1809e028408ec0750ac20584a0b877107a5028602988dd00ea0f7c2e0804f0ac204440a1887910ce101420187650c82028408e81fd09e61fd49af816300b9047602988dd009e044408e83c1190a1ee4641411d80a6535402781110239028602988dd07de013c3b08b9101420f04a6a8b8c82870f7c02781110286014c2db85d70a7604442e7927901aa11ec23f84250296296c2398aff0d5e324a0a5c11100a6173ca6a818118dd01aeba0806b088d047663787b918d901de147804f80ee044464b814b00ee014c9ee8c61009e014c2e7811d14b601dca6a8c6b0222325c25784c90a764d44628878b0b6e4d7ca6d8c3f08f231da08ec07702390a361ef86ab01b252fca42422ba7ca1fd42c3948483031ac452d411d80a62e5c08e81808453158c9ab411d8222325c08e814b991e1eec64a411d823a29ac02995f10b6e4f8c58893dd29b617642a894d518c231dc24a8c6b00ea0f7c9f983c1272904769de8052822304741158110823b0a6408e86d100a64f740a58a5e82230b6c14c828d023a014ca90811117322924a8893652e0e23745c685950a722e443d7871d2f7104461f78299023a04440299521045215cc46e970726b22424530838f078203ccae6900c84530b6c2e283df051a158414c811d00a62374a6a822914da28c44848a6102c213cc2d6871d00fa5c143b293a285b70a6408e8053277a298a14cc28d023a044402995210b9e03e414c93dd04560bd42b083c914b603cc22195cd05b5110e35480f900a62e3c57683df0946036c03a847f201e3b2c43c84d90dda4fdc4338b8d20263c9c221974087930a6411582f5051a047402995212eaa0f245cc8b8f170e2bb42e083df0e8a058c2b0805311ba53545c88b8d09e61c741f3c88d11025c121e4d7552d120a6411582f502220f2406c822b01f20444029952105b50f4e06c84a307be0584a10936687932c2461b8c4902c250c49369366845708ac08e42f580a6548408e93dd171603e40888c5901b20b6e0798fd2851b0474029952100ee2e5c1148a6b051a15cc46e982526b24f7464084cd18d60e3c63083c12f4a03cc7ec428d80ee08a453580532a422e5c08e811127ba2c44630816126ce1ffc9518875281a31dc115c6bf0a4108a602993bd023b044403b8053023a3254647822b14d65444114422b80ee047464780532a422e5c088822b0b6a4dcc1f38b11098631dc146927518c10a3606c816109764f449b3422b80ee04746478c95022208a635193b718d507c629c93e2823b014c2e78a5b023a04be2b793e2823b014ca90828d0452047406b811100ee08ac2b081f105ea058403a9367025e20143f894c30b6e59cc62741f180ee08ac029811126e623742da82db051e0f040f8438f871e4fc40c6422980a616dcb3980772a2608ac46e82db2a220a3c1e086a32a420a3408882c707625b7c8f1839b24521b8c1148c91189e4de461441f1a1f651c41e9861b0155047653487c514d9044608e80532a4201dc2e783c9172e323c26485390ade15cc986822b162231440cd811114b60e1404595f914d5022e0b080d70116074a088c0770792014c2648573162204742b7822b191e54845cb81110566173c63b84a1058e29ac52d80750d5e07c2264d3e300a50f26029811d0eda1dc403b88dd02220f24114875b26aa0e6c2ca85d70a760ccc105873522510f26029811d067257c417a428f98da1f14634411d859204460888077023a5d5461f84d700a5044602985cf14b60474baa80532a42132c088828f0ae64dccb83851b0b2a1ebc3ac943901e602141019778851f1dcc3b397552d12014ca90807727ba0f242e285210992143c0b2833901ba2c1c58297df07be20343fa84f3051d132602993dd0ee61db43b88b03186630dc264951126ca237461a85a500fa30e2290c51b00a504463b9876d0ece1dc408e97552d12014ca9088dd07624f74a6a837d0222146c62c8c6718e2143c9b998250b2a125493887ae8a375c54a6d450f986e0ce4584411d8d52047428786bf00a6173c52d851b0ee61db43b387712a4223741d893dd29aa0df41cb839b022231646338c71186e0f0419c8b09304a5b7c37891f28223148462b8b8d186a044462345218a4214bc5cc8b91171616c403e452f884a170406e81650a5e)) (q (ReplayFast.packedGroup 6 0x43b22e9d4dd060643b22e1c3b92b5217ec2f487388b0f0ef427d8583835e1d722b0c3b92b5217ec2f484d98e721dea148c01d002e13620eec57d0af2238c1a080cb0bee13ec1dd801d0be2005c0ee82911de6580c3aa831528a603bc11b86cf083a13bc2b0959b093e129c2528aae883b025c334841c8ac33aec7248e8f2c3e0aa4aec42918bee17ec2ff85f10bd226cc47f85610196129c1be800f0bee008400e85f1002e1994a2a9263059226a41eb89392402585c02d86cf052209fc38041dd8afa238c1a080cb001e008400e80170b0e26cc47f84a70b06515493181dd138226a449c838907ad160e47183410b0e160a0eec01d002e05ac07881dc8b0f17ec010816f0eaa07e22c1c5f70bf617fc2f885e90ac30bcc02e45318f7a26fa297c30521d514ae0078021003a005cb284521801e008400e80170f7a5942283c4970a0d146e0b0934e88ff204c479880f10f61aac1c4852b08fd141e2d884f30782155449d886b110211143cc85068a270bcc509450f8196127c24a907b13cd01ee24c807a8a03138c83d44d78b9a06a4a5840cb9406032c50084d70f8e27f226bc4d7019628042db96730a01135e26b898e8a031ee450244d789ae27ec06596f3019628041dc963313fa1f1c50144d78196280428080210bf60b9c4e38a0306e2135cbc487c72be227f226bc0cb0a021cdc5008721001e17a423992c906f6488c84782ef241111ce8ab962505de0be48b140cb89ae26b44c780cb13f617ec2f48a030e721c8c23997891cda580a239c0cb0bd217ec39c84d7135a1d5423997cf124d11ce26b89ad0bd217ec0658739298e27f44fd898f14061c8c1dc800f028e424c97289df078227ac239905d25924d7c1bd96872b5e250c4838199100111ce26b89ad019627ec4c78a030e4617a42fd8739028e422ca6389fd00422e8423982e689b303c493c44d789ae238c4fe44d7931e032c4fd84d7124e52f450144d789ae281406585fb0bd21ce4ad344d78f7a280a265c5130f05112e16383b08197238c4fe8a0309ae238c4fe8a030196112a18ac7550995032e01085fb06820b9c4c78a0306e2032c2b58315135a0b4426c8943073a48141bf897289b34c7c4d643158ea217dc2f8839b2eaa0eac3c086f30d91032e47189fd140615ac18a89ad0eaa132c4a184c9019627fa18ac8e313fa280c18a84d788e6271a18ac98f05a20ee45018789068200842fd831905ca0db447189fd0b56003c2fb801d0bd20decad485bb2ada255c11a92c9124e581438c8335027e06cc18a9583106a1a1ca6f44cb8b9a05dcb2d44c98bf617fc2f485f70be20bca065c0cb08e74c3c225c7bd1409032e2d589730772271c1c2819b0896249c9cc88b110161254424907b2cce277c4ee895709721a6c065890688971ef4a2a8a04888f1254b0689dc888719e4971442181b2339a201cf631ef6091c7d343ddafe617421e9d5972eb90f2619d9402871f05841ee43258f8e286a189cfa90ee23f0a16dc3df0782231214cc6272f5107f635186730d3e178c310933b0d9106262de81c083071ef4657404f8312060c027839d03fa575467b41fd8312013c1ce95ed0f7a06260278cfb073a340c3e1818319e901de2e08425112201da0c1c39d030606244718d0083130e74027818319fa1f146814183809e060c4718cf90f7233ea0c1c7bb0f7e238c67f40fd81fa3b0208bc70d2d9e1cc2027c1172be2013a0a6cf8b1ec608ec7bd404f822e2374a6a804f033a16dc9f194db0a7649e40a1814b1ab606f20a5c0a32dd6196a0a1c37b2d81045e08b839d05b633dc4578cf2822f045cb0b8143072a0e7466287bd1985050e1ca8399028632b41bd8cb905a2052c59082912401052e0a68cb882870e541cc839d028607f40a587bd195e0b440a6c335031250aa0a5c7bd1975045e1cc81171636050e0b58579266a065401c88e4822f0e5465e83991966329c1ce8cf70e961e2c0c1837d022220fc47687a90d5232cc6538111107a220c19a816305a20ecc1b6937b19ea1604332877b27b21c02027c39507320e741be804f022e050c0a58cb312ea32f44bb8cf703061d2c0a6829919e6329c088883d2522192ca098ce90ad610841bd8665076e50aa14cc39d009e052c67b87b9028505361ce804f029633dcaea81428297045c1cc839d2c8e052c0a6829902c60c4c4718cf886270b34bda84e527ba53546808ce311ba176c6668cd70b861d2c675855100d50a6602e97b5196d05360a596470286045c1cc839d029a1ee465d414d8aca058c3a288dd2a2654440a682cd0f72339c6778cd119b61704035414d8f7233f20a5c143073a238c0a587bb1a01052e3e28143873a340c027814319e901ae24b83df09e616b41e087db111a14c4436886310f601aa0a1c5c3022e0e64b2388dd2a26544465c8ce519da333c66c81630e9613cc2ac85ad07be0f0424b87db111a14c4325886310f6141c20088eb0ed6052a08bc11716420e7408b8b23009e2c6c3dc87bb163e5ed458e404f873a0e5408b8143009e0c4c66282c705321f2467e83b306f6014c332942b029a15ac1db43138f7a013e08b8b21009e0bd616383b2809f050c0b1836d074e32b419a8143072a0e641ce837d1986340c16d82d10e961f0c3e09619064a33ec027883d285620cc42487192fc20d14189823b23b107f63de8b228287) (ReplayFast.packedGroup 6 0x268231ec095038e032c2fb85fb003a17c42f480170f8e1f04516839b01ee39fc30dc3851fad185630a95fd142607de2fb85fb0bfe17c42f481f68c2b05dc2fd85e90b6e077ca0a96ed0e6202aa2c3ca090e3a288a035c57d00d507de3e382f3144501ae0358095038e05dc065801d002e03bc1dc95a92be21cdc4ce81f7082f03647f041f7abfa244a035c09502ee032c01081f70b0e01ac2be8acf123501ae1a081c70c2a01ac47f88fd26f22462035c55d077256a4b1e961d059a105c2e0874502ca186c9bc89f7141a01ac4f3461b8b8226444c6806b13151856af8802114362b3cbff460d870a25da2c3c017012a071c00e80f901de05dc06580d9077256a439b899d1fc107de3e095f10f72286204ac1f7012a253caf88614812b07dc04a8177129e161c3e3894729aa18344a046158f8e251a306c8f7123a0ee400785fb0bd2005c0e581df127e02644a28731078201d438e8f1c8b0f4ef4295c9470f8e253a26fc9510f72253a0fbc09502ee007400b84df0ace07dc16680f12f920e7419241f7a6be06742e6834109f6161c0fb96290b7614aa2c3d549064b577c3dc83248b031f04516456f8996014a2b3c19d0b9a0d0427d85b70a335484b144095868213ec04a85c70b6e1464a90819d2c5114664a487c5129d0ea606d8934812b02544a387cb129102560bb801d002e4d7c26f80950a320e74b1597c90a560ea416380f08a5717ec2f4873106820084174800f06f64b24bc484732afa265228cc5f70bf617fc2f885e905e658e450944f58d5e3f7a04ad35f02ee0d04007801d0be217a400b853b24f2080c07882c709ea15ec04a82172c324b2227ac53b266206742e684fb0b7658a226fc57d0521105e3e389be8813544446e95fa82f70f7c4fa89151296125c0bd42eb8bee007411b897705520a7486142c188123304b1941f983365cc20efc5672c5507762de83b9077a0344bce41cb87720eec2b784df082d05ee0cd816124a505de27a817b058203e40ee800f002e072c04c80cb02ee129c17588e3068217dc00e85f1046e248c0fc80db0406077a27ac34111c6077416082eb02ee072c0bd87510b96596c2b580f9001e005c04c80cb094e17dc2f881f90406586c27786c90f6a0e7430697910b4e24fc458896e83f31d442fd8021073607e20efc01d002e03c42fb85f12c3613bc3648ff91fe60a8c816417b83ba0bac3a8817b0a761e04332957082f7008400b97550f6a0e740bd41cba91a0baa0bbc2eb0ea2238c2fb85fb0bfe17c42f48177264a144a0bbc8e3058203e41758751019607740e5839d2a2e16840bb89b31252003c00e80170132278403a80f112ee036c1bf8ece82ef007400b817701e2077a0e5c9290ea2172c07c800f0be2005c4a3819b03961aa4baa87b509ea0df42ba8977040602644f0808b2c36284a0e5c947125205840cd80d90396203c43d85f70bf617fc2f885e90a3228f44f093270a251466494894702c2066c4d984f5070215d455589e088ff5d644b840bfa6be02fa175c0cb11c6077416086150f160d041dc85f70bf60bac3cb87bd1252265429585a50b5e556450389470ad614640b080d9263e5c6c09f89b3101a200c11489e1264e284c254847e8a57077447189290f160b0406585f70bf617fc2f885e905e6284c295894703360e240b0931f2e3626cc405880d264e212440189e10ac65e7a295c3712ab24d7c2dd89b3140e58dc19a82d10e46051ca7d42eb91c6286401083410bf60b9c06588e303ba0b0430a80f9077217dc00e80170f2e2684496855f0c3616942c085a72ab22834077852b2c0a0e2406c95dd1fa204fc2c388d505d63f5230dc55f094e003c010801d002e4f3c40488a12ca220ec9af89bf0e960e0c0884615925e286c4d28a2d094e0d042fb85fb0b561e5c9e788a111464a8c3259413141e16ecaac89510c23066cb58460f893e12944f485011449177e2fb85f12d361b22273c39d2d350b0616084e71236238c0ee88f50196007400b85df11ee181e1ce80f12f91177e48685f70bf617fc2f885e90bbe1d442af932511f22414b4280dd07be127cabb44e78582139cb0c8a2d0bf60d042fb87970bd225a48fa86a513f21a4c4b483410bee007411a800f0bf600842f482e7134a4b24adb90491cd6161c26544e7ac32181c47181dd09ce5a6c3a885cb0bf617a41ce839b09ea15ac39c942a88e711cc8ab82f105f6414a306c9af141a251498f899089cf17dc2f486a50ea2172c1dc800f0bf600842ff85f10d923af4baa87b5073a13d42b5857502ba1ce4ace84e7212a0bcc5044607ac7a55c4064943f23ea16841bd81888a63228403d42c185820a3c16088e312ed0e663de892c8583181c3d285f10bee1b3c00e80cb11c6005c1cc80f70d620e642fb8341003a08dc86a8fdf04460374aa789330582439a1ccc6b1070e14c41cc91168a631ac41a085fb004217c400b82e9040614c488090f3063a42fa298c5311365181e47185db1219177e17989128bb71ef448c45d38bee17ec2ff85f10bd20bcc4a445c380a6585484641dd868217ec2bc83b90bee17a4ad481dd0e72569c3cb830d0b0e15869c39334861b15143be429182d60a420eec5610cca238c0ee85610b860d0401085fb06320ba42fb85ff0be217a42e98213061a0bcc4cc430d85a20c322e9c5c327810c36a6e85d3061a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27621ccc7bd14490bae190806b05d61ef44ed4321803a005c1ca80f12a790b6e0358903261e176c48d428d81ba1ac41c885230a5905ee03d817b05b624640bd828d261e1ef448d42db80f60c8416d43638d561ef45114321802e05ec00e832101de032c25385cf06c63f6c1cc854d083a514c277439981960c841b1801702f6007407785f11c8e580c1018fcb0bee58fc3678fdf2c3e0e641d087bd13090e8625386b1055a254451283d7074227a21ccca2d0d6226021b1c0d907510c86afb828c85b701ec16d828d018a0e6449742db80f60a341dc802105b616f4190856b0a2e0c549708377072a4d1c1b14321851a16f416d802103520ddca6b42db802e05ec00e80ef01960a3400780c505b6026419080d91d9201d44f387bd13d10c86290895085b717dc14680c5074216f40d1801702f6007407780cb001e0ef427d85e923fa0a4406c82db2bba58c42d1869f1fba000c1ad8fd504ba4b247e442918b9e174a146c5cf00d617dc2fd85ff0be217a4149817b00d6240c00784fb002e0e844e185bd0522249404c8075051a17340ce82eb2c510a3603589030196007400b80ef051a24f2148c0cb00d6240c25383b9003a005c14895a901de24f44e495dd01b20f5c2d396031fa622ec19089a68743135483d417b82f601ac2fd85ff0bd2173c2fb85f12c7a0a4e17989d0833316e4b02417b82f64c3c00e801701ee17ec2ff85e90b9e17dc2f882f301961b3c0cc860f130a28944a880dd09ba3f6a0ccc5fb0bfe17a42e785f70be20bcc3de801d002e03dc06585f70bf617c42f4894f1cfe288c06e86b109ba143c816417b819617dc2f88017073e080c21b86cf072a06642fd85ff0bd2173c2fb85f105e605ec3078985144a13741669113052643820bdc7bd02f639fa0ccc9bf0f7a27020bdc38d0d62445a03dc07b02f601ac4ea85f70bd258f4b1391fd0d3d03163c885cb077a13ec0d1948280f701ec4fa817b00d627540658199142a171c2b9841913ca125c062894b02d60e7c933875e818b05ec065806b13aa25f406285f7003a17c400b81c701ee3f6c2728a1d0d9213d20ccc0cb00d627540bd807b12fa03144fa83b9003a005c22395f701ee56a45058fd9294a0f0445089e510ea127a062c0d501ba108c4a5407b93ea032c03589d502f6066450a80c513ca24ac065855f00f6228443a849900d627541d0849f929605ec065801d002e25f407b80dd280a3f6c2718a1c87430e549a9953d12fa03541d086a90d624cfc51440c5833228544fa80c5141616ecb318963034612642d4892b0abe109403d88a310da0ddc0e080b72ee6289a062ca27033228544fa80c50aee1ef43549689145103164fa83c1077217dc2f4813f0fd6258c35280c4833327d41dc85f70bd25bfca898a2703be258c35289e5018e282a0bdc06b13aa06640ef837702f6068c2db83a38042535a0ccc9150196066406d897c8333007400b80f103310e8651385ab279e228443a83a2833306644a5891502f624ac50a80cb094e01ac4ea8a270b564f3c450887507421aa41d1d52913ea16f426b8791093d0e86a9e8fdf12fa0e8c3588a28833305ec065806b13aa066450a42db82c2036425385232ea5066648a892b033228a43de8a268333068c25385cb0f2252c42d293cf114255e4bcc86a907420b6a0bdc91500d6275406583b902f6252caf88a15094e56a450594a5114255e4bcc819905b726ec1c5897c83331aa41d08a290d6225f20bdc06b2bee27520bbc5f70bf617fc2f885e90b9e0bca035c06b02ee289c0bd8a1503320b6c4a584a105d6127a250ca2709ce127e3de8a2885b70664035817702f6285451380cb077200840cd87bd14520b6c49595a9093e2b3c50589bb070205948d342db833205dc0358a2702f628542d580cb0abe0b6c4dd9431254622842e8807b094e27d4b1e891485b701ac0bb817b142a289c06587bd1452071c00e8017073625f407b861a833301ac0bb817b0bee17ec2ff85f10bd253d20bdd5f100d605dc065800f003a005c495817b05b649d44f281992a42252ca888915013203bc03a828d81b23b220ccc0cb02ee01ac0bd8a1d05b649d44f284a10b6e171c1a085f70bf613ec2f88a290d8a1e5cb1486ab2ab206644a58161224a0a3426d891485b705dc03581df141616dc51380cb0bee17a44fa869d143a1a2c1dc94152dda279416d83c10daa49520bdc5b700d605dc0658567277a4db4a6a817b13c9127e253849f122a58744f2458f8f0a146a293c71d140d11ee3dc8a1a85d7007400b860685871f1c48c41dd873a4f120a1c6a92ea901fe3dc89f880d705dc1a084fb00d6185403f85c70b6e53549de81432c5207740d896e5301907760ef94d5001e008416481dd02ba06ea0eec5fb0bd21cc400785f7003a0dec11a86a5133a4b248be8052828716dc2eb85390bb24ef4a6a800f003a07740a182c30dea0e9c06987af0b4207020a1c34103ba0e6c01085fb05d217dc00e82370bf617a40ef873129aa003c2fb9789133a050c35292c922fa11cc4a941dd8b6e175c29c85d90f6a025637a83b080ff18f450c878900d624a430a8095033605dc1a080cb0b8218349cc880b101e204c424887b03ba27c4212807f0b62281c28d858f2c5624342938569059a278424b92ed05d611ea0eec1dd00a6599c4bb463d8c7a02543e389bf2a12) (ReplayFast.packedGroup 6 0x13967da916f04be49220a6c14d09ca451411f913289cb0944122919c85370a6c60c44c9ae46035cbb4428f89ca25dc14797fd12f90a3e264806b09d613441de83bb003a005c14789850d7e124c187839d01d913ae2648423130a0a3e272828f12ed139603584c9099a5c5c4c293d712fa1ee44c044c992f2260427288e3099113963e2897c899313244bc43c787fa0f1a271c6f92d55138637a952a89bf00b48cb44db870260521ebc3df07ad07462d881d080fb16b403e41778ac605da26bc39526c10cfe1ce833e89ab05bc33e44c78eb62b5a250c37714c9127e3a88a9e874700741d1449984da4b42026c6730099044e08996e887430ef41d0447fac4601aa23dc2712e7111e60599700888f02cc34144378b722322211d34d00d51076b05806a882f4e6c0354201999608020c3c563030d102633f86cc87cf58f426343d78aaa14321e7c5c90a790ebe27d9628875316b4a6243a380364b021d0d77500d50e7e7e793eb21850e469b48a3c871b178c2f78753079d0d560cd949702a70e140a9413b86aa04ec95c438ba2ba1dac8b14363aefa53ca193c25304b23d12191c5b92ed50c86275962f09dd0c568af82591ec50bae8ff832324490b6e2f283268587413c798905b04b2014a148c499158d069e9f5822f034e076a0e4c37b27d60722146c71f228d07de79c8f4305e23cda0e8c49d13690726be4837b074e013c9f595892a9905ee17c852e81df445487890d3182642f2065c39501ce54f2062c527143102262dc977680f7155c27985c107be0f9a035c06b00f605ec04480c5019611ec50c40cb818a1f1c2c04089839201ac044807b0ec207dc06595692c5604fc2b489dd0f8e27dc49689a10b524f3c9a5975a819701ec0fb817b00d607442fd807b0ec217a4398808903ee071c065801d002e03bc146841705850a36437807a83ef05ec035837700f617ec0108a190f72286c1cb92f525f507262be81c883a31f1c3e081f72d3e28b20e4c06b02f602240e3807b0196007400b80ef039217ec3b085e9301e1cc44378416839324643e3890c82f757c403d876103be01ac2db837703460e8a0bbc4a3284501ae03d806b02ee27343e389d882ef05dc9de81770396022403d806b019657c44e1890309460474492417780d6274403d87c513b102260bb806b02f602244e685b7033a173427d8518811305ec0bb807b011228643dc936314350226044935102ed05ee0bb807b0f8e01ac4ec807b0f821f1c9b18a2c82ef01ec295806b127a01ec2db967309bd01ee03d88e302ee01ec03589cd02f64c3c50d417b8bf617fc2f485f70be205dc28981d102ee01ac4e681c90f0e05ec4a380cb051a0df41c98977136603740b2874b11e21ea2146c17703a201ac4e683770f4a05ec4a380cb0bee00742f88017075e03bc48680d912ee1b3c1c8902683a305dc06586b112ed07260bb8a188353000c872417b80f6238c0bb806b139a0e540d4817b003a005c07881da82f705dc03d806b019617dc2f8817b139a06a4afb8395261e4cb44948a1b136625dc36786b1071a489c19a899482f715c42ea817b039217a42fb85710baa5ed434e80cb077217c4a9086c5144a28b4a8984092c3e1a2c92b41c9aa4227e20bdc5710baa5ed403580cb0bee17c43d286c502f627cc3dd89f682f75ed40e8817b051a07244e887bb13b10a364bc87bb1301074624a93d6839317a42fb85710baa5ed434e8315039213849eb41c9839226dc3dd89be83930ee41c681c908f21e143c384d70b660e5450683c1249907264f189e7072a1a2c927417b8d5658820bbc07b019617dc2f8817b039205dc0e8828d05220b6c21b86cf073e17c400b8203086e16a424c850113d2156c4c285f7003a29dc2e888a110ea421c06a82a9055e553485a82c504650b6e14884370b9e17dc2fd85ff0be217a4bca429180d6276c1ce85df061d0a36035828d0f7a2762146c1c902ee1ef42fd85ff0bd2173c2fb85f105e60e54b4d8a2283a301ac4e281d1086e27e20e8c06b138a032c2fb85f10f4a1b3c4b886b1072a0e7c88b8971071a26aa0bbc17b0b9e17dc2fd85ff0be217a40e8817705e627ca0bbc07b03a2173c2fb85fb0bfe17c42f482f302ee01ac98789d082ef032c1488177144a1264146897883a307240bd807b00d6032c28089dd06c60b6c0e8893d2f422544358893483a3032c035807b02f6072428089dd06c61404175930f061e5d544e1896d06fa269c1ef855b01ba55dc0e842eb85d6276c146896c85d70ddc9be42db8a020b6c190838b0ab629dc17587bd13ed0e2e28097a113d20a344b743218a020c821b1c50100d6032c354838b05b50c864a08a77127d0bae4fc87510f2211fa16dc9c51386156c97688750a6107260bd807b00d6032c16d82eb064207241c589c513b224f42d487bd06c50e2e98785f70be21b3a0e4c4a70bee17ec2f885e90392253c4ec97a1145a0a3473f41c98f7a072449e97a112a107262d584a706c65e844fc898503925e644509819294a24bcc078a0e83930e2c4e0932713d2156c45d81c928650d8e25389c513b61d44a1788a13032227c49289c30cc6570a190c5cf00d617dc2fd85ff0be217a414985cf09da005c00e80ef01960b6c2fb85f1261e1b1419080d90ba50c8625385cf0bee17ec2ff85f10bd240b4179836314490bae19082eb00d6)) (q (ReplayFast.packedGroup 6 0x15f61158de10afa0b161628de48afb4d7c6b0839d2fd62d5c9b18d851a52556c19a82d10c7a334a2b3c22b1bc20b163e38de6845708ac5f18de72a42159a115c2c5045624246f388e31bca1f149de8de28457379c1158de311c61f146f2422b9bce08ac6ec97170acf37a43dc8566878b19941e2422b845604bc6d8422b81b205842e2856300ea128c1ef93fb11c637943b4822a823b128c08e456791c63792162d5f116ad09e63e28e14825304a413c916b04c23daa13cc25d04be3ec2094cfc122f2096c92141258d623c6a065c2ed0af9028606580e709a209e40508129058a1bbca60856f0252083c020812481cb46cc1509008814309e435d80cb01ce159c26880e50bd607a40f680a10a961f8421582cd252a1a9441b4129825200dc093458d849a3c3a248d07123d60bf48ec44038e1646ec201824522bd032e073856709a20b340948127006e0394065827981ce134424784910b3e1632072c0e700465544a1a80e48197134407382cd024e06cc2fe81e90bd61aec13c80cb25d2134407382cd024e04a4b23837b0372032405086a50a76153438395ab2f9a1df4239899b0d06267a1b5c59706d5149e42c884504a6149a42cc2ed05e256321f1cbaf07c62e7a422cf61228609648a94843ab0255fa3f1c2ed05e21f8a3fdc7f50ff5012601680488acf0ef42b3483d8b26165c05a483b87760ef4245806a906f014c27bc4f7106e20ec11e8257227920ee8a4824b225d20de27b94ab04ba597a2adc55b00a520d61dd83bd00d61344419c48b1aba111c24648198e063574ac881268a1b16b4286456787761f84035438790325a645d383871805156e2ad8833106a08fc2b348359066471c12a8f829067095c12c82411ef91f763ee904e904f0c2485947e189a212323afc7e10ebd08361068330904747648a6825323fd206e00190fe90335a645e6475f8ebe451240bc4ad07821122409ce3f0b452036001880f101a4392407c00321a5203611d90ae8e535794193c729064e42bc1288f568e53427cba38f4a8a5f14bc39441d7845e4fac05881d6901300ec1098bd30ef5201e11f906f20f20bc4838480584b2466a400c80120c646f417e91a49003200483682ef2361200618482f120c11ff617887f88ff741ac82f82591e651fe68d18f8704b2475a3fbc2411f891fd63fa823f049a41da3facf3504823d023f8c8310bce5b423f5c231045e1794966453dad42145a298c7832f824b2228bc53d0a61118623085168fd3482c91282f124a11f9e3aa938706651ca639487e704be32c23f3cf5f048e3dda3f0d6110fc11f8e7b8823f22811f86899824122bd1f763ae824120b51f563ea87dd1c710606b5781808fbb1f741298e9f05da3aaa3eece9505da3a4a3ead5e30faa1f6e74382591ce51f56176825f1d3d1f3ebeb85a28f9b1f343e7907105f247623e7c30505da41ba3e6d14520fe413a3dac2f11ce91ea61828e388f430c548a2479d84b2457a3c1c5e50bce4f2411a477383365caca18476f8c4e524a307c76f0c1e41f23b7c2ed05de415a3b3c24720ed1d7eb07919c8ebb41ac82f825320991d6621283a88e9b449c88f83f722451d2687f90a300a6000c12f92b11e991d1e3e4977a807b4e0c01e415d91ba57c40ae473f8bde4b5239ec2cd2e511cde0ce93a88e57561c0c647298a5e45248d082451f1d06ae1198447046206ac2d14365869e0d94b6447279a123322392c7250e4e44dc1268f668e4f097c1238f7e8e4b3edc8b98245239d1c2e201824d04be44ca37dd1bd0ed646e2376c6ed0df64784176914a8df70c1c17891428de33e241788f908ddb47ac8a282fb23b11bae2ba875127590f16a1582c9078a1e02374d43d0ef51b8e05680f08dbf1f8c3f480bc8dbb172c2e486ca8daf5f0c3bc46cd8f8e32b2362c0530d87000c7ab90d3048a42ba360c05f11a509fe311827f10611ade35b8b688ca31f2432846b78f8a2daa33ed58f0cfa2ec2359d3ef0d3e188ca6c46958f92351a348c78d0f1e4cdcaa1468b93361a0e3e389928cfb0e041c28c9a8ccf4f94a4246638f8e2f02329d55d1a8d19463e38d4c8c9f387402e937917f9191e5e087c71779190e1dd806b083a143c35f849289ab0e6c26a463d86fe47e230dc60726b5186629d8607270d18563c6830f2c5a127cafa460f860a453a26ac4d5159e4bfc1d8813704120632045c385011518366a787cb1aa5181e30c87808bbf0a8415491948bb7460c15791ee8bab5cfc35143d189fe0f422e9c4c308564c449d745b38af24d6a134c26900a51696316864689bf0ff426f45818dde19cc36442838506014a2bec31d130d15ce2b98e85049639ba2b9c25d04863a422b8c5332d5115a631795cb10a21ada2b3c23d1f65157e11c824110623cca2adc55b0abe3ddc1258f8c8abf0984126919e8ab73e3c8d0824923d914f6b9794cb047e46ea298d72f23cd14be297825104b208fc89e452f8a5a3db411d8f828a5b09041298f5c8a57094412c8e848a4f0c1c8d445238c3e5f0a290c5e30bca1b1a28cc4b9097a36d2289c4f92d25143e00b801d01d914362aa93768a0316f4a2644b58a0212d42588aac8a032a9c25e8db285ff16f423642f785ee0bfc8419055060e423a27dcd410782348a27acd452a96351a275c46b09e10bfe17b908305fe0c0c82e4361860a41921afc36106bd) (ReplayFast.packedGroup 6 0x4d7c10386570cc20f3401f85910816045c17b8362924f24741d9890b123f1b7c48f492592461f2c3e28adc92475dfc56d47138e2652e467947138f961c4a490c3b3123f0af42b7491dac2e196c1d982bd00a6132c36f96892bc918d631a848c923712ec25a405580a2015447e947d0dc51b86370923f0db648f2370c6e10dca490a485c90b24821b4c91f490b8db21b8492443a38b7a070c1d1859b032d23fe2e1956127d5107e969841e87ef0fdc47f436191961b8c47b82a106c1241e0d18571120b1e0436b854507d11b5e29f86d681ff3c5476380ff1d99233e467918e91a7234c91c48ff87fe3c4a47cc8ff11f10fde1fb83f91e2d0396072918885570aac478460b8c0a182c8b648ed91da490a481c2770edd23fe47f8ff1053e3fda47fc2ab054a460247ecef51e32091c77e48f9a02e463415091be91ef44d489682a11fd12346468923e887f49148e282a92039018e0318f74887b10f491f843f1f6523d6289873891e7407c794825f1fd123c68b2923304be3eaa2e1c0630b86097c92482af203d1f463d787d12f891ece93b97c50f65159ebd085668917122c8c948cb9196464a476d16b048e4712472c4c917591b8e80f86719fd2091c7fb42ad9dfa3c6c1548ecc854f19c485d42a385460a9c8ca829f23910a8e8df923505464632153c2ad054e460221fc43f2471170e8b782af1fd1122e7ba825f2259018e7da82af1e51017e22393eb015a1b8c02f806309164d440794287850e170a220d23f22d2097c7d7443da46e110421e8fac91b360044dc48d5a31e3bdc0818ff08dc71b8c076848b0a964d422efc5df232a46041548ff08bbf23542ef82a3204123568e482af1fed234e8b38247238123468e1824722d1233e92082af2035232e8968247230123263dc8be8918f1cb497e48c591ba1ce2460c239046108de1d19797046d0e361c6877a917f291c52287bd147d10261af840891774f8493c46338c661b3a459d64b0e0d0b7626382dc915f178c36748ad843218dc02d48a78aae51e244ccded1bd61f1c6f7489795ca2b8c3de8ad88fa71dbc3bd463b99e233ec3de8cfc80f3009c03c455b8a6e14e431d949c852f0a5c8ca829520410a16142855a8b0b564c2c28ae68deb33e467887c719f519b63bd943f0ea21e3423e4477a442487c8c49009243619b423b465babd65fbcae48e2c853b2b8c56c87c715c10a5e14b829d1fe1121e31c8202835716f40cb41758ce61bbc133847103561e44290869e822b045437a84870f2a4d7432d817526611b7e33f8264817b009c07d80bc84cb0994a5b40bdab961f4c05e409d804e027436f97dc896f12dc28cc4b30a310a461488aba896f12dc2589668896f2aec25b8aa6912308e406944ad895a2ae2447caf3095e2bc243fca7301ba2ada20ac1470ab2105243dcaf315ee0f0457848799bee362c1c48be890cf1a343498df09007000c07746b58d6a30323eec5e725891d9e34087968ebb08e423792b70e4d08ee3ee875d04761d9a2b1c003209108a603a856310ce200c114486f80064432431d159048a46ca2eed10d0bba4292430c03f00721cf242fc2591e991e76128879c90bb1c8ca688b7c90b745bc7da824523910836349947a82df05bc3aa9467251e08349e1442181ae1082114d3f9045121463c387891b551ad660787c5181119c688782a3219118be33880510c5e0a8c0fd88510d69216611c823b047e4294a4a8f4e8d7356647d8461980121862194d6fb06524bb2205c40b0cd51866217944c84f709ec02944678682119a2b4c569210914b612c852c878f18241e344e1823213821eac59107a915362a68618874700441d141598ada0562300c6bd0d721afc03586008f2b04649c043b7876e1dea05cc02701711de61f7981282bf15640af4083ac7a020a0b3c62702cd144630f85108ad31d847864101a30a4014157920681fb3c84788810101f911de23b82af0ad10b0698082c08e5f5e945d580db17e10cc60378052858b0eec1de82c483ff48848d982a9201105e60bc81ff066119662b5872f0cb21de2191c56b2f5505660ac83228d071a0c02943e98ea64d2494293ec81c30cb43ca928526920fa2050c0e1014120de6d38cc50d5e364a3f9c48d00d50bae175918a8d574b3c34f469b8d36014a2bbc6ab0aed06960d280a08fc30f0486645dd84be3d3a000c5dd2a5a00023b4c01104051c2e6088bb68ba716d42e946e783d607a410b46bb8d1e1a346f9427184e211c22edc5db20051a66228845d0b450a0e2978282808718ac0214643877a190a1e1c3c30fad032e7ff80cb1fcd1a5e9a0943e8d23464436d9192821f01d4251810e82db05b40ca408b8336022a341ca530d1e384a31ed66f09d910163bd874f0e710e3e25d856300ea0364202838e87234dfc35880db0721186e3dc8e14880b1b5425d83df147a21e443e88670fe61014373810e8afb035c66e43ed8d220fb22b3d7c5287d112e1cd844a893f088c4074493820e436a1b8c78b0f12386a1a0c6970d310b16249806a84570b146f4822b1bc21ef46f342c5845637841a08d85261e0b121a0c57d17c6159c6f2834116ae58b44f789ed093e106c1cd8d611bce4c7c69443418afa2f8c2b38de50ea2379c3c4834113de27b4694931f06e235841cd97550f621e34b5a86372682186cb5f82cf19a6066c1c295372d09))) (q (q (ReplayFast.packedGroup 6 0x1b47a74237aa4e54c20fdcadf15b21eec56e41e781864a2ca2341e18e1a59c2054c0a90fa104a66e68dcf0f8e372a080c7bd1a4903fe0808ee681eb03d407f41159a8e0ce4596410987fa079c08641019e9e03ec7ea40f581ea3ebc07d901a81eb04240818f2880b3016446640e1852e176a03cc05100f102f638986f48137111c36592f71aba18d2047c30f261e5622031c5950fb100de2ca9410806b040432d402b8766585c01a802b006e018c10582050dc2023c3bd82870c6e19fc97b875105ba1e0415f8575300e16f411b834708d5018e01b80350766045401b802b006a585c1d98287057a0b1c029848b00c619fcac494c10022002404d930f0d8d026e3a9863122c2570c04c821a80c7014c71e8287011e242c27282150cd21b4c2788eb11f663c6421c81ab013602b405e88f280ab16f4b8f4037876600dc10280372c2e00ac01a83b3050e082c15e808f05ba5e8a01bc3b3058e585c015803507660af401b82110dc2023c080871300c60154ac494c12912034698680192c99018ea9593810b7a4e9a01bd61707660af4029802b006a0a1c24581010e2600dcac48d5d01c100ae1d982c700c60ecc1059617006a081414381fb0ef61d8410482bd00a638f409480d100560b742b3402b850e00acbd184e481a3111c2de83a308da11bc1a38625081a2a5c8b086d70c721da40d5402b8c1618ac32288b7102a034407a8fb31eca3e7c76386930d1207840158a211c5a225418282ed0f4e1c2479d8f9515a623c20fdc2bd0cb60b7426387d12d1202a631c8769045d018e03180a9006a0ecc08ac2bd04221dec66081ba81eb225c05d80d080c70ecc16380a9006a585c1d98063057a084402986dd0cb60a7407a8899022a562426383a32912539c98641158216014a07ac0bb1f663ec4acc86931c51018e05480352c2e0ecc15e820f00a6196c14e86f50f4a5a2403180bb113216f4bc081e9037606249a180450b42068493f86290f5e08bc34295a080c73ed47ba80631d8e18bc9f58f7c815300d405480f50b7a0a2414395612b1103d61d982c7006a0a1c05483b32c2e03d433f81ed057a014cac494c11aba4c3c250801d11e6148431d88972692035c5f28035050e07b4b0b811504361e042b598070aea4fc421e4115806a585ca1e8669118e13c446f843c81eb00d41449617006a0a1c05480532b123574245865b0dea03861cb82ab11e502a60548035051103466f58def0f7a37c2054c035050e02a4b0b83b300a6122c2b3863b11fe170c2de82c700be4fac05684f1094254d4334821a815300d41449617006a0a1c029848b0cb61bd401bd68927d6170a01ac3b301c208141d9803501a2038410887d3076603841088037011e1b8408a86df0151015602a8690806f0ecc070821103d200d406180d10b7a585c01b80f50cb653a43bd8265088e579431385f7120d03d636f968910a500de01a80d1006d03861d980e103f603d436f820b011d07ee07081eb006a030c06885bd2c2e0ecc07a86df04ca111caf292890bca17dc0d196890ae2082c482865a82835c649af836681c300d406180d10b7a0ecc07080f50dbe5794944814103464a6c75886d31d6907ce3a38b730f762dd208bc1170f96552a08bc6951aa504060808e2f1c4a1eec71141018f7e1f2c3e28e2681c300d406883b301c2045c02940e1876600d406480d12c2e030c2de80f503da099422395e5251217942fb81a32d1215c431d865b112e241425082150cd20eb40f6839306ba017408086c101e617240708e8d1d4a0c7474d410182020f3c27788d5063a11da07ac03501a215ba047c08f01e9050675986d31d6d03d692186d3248900d61d982c7076600d413b826b006d02a6348871300ab4c6c36d91c70542407a01bc86f00a500d6b0b83b3006a00dc08f84f100aa02a427086df0c6e0af41058053178e23b415186e304061dc454b935f12461c4c06b980317fd02a602a83b3006e047cb0b84ed09e200d415e820b06c6014c476808f8daa1b6c9244055876600dc08f961709e200d402a84e10dbe18dc15e820b00a62f1c47682a30dc6080c3b88a9726be03d202ac3b3006e047cb0b84ed09e200d415e820b06c6014c5e388ed05461dc402a8a97090e458202ad61719f237b432d8e292d121a4cab78da2806f00d41d98055058e00da02ac20b0dc100de1d9891f076600d401b82bd0416082420f80530ef6602426582652d6617942fa803f0097582439c40378766585c15e80530cb65a24af284ca806b0ecc15e808f0ec2585c1d980530096046c01b980b301a2f1cb5980d324fe085446580a301520a8c47680550c1618b40a0980709e213b4208863d0f020fbc2e4853f0ea61d4432486c7116a22dc940881d102a58ec0fd803506c207cc47b414191da182c96988cb0ec22344370848d155205048b085df0f5a23e2025c3b3058e014c04796170766086c33484f100960f9448586df11a223f446983f909690f96c06980b0766585c047821b0caa19a4278865f00a6132c36f844700be1a5c247863b1552233a151d1b3243e091c8ac408fac2e0ecc48e89270e260af4029808f022f1b7c265408f823e0af45e384ed09e20d8c15185df01465b54069839d011e045a1b1c2bd07ca0994b5995e50862128492c4117823e0af45e384ed0b9213c415185df01465b5410d80d30d82) (ReplayFast.packedGroup 6 0x109c200807300e20f0a0a1ca5915662a945658ae302c207e453e40ff91ba238c48493e30a760ddc9af952124f2601497480ff2a322a3c5518481153103fe57396db01fd043e2da85d90986125446e837b11c60ddca6a927506da0764a90810f02ee0ccc3e28b6b169e2d9457d8b31168a2c442d7872301b21e2434687a311c24a8c43a97df147a050c59c4333aa422d4457e8b6716fa014c5998b4701b2210459d97550d5228f443e882f05622c820bbcb7916ee2d8c5978b4d16862c3c57c80d926f20174baa86a9147a21f441782b11639043ea9088e311ba4f8c29c837b02ee043c19941ff8d1a5382087c7c503fe05841c883e300ea4cbc6fd810f19010f8e6df8dc7285e2204a0943919a4230ac0878d3883ff1cd42b481ff17f22f0477881472e1e412a087c2bb021d0ccea9088dd0666385c1f781471aa50cce39a85510a720ccc1c7833b030a0474b819102830b37046e4942f028e1ffc0c2438f9a46047469d43338e6a15a45e1833b220505dea9088dd11c60ccc1c78e11180a380c6e681771a990e3e1c7816107220cec9898df9023a37121c8cd37023a347a1c7cbd9177e2fdc03a833b30210cce21f8c0683b3238ca6a81d9041308241f88b7d0f762dfa104c3f116ed07662da85d90986535493a93e30a7614e446e837b11c60ddc1c881d900a60aec10483330f8a1eec6ea838f1c150cce19984311ba50cce3df83bf023a375a104c735081615a4206807521d20fdc77883a70412446419983e28573360c6d4811d1b2107661bd8377033a076493c83a7009e035415c86cb073e439c02982230d5a20da1c8c73506f60ddc60b8053087a0e6421f839108ae116e1df8e0288af1844405864b2a1e1ee408e8dd08723368c6c783911b0110fe6e78e29023a38121ccc399180910f60ce81d9074e013c15a90e88863302c1c78e08821f0364251942f021d107e06c841f021d057e0cd833b02bd05de0a38176821f1fb4087441faaf21e9c9e9440d97e61eec5fa440b97ba1eec5ef43f785721abc25f43f187e21f143dc8b7a87e32e043df8b7887df374c704817718150f965748ae70f762b821e7c7bb1aa90f1e6028c0b0f7630321dfc3bf0f721f1470343bf9c0a1efc70643a38f7e1f14607439998121ee46034391823a235a1b1c7c50f7e375a18ec7410721028e2d780a2857b03249da82bd0b3e001c28042dd8b6e4f7415242bda76a167c9dd800d0a010ab63c5834a855329645fd8bdd17d22fcc2ab80bb01c90a9e29e814c854b0674152801711dd0a960ce88ef06c6001c00a805711750a5e254930284fb5b6c13e4005800a3d5a13ecb33066e2cea136cee509263d32122cd510f72353a0ffcbdb00ea295a0e8c7452755050638e822a82071594b4040ff8e6a2a6c5c18a91077e2a9207ac87303a103962d683f081c30a3469740a38b6208aa033c003225500c6762858d1df500ae1d982c90062019c1d9806100560b1c15e80e1006a3084101975507361d6c33995bf0d9212243d885950baa028c0a040e18fba082c030877b05124fbc2f682030eaa11f2033c03100ce08241d940a98bc60aa2033c3b30592039403380310766081410582f5005602f401a829d057a5d54b4480530d4602a4156843f03fe03843b880f481cb0ecc1648031076600ac1448067058a07ac07f80e50bda0a9a07fc76100ce00c41d9820504160bd401582a103f60af402986a304da0ab421f80e101eb117c13e829681c310e407a84570489019e01883b304160bd401586730c6e1bbc2c086c7073202f414e82bd0d3e1a8c16e8621085649ec07f831d00ce5bbc1cd810301c2470c80d82a52461040e80e8f17020648f207fc3b300561bbc1cc82f501fe0a721b4c1a306d10e66015867307661bbc14482a6848b07fc156885b048a1dc436a810886c30a4456c431d88be13c2154c5ed0d4909b633c826c852f10e42318109048909f614b86d524810916122923a84db0a2434f4245a0320aa48e041759fee09147f44129805a0f1a08bc0c90d4903961448696806309b401840e18dca0fdc094403180560ecc0ba827d0fba0384339869f0bd200c42f586e90c46013436f831d04360eb405e87dd073a0e5c1cd811305c64c6c07286b30ee2045c6a6417587660c7401580e10ce60af402986a30d3e178c3118581085605d41b0848d2b8209aa1b0c02b07660af407086730d3e0c7402986230a924c341b041758b96116c13581752b1214fc9864361ac8a09aa18ec31d076504e609c92e883f707ec44b431d84da00ac07086730a420a9e15e869e84db00ac07086ef0765099e1dd83bd0fe5038601582a7063a5a2494c8361054e00ac33c831d04ce5a24118826d03da0b1407082190c2e4dc43d7878d287a02f2133c31d00560a9c33c82672d1208c218ec02b054e0d8424c831d054e00acae082c504ce0d8433c81ed006a1f749f786e886c300ac153836104da188c966818a86c70044a64436185920c7610c831d07650d763dd8d4a863b00ac30b82a70cf21be4133869e8557288c1cc8a1283f70aac3e181fa86031b54317429d924a0a7215fd52516e10a9e1d9802b05920afc15e8301054e02f2180d43f051219d434f42bf85920a9c15042ab95d61f240fd42a18c760a843e18300854333dc3e48d02852f1b9436c92448513187cc154277a2d63ec412291c484d7)) (q (ReplayFast.packedGroup 6 0x5484af8808b01b2019a0afcb5b0f8a2d62070c533032e5f1494e40d984561c74070408b9bde33645f48b5d1b72022c6c5407786f6014c0379717277a4f5424a88dd11c61cd4a908377025e57c4038836d00ee24245c180d902be05dc51d8a35145e040c51b417782be1a4c48485ad170605dc0ff8147082a221447387a30b121e241d48a9c83ff2a0c5408103150d057e5c1815f15cd05de48482a9149629440ff8a4c81b303cc51c8a85149e2af443f833b202901de0379717277a548407993d5092a2374471873506f60ddc09795f100e20a3405d817706660e440518693030a0ae45a08b6b16c21e240cd94d101b2392c03b42b9abe204bc03788dd11c64f5424a80bb06f60ddc1998693030a01c40519521072213cc0a1872128f62cf45a48789033601da0c2cb31164e5a345954177851a01bcb8b93bd2a424f8c29c80f327aa125446e88e30e6a15441bd8377025e57c4038836d062e05840bb80a30d26061415c83290e3e134c1aa8cea86533f84198857c8573237403880a311c657c40a18721079106161c7878903360d5428d8ca282ef05840379717277a54849f1853901e61b449ea849511ba238c39a855106ee04bc2db80e505721324194833b02ee066c7f081851bfa1d8c3334317817603cc39a856905520dc4349831717ae2fb45d2807501b63b4c9fb8f2c862f051ca3d93e7084a2f52146c06f2e2e4ef4a9080f311ba238c39a8377025e57c4038822b062e0a345ae8b5b15e62cfc5aa8b1910ba4de406c8385166a0e6c814428d80e257c40379521277a04bc4719717062e237411580f30e6a0f0c0b083d701460a341e497a51fc10f5e03895f100de54849de812f11c65c5c18b88dd045603cc39a80e509921c847f043c38e6a15a45f38be117460cec06d901480fb190403e407b80f601f21c8cafb15ea2bdc447887b15de1c84453438f9a2a343c08e8d0c86e32f045dd8bb9176a1c2c2b285ad00ea4e7a18bc3171a5d0cc606c942f084a2384a0387850f450ca60b08d411a76345c2d6842501b2066c2c7940680f71d9403d43179a362edc5428b29023a349a16ed3292fbd0b5e1e0855507be0ca2154cafd14b22f746058075055108a61e085ad045109e6ac487b280df238c037420d884a0f7c24b888d10d611120c3cdd50f763732037c36d00e201bc0c395f1025e0dec46e8053041a37d45748b7f1c3235546ea93bd2bf2051c71583d71c150836af88279277a57e416b820d0f0e16c43dd86931c22353460b8b7705b31e8c9d09412841b2df41068e1685af37cc3dd8dec84f32af45218a8f15ce2e0c48485ad0f0e538a114c3df118508366a981471c12374c2bb8e28830f01bc038836d2be216dc097837706f6176446e8b4b092a014c10693bd2bf20fc41df8187045209e470d422984521f146d38df11aa237442408103017e1ad2114cd571bae38b40878df6830f1ee43df814b1b9e353c7098c17030d0836a8c8b831212536c0af87b91582291c5498ab5159a07fe34981d9828e1d620afc90916962afc5488a452e4a2acc0af8aca830f0f040afc42528f2051c19d83a904be0c5a087c14707ad040e212850681eb1a3c98b406f91ba57c408180f500e204bc9f1837706f61544428810f00a6050c5b58e191a7e371c6ca806f00ea2fe40b0819b28520e24990414381761a4c2db85d9092a0dec09780f900e2050c39a815f03664fdca2e81870e4653f20c3c6031a41057e39a8f5b1eae1c8cade94771a4101be9f1853b06f60ddc07c807100dd050e598885d28f62d3a087cdf516b608ac6978d89282612044408d6525464d7ca148be6820703d4072d5f100e237cc5be8e171aa616dc097837b028e15642ec8dd300a6142424a8075078202ec44380e510e2382422484cd0d7638a207ad5f1021e0db40a181031c3616dc1bb837b0b62350c3e28d99190a38541b8869329b61e8c07a8dfe8207050c087855702061c743e285b7025e0dec2ec8053092a02ec349947b16a634946e8814729b64f9c2128dc28207043c0a180711702355c09793e306f60cec0a381031bae14ec029888b00ea057c3ef96cd181d050e07c80710f721efc0a18b6d1c2616dc09793e306f6536c6e4853b00a637f403a815f023a0aa20a1c7bf0f72043c2ab85b7025e0dec2ec8053092a02ec0a1817707e22d44b4194db078251e45b3417782c24e4c6a794db071d050e2db87bf0f7205dc57e83f129b6050a0bbc10f06f6014c05d93e30a7604bc2db855700e2057c1cc8bdd29b601d40728bf282bf0dec1bb80f900df498493c83a727d601ba087c0710456043c0af8df716be028c38e8161079234ca0afc10f038e01c411583770f722d746988d8b10f2057a087c0710456043c5f58df716be4d7c1bb8d671a6612046c6414b8f721efc6f74143a7c614ec1bd80f900e24d7c16e926124f20e9c0a5826d0f7209f2087c07111924f8c29d837b06ee03e4038926124f20e9c9f5833081ff08a43f780752df901ce05d820c80e357c4a8885b524ea535447185d9092a130c0878071148629043e28a4480e323744718b8312124f8c2a8837b06ee0db407f81430b5e01c45708a8f154629aca09878903fd01c646e8b8312121f142d784f3151a2b1c5508aaf121e244452a833b028e504c2e083df02c253ec1f98881110e0b6416b87430eca24ec43481870852) (ReplayFast.packedGroup 6 0xfdc20e806b0b92003c2fb85e9027a014c16688350d4a102c96484f706ee1122149c06b0776528c51642678556099c47185f70bf60e84149879705d21bf41c886692ab216f427842e990761bcc19942938742005c010813d003a003c15595e704ce014c2fb85fb0bd2115c34f820b05264d7c1ce82e910050a4e15588e30525115e37e842287430e8422b87510a09115e1d0819d0bd20aac03585c9077a17dc2fd87970a2613621d0c2ab04ce238c23b8293827a014c00b8021003a003caf385f70bf617fc2f885e9051e190c34f849f05250aae133813d261e0e84c0685bd08ae17c42f485f711c617ec2ff82f30555115e03583b9077649cc377976687430ddc09e85f7003a11dc119839519c1099e09e800f004200742f4801704ce0e84069840b2bce0ddc9648456881704f4029800f0bd24b2429743af881621ba1d0c3af261e135c1d04445a59213da1d7c0170b7a0ee4133801d00d649cc2228021027a003caf3813d0352014a133c13d00d617242fb83bb003a17a400b86a50d3e16f4a51826701da067426b83ae88ef0b241c8446180ce507222bc5f7003a08cc1434449836206e41d7426780d611fc2628266874301ac1c884c507411116147813d00a60ad415b8912887f286425989f6887b000c88690c910b24372218c51307e910a6c0481ba81c71cdc07142bd8b7a1374064873d0c32020494582bc884f092c7f24415882a3c8c1308fec882b097412d8f2a881b103412e825b1ead10367a28261215d043e09e83a70e52043a19dc33b207d102e0d4823d101d101605684472512168a135d30108c101b6036959504d510060f496f908e50fde1dc933b00d50ae615c84b7155a12b456c43f181ae337a15cc5190572372c2578dea86af205c1ab8508810f021c99143a5874a0eb21e3c3c71a910fbe18b84f487531954bc5416d880a1e02042c08502d908ae11583a887d31d4c2ba978487cb54641f2435d86ba35121ebc3d70f7636821f1c06707590f3603383b285af05540dd42bf85ae0afa043c157079a021a1ebc1771b35021e043927e85c30b84a8192e887930f246ce43cf879e354a1e4d7fb1b3d0f1eaaa8d46857f53dc6ce4237846e0afa1e1c13702b903ee07d8b6e87530ea46b743a3874635ba1d4c22b2ff10e8e6b987b91ae10e661cc83a3078d0e46287847e871f428417790a286e30dc460787c3180d0e365e187bd0f8e2f149878bc086f75df4987831686e31f243de8c0886770c1c81a43338be217dc363883a86630acc1ee407186621f1c0384331a8ae36a2115c05d0f9208aa194cd170f7a346216bc5cf29ee0b5c6d441a5834a1f1c0d287bd1af90c5e328860c83ff14e43ab92bc834b07fc6bf4171a8561994164805b0c4e4b2440480070406586a073d7e32acd028626880e70a9605c405040e781ce22f40d241038966040a16bc7bd1b55038629a80e083e7125c16b40fb8da207ca04ec0fb01390b7632a838c85b315549c5427984b209e2114c4970451074619c81d0857303e448d405581920152154c53f07d10a36159852684f3157c296422b8f9635ea106cda50f8636b20ffc7c11af507e699482ac83b308e414d857f064d069e0f68002832f069c8da4185874e430a0bbc7c90f7a369a0afc3810ee5054eac485668117066c04541438d1a5802087c3a71019040e2d480bb07b9039634985b10f4503661c0819b01ae0b74b33408b870a599a03ec19b02a65a1203dc279219501de357882d109901c63e58da480df22740e4406786f6014c1bd807100ee1a8c03788dd11c61cd41bb8067011601ec03e8693225501f6471952111ba04bcaf88b83182e15a4afc87c509a601f45b588dd11c604bc6e395f91bf605840fc8cea80fb1c8c69c81031a4101ee045806706f601c403b86a300de2374471873506ee04bcaf880d9028601ec5bc8b6716a22db403e8b7c80f701bc1bb837b11ba238c39a807700e21a8c033808b01b2050c097807b1ba638a46a98e17021e382203dc06f06ee0dec46e88e30e6a01dc03886a300ce022c06c814300f603920a1d3e30b6e171cafc8aa515c6038453e868f0446475a072c8e30e6a3504341815e80f701dc038812f27aa01bc46e952111c61254033808b01ca05841bb837b0d46036439a807b0d1e050c0afc33b245d050e691807d1a7501ee6e7807b1c0903965fd8a5917ba301c5e18c0b2bf219040a3939d17e5036647188dd2be22e0c06c968316f9036646e88e3182e1a3cafc95210ad24f5424a812f02c203646e98d531c2e076470440d991c6548446e85690b8a305c34795f927c6154409787632e0603646e48d9703f2305206cc4f30b5a1c8427d820d1a45022e033807100ee01bc47183772be20db4045815f11ba238c06c80a3045603946f68d891a5e1aec3c482d881cb548447188dd01ca08ac3e28d2d1b0e3354a098789033659fa072cbe50f8a2f9a045c06f00e201dca908377025e57c46f78be916ba36e46c58abf02c257e46ef81f919b1019e1bd807100ee1a8c9ea849511ba238c09795f1011602ec033869301ca06140bb86b7028651eca8641778e4653445b540e581f20dec7ab81b327ee5ae2033c08b0b8e16dc9f1837706f601dc03880e10d462374471873501ca019c60b876d0d1e43fa045c5c70b6e4f8c1bb837b00de01dc038812f01c21a8c46e88e30e6a)))) (q (q (q (ReplayFast.packedGroup 6 0x7bcb6381e904321b9c065813d00a617f42fc81ed003e003400d85eb002a4d6c33286692ca61ce434f80990b7614bc06481b32de908060f480cb005e07ac10c8067136223643328216834f06cc11d402f801e032c03385fd0bf2007c006801b0bd60e9c100802f0592085a017c00f0bd617f40d387392df2032cbe1813d00a60e9c2fc801f001a006c10081ed03d607bc16382c90d3e00bca448802805f003c2fc801f001a006c2f585fd040204f402981ed03d20914201802f06ee236c7534245827a014c0f481ef048a00bc1bb81b311b6183a122c1ed03d207bcac1831b0e4900be09e85fd0bf20ddc0d985bb2c1206c43cb802e834f0b2400780cb03de17e400f83a7001a006c2f585fd0402019c09e81eb0d3e085c0d387e905d6091418f9186834f04f40d38052848b07ac0f787e906360baa10bc9b100ba1f244de40cb875a032c10b824503da07a409e8053276213dc2f585f90d4a17f42f9801500560dd41b789d701920e5448b96d51cfe253406b82b51f9d091610b80cb027a014c015837506de285c4eb839714561f0c1648a1e842f032c2fe81e90bd607bc46294d8822f24044e584bd139d032e08b80cb00e604f402985f903da07a42f5899f0d3e13dc143811f0f8a1f244cd93d71325045e4b58117042e26241ca9564842f032c10b411791f6006c00a893701da035c0658073027a014c2fc81ed03d217ac4cf869f0d1a5972065c13d00a617e40f681e90bd6267c06582cd2762045c27b40cb827a014c0f4801b03de005447d896b056a09144c4956507260e5449b80ed01ae099c16480cb2001099e0f681e903d63fbc7f882431fc5091647d813d00a625ac15a81ed06e6088c164919e842f25ac09e8053044601cc4cf813d00a617e40f685eb22a907263e18d5680cb04f411881c903ae17b4032820283bf019c0e5d77d06ba3522070d2b72f8a10c4117407380e6351407088e3048a35320a0d3f71ea103860398d45027a077c5df81cb151a05046a680670b6e57c49f188dd025e4f54b398b2f1a7a347c08e8d37098603843ba8d2d2dc21f820efc0732a4235120e5c0731a8a0f8c0398d452a26347c46e8d3d2a2234b41e0813d02823534033839707361dd42db95f127c65b84b3280e1236d050603988e31a8903162db8067263901ce0628141151a0dec68980e900e62efa0a0c0c5027a014c6a7837b2efa0c5c2d58d1309aa5facad3878906e601745df87191952022c427884710222384bef87a301ca03743438d2d00aa34da062c0c5177e0dec09e80531a262cbc654807d1a9d03164cb977d062e01fea8f936f0ea21e343c7800f2ac501ce09e80531a9e0d54654406b84b644ea010c00f00ce11840dd815524fd007610e9787042d005e1b7802a801f099c03f8a2700e6099c0ef807f0bee17ec2ff85f10bd20bcc511807f00d6003c1de85f70bf600842ff83bb003a17a400b8325143204f4029974d294618042ae980d123210fc4fb86a5058a5a242d480bb01aa579c198840a80ff01ac00783bd0bee17ec01085ff077600742f48017018a1f1c3e2814114260c9409e80532e9a528c300890d301a27c4352968901761a4c4e695e700fd0506039826703bd031603982670bee17ec2ff85f10bd2031450e81df05e5031609e805304ce01ac00783bd0bee17ec01085ff077600742f48017055628543de8a292e9a528c3008915301a27d4352968901761a4caf389d500ff3e0c111828e80e704f403f80730bee17a420b94d50d3d01fe03f81411232031409e8053141a01cc2fd82670bd21cc41dc85f70d4a27dcc0680bb1f7a3f141e08ebd0396279a0a0c0732bf201aa062c07300d657e409e807300ce01ac1de85f7077617a406284cd29aa20cc352980d05920a12062c07f123204f40298267144e01cc2fb85e90d3e105c75e89f7301a02ec3b68fa680ff01fc17480c50f8a04f402980c50d1a17dc2f4869f00e6099c03583b90be2050426784190cd61d344f2414180e6105c0a0813d00a6019c133980d122a02ec3cd8fb285d301cc155c06b052713349ea407f852601cc133807f055627d43e289f2855701cc03584c327a901fe035971729aa099c03f89f4852701cc03385fb04ce17a4398806b077a17dc1dd84390526133409e80530d4a20cc34991d7249608f416491f6852717a421c85f70d3a01cc03385fb04ce1cc4035800f077a0eec00e813d00a62554925823323ae08f412491f71f8a568c069414184ce05044fa40c584ce161c50e4073827a014c2fd82670bd21cc403583b9001e0ef42fb80210bfe0eec00e85f1002e0bcc03980c5144e288c50683250f820a4cba688ab0c02034c35289f71232279cb4480bb0782579c7dc84570815031609e805304ce01ac1dc800f077a17dc1dd801d0bd21f1c3de8a0b143a28a4ba688ab294624544f280d313ea1a9405d8fba80e717c42ff85fb0bd217dc179826700d60ef41dd8a15140e28640628a13064a5d3445594a3084624344f089f1092a01ca133c26707ee0aac00785f7003a17a409e80530d420e44174823308890ba61c883330be217fc2fd82e90bd217dc17982ab04ce0fdc09e86a100a60ee4007802106ee06e40d9826f25920b9c4cc97cd0476485c17e917c87230b1c13343338556099c1fb85f70bd204f4350801d0466102a174c26700d6133c9eb42ab84ce) (ReplayFast.packedGroup 6 0x4c00c81732d4a188405e81fd0d9203b414e927b04c613542bd4263827a014c15a822300ce00d49aa859d2eaa1aa49af8143011e0db4561848508d202dc131882910560ac482090d686570cac197c37704e10cae1bb832f2146019c09e87dd2abe050c02981a706564504178830922625b44826432f801e019c01a813d0fba557c0a18c2100a60034b5084990c4609fc005869f29020b9433988012d12069c195c22301790c96a99834d27650c7e00785f5001a5e0c0ad804a863704f414d8052862b016c45680a909ba1c1210fc0912e6e1bdc10f42f381ce0f1a175d04d047e3cc2174c00f18421a7c2fc86730d2d0b1689f825b1f090aae1eb8d9e854f09e4b22806c852302c40c4428da2ea096c7df4279881a177211bc51701de090412686f08457217c86d40fb827a1faa069c0d301de0bbc13c905e81df20147bc40d38fea090412682ef1f11023e04780d306ee04f402987eb0005034e1bb808f027a03ec660876f01a61134410822b074e081419587eb01dd08ae09e80530fd6049a07dc44d011e034c115837701f6019c09e83b10236083c10886a7031a5ae43bd823726aa1d6c3c682052d6903ee1bb822b01a604f4047844d00ce046c353839b006a20242d996b901f508ae1bb808f01a61134115426784ce145a115c00f027a1fc441885e7001a497c37480670366069c14683a7040a1fa419580bd06fe08aa146c1a7006a04f402983b107361fac11582d104bd049e28b825f05de049a025c5f500965aea08dc11b051a47fc17e922e851b046c18482ef2431099e12f82f123ee3f1411f91d684bf477c7cd823f235d07be09e92e30c9906061778f9a824f1fd4835411ba1324204178908881a7023c226807301a6077c0c08143027a019c08d83a70422049a0a1c06707dd049e9c2877b1982595a08dc13d00a61fac08d87c91a6232b4b6b8d1681a704f404794930ede17942f3800f001a019c37483ee811f113409e805301a6023c0c0810f0761046e6a4958b0286329a037c377027a5f249af806e811f003c04783a7024e034c09e8073184a1134006806703be06cc0f78d490ca64e1430a845302362cb20f7c00f011e034c09e81b303be0e9c0938073184a113400683170f924e1430a8b3308a6046eb5b811b27ed023e09e8053089a023c361418183be019c1bd930f09e9023e06983a7027a019c0ef81811a92023c3294181827a0dec18b9589061d049e069813d089a01cc61290fe81f757a407d40d386ee04f409381ef04be0604974801900160b1c069418184be07bc093813d058e52cc00783a7001a019c17392b90bce17bca4081810069097e09e805304be1134406425f851a07be093813d279607ba128d52f2ca908c6af18e3a842f085c12f91f704a2085a0c0c1810ef5082e97c92ab134508062c187db1c7107be22681eb827a1b120c0c20b0fcd049e226813d00a6049c0c086c2834f01c41e44181824e113409e80530302485c3af82ef034d06062268127027a014c1d381b3030207ac826905120ae416c1a196611b0e1a346c541eb889a04f402980032b6d06060c082f9060a56dc12391a483030604123906305da4182093c12703d607bc09e92b7024e0804146826703d608bc11880b10bca17d447a42678a8e15141978266851b04f4af24267889a04f402988db0a85094e7408e830b45080609e82532b124fac95b82c7040107be09e95890e1e07bc3b34253827a1134029825303660c9a129c13d00a61f3412982672b6e096414682ef1cf200bc7b1428d9cea00bc7b04267827a014c82d8e4d04b200bcb2a42539cf639dc1778e4e848b04f4029884504ce0b0a093c3a703d604f495b844d00a60914093828d05220a3c3ea81b30f9a094cadb8e54852306c40d7823a851f168c2b885130a7e5f0c3038734851b06e40db823b8f9a094412995b72ca9049e0f58245027a4fac1d392b7089a014c11d87d5108a049c0db82c30f9a099e1778314824f04f4029844d074e08641b285a3081217942fa96bb035e080439c97cd0246049c2b584112679091609e97c484770e9c0f5813d256e113402981b1037209bc2f286812f86204a0f5c44d027a014c0f583a7032107ae09e844d00a607ac0c842199ce214ac71b42179f8a094c7c8419188e61bb40d9819083d7019c09e958908e606bc0f581ef006a1dec9c38215045e49ac1fa420180ce59bc31e801f215507be09e87b283d704f4ac492b700ce1ecc01a92fd25f215143b3851283230a34411879d1f520bec7b14117a2a245dc178915a819709fc0c896a0813320e48ec402fa56e029c0d881b90f9d007e017801f013212742538dea81330d84017cac5005e12942548ab8805f2b1455b84bd1bb5007e70082910966377200dce2906e6068c6d14015801e4a4445e815a801b032c033800d1326267c00a87c9059201ca00ac0cb00ce00344c9899f03d207ac10c80150cca1f240394015801a032c4cf80670d15003600a802f03d207ac10c80cb027a014c2fc81ed001a17ac0f78377003614bc42182a70d3e0b4419b866513a5006e065837703d207ac10c8067027a014c2fe81ed001a17ac0f781b9036611cc20097cd0cca19a49ed845908c6032482c921705a2045a00ac0cb005e04f402985fd03da07a400685eb03de080400a873308021bb40d988430fc60a9a00ac00f03d6)) (q (ReplayFast.packedGroup 6 0x1a9a0b1c23924bd050611c92c8824b09d40294111847208ba063c2390d4502fe11c86a480c308e411a405d847208ca00dc05d0036238c1f2805d11c6006c09e805300ce57c409793d511ba082424a8061073202fc26186a32dc2031c6e781111c2637bc1e0877901760502063c0c70f7237c44338dd127be3852063cded030e031c70840bf82de38a471581871c06101c20f4061a7c614ec47195f1041223749ea812f0b6e006c09e805300ce4d7c05f80c5054a498493c9351040e04fc027935d00c204947168e291b9e381418e8da4824b058c0928e2b1ba2381c70a83392cee170438e83f2824b1ee46d181871c060dcc03a812482df0efc08e951c82232de403a8dce80bb044402e8b6f1c3e04f4029807306ea00ac05f837717fa366c03e8cf080bb044402e81d7270600d42bc816e83af044426a805c82d704f41468052822301cc0658e1f027a014c1ba802a81970d2456c8e1f027a014c508836d06ee023c0398d9b05a233c41bf822301b20d145fe884b107e05ac5b78481022253b4707874b1c3a10dc710936f05ba032a0b5ce1f06ee366c09e805306922b6467880d917fa088c15a807305a20c649e388a502d60e9c70781d70e460d8a1a4c3191c3e04f4029801d16de0de41b68377011e01cc6cd82d109020cd43c48e0f01c62ff432784db03360e0421b8e210692213c174881100aa5f7c70080dd19e10de609e8e1f00a600ac1ba807286c7466cbf091a283cf0dbc1ba8da4819f033c0f34361853a4ae40bd4357800642ba1a6cb2506e62cca1a1d53b2b490d0609e805304a20b0a198c4dd0ad60cc2146c3730055038e006828c801f003c071433b801e2f22043c00f010d079e00781e6866f003c2ad4333801e119a154c00f05510cc600783c48657003c1a04321801e4d2218dc00f0dd10c36007872a85f3003c1f642f5801e106a175c00f0a15030600780c085b3003ca1b42bd801e1c5a01ec00f00790a36007927c8453003c9dd4133801e04ca10fc00f277d056e007815a83e7003cafa41ef801e50f20a5c00f288d052600794808247003c9454121801e4c1a065c00f268102be007927e815b003c94240a3801e4a1a011c00f0045020e006827f010603b2049c1bb2db24c049a140818126238ca8880811bea37dc3e2801a81035444049801b11c61eec04040938126006c033813d00a61a3c05180ad10ca02bc32082d907be4ef4afc83be815f019c00d8093027a014c34780a3015a219447180af2bf2382c11483df0daa0b62057c067027a014c34780ad10ee238c47587bb2bf23822056c86d0c960d5a051c01b11c623740518e1911ba238c3dd8e168147006c46e87bf0f8a386a049c01b2a260d8c9de951311c6061c6e9401baa26238c9de801b1ba2546c6e6401b815a237403395132a225b842db88e3277a028c6f684971c2204f402986a31c52024c349801b26d61d62051c0af0292028a057c8dd277a544405780ad1c5a37bc0f986b119f5028e09e805311ba4ef4a8880af015a028c38e80cb029637c2065c4250a1a0f0434993e8815f186c70940ada77a238cafc845a812738a46f68e1107821a4c91c40818f7e37ca030c73b0a424b6c2e94047a3d256248ce401d85ea0b1c0238081288606cc09e812300c20072023d4430126011c04781b3027a02b4065821e815b003c049808f008e510c006928b03660554146813d00a61934056852f015e20c2049c00f008e510c006928b0366055c217812101260af2090d443036e06cc0aa8157027a014c076843b08de4b0c1ec852f0bca07ba023c00f2886003494581b7035e06cc0aa815702a204f4166808f01da011c217843b0ae2513409091f0851b0b1cb0940af801e179c2f180912872510c0a882cd2da20a34b9d946702f25a2cb6993a50c9a0a140db80ae851b510c04882cd027a0074146944b0c990a36a2181b326f904662f5973280c71104146825d04c23da2023c00f001a16742d08063006e04640238023016a0d6cbe242b1a91200d210bc2172b1906960d283a285570de4362429d853a0aac18288268557440c18890a282f70aac0bd838e855740f481f82ed20690a7619d904a85030a0473c8ead05f63a5a140c2810f6a3a22140c2ed060e3a82131c37700ce34446a5838907062ef49af8d068133200404c81fc841b14fc2a292dc8417030c067800f27c24982076c37701d905ce3dd8c00829b1ea471a40ed81da04f43ee81732f06023c29182890d3e19e433b8675041a012c0a68463041508362b5813d011e16e41358583036614542a285c908d2458419082c706350536007813d01da0a24174806702ee1f740b997830ad6023c2dc826b0d3e19e40ef8053001a012c231814d074e0a041508223041a183c1c28371070d08368d2913305f2418a0a6c8430f9a053417682ef05d505ce09e80ed05120ba403381730541026618482fd013107f640381f682e705cc076813d05120ba4029806704460ddc0bbc2ab02ee08320b9c0ed03fa04f4144869f0cf219dc33a82e903be1f7404785bd02e507f629a830c82e7397c2d1858325562002076c13d0fba014c03381432abe0cac1978377034e03b405e822302e646f417691b082e70c1c17d91a481db003c0338377034e023c09e85bd065e00d42e587dd2abe3084006868705c60f4495582e72da24d7cbaa9481259e) (ReplayFast.packedGroup 6 0x34d4653958b01160adc06e8076808f019c00780531a920bcc0a183771a22011c545806f1a0e01ee06c8ca680df019c00780531a921354596807d194d011e1bb82cd0a06003c033801d165a05841668d110336351c0298d491a0e0e0408a8ca72b16022c425884f107e20440e881d3052a0abc023400f86ee02840078d150f8e345a007c053014201bc6a9800f151e01ec02b8355195501ee03780a11aa6038c0ce839d2662076c3e48073059256e2007c06f0142007459880531aa60c5c007805700fa32aa037c7c700de038c029807b01525a6c13883bd021d01ee00e844b00a609f407590c680df038c03d805726be03a41ce933100de04e43e3827d2fd901ee07180530f8e2a44656838504460ad406b807b074e0e7a071c0a101cd02a63e580728143052405080a901c603dc0824101830632b207bc053038e00341648665285602d414493c307224c9c19197a90cba5e0cb5f83f706fa04040a9812b07ce03da0a9c19b113e22849519399292e2c5a080c1011a45052602980e3020a003416e80b505120522095ca71152201f4519410582561ef405087890b56038c029810502a60b240d4415380a60b248728e631cca1e6401790e9064e189c1bc8235025a0024030c04b00c10416159810506fa0ec2082c0e30566054c1108053014202a40cd85bf06da0d2c42788a9102207340e785250a5217444498495020a11d438183d715261afc543415380a6203439383c5285504ae07180a9014204ac6ab805301d60e243c5819b06da0ab40af884f1a162044a14979b166504f61c4819b044607e4a4b412b80a632b40a9849e81c702a40508073011e16f407181df0f922a4425e80ed02563504a5288a12546525c656412b8ea2014c006856b027a10dc3c0810f05e9038ebbe844b011e03242de807300a60284054819b06da1f2468594310702202c42480e3270a1e141a580eb844632b2071c08f00a60e9c076875d025a0c9a054c05300ae4d7c05480b503bd02a6006807e814300340298d170f920ca4039875102a6028402b935f073a547c19f830f2ab60be41b395b5100502860508b2506521d4468b87c900e632742d580a91502112c06fc053016b0b740b840a980a60ad406b80a922c23432054c3d3113d02861948d170f92515403940579786015c0338bbd0f921ef43e38073178a2f0402984d52eaa4c9c2258aef0d521afc5ce8bb514962ee415a84be80ab015499d862105d1015e0298067177a2f0c1c687c90f7a1f1c5d98073178a2f040508057173a19f40a98a4b04460ad40c290ca8143014c0338bbd071a019c5de8bc30cc62ecc5e18789011e019c5de8bb70b520db43a88b9d0cfa088c05088a301521c6407288e9111202d45dd850d264a2ed205ac751001a19643968601024219b2054c08f176e019c5de86eb2b4e2ed457784ab279d02863c4869300ce2ef42d5800d06da2124436888306960d14072858b059e1c6415e86eb0ad62ed4608972c80af0b3400e8067177a0034064972109ba04ac02b8229276a2184050833107ea573c215944f0f7a22ac5e240a180ce191a032c6050b4900e63fc91f7049a3e4200ad1e323ca0424781400f801e038c0ce80a10b9a014c00e8377059a005403281b701c2139c05480b50a5e037c37b8617025602fc01c978f259d037e1bb82cd033a4d7c05080e3002a00742e6805300ca038427380a9016a014c16683150a5d02d61668053063a0f1c38040a9815214bc0b188af041102a6054929680cb038c0298377059a4d7c0508015033a019405a93b3252200340de80df004603ac054820303b20b3401d812b0dee087206fc0df107903ae029837726be019416680a101c6005439340b582de0b8c1fb852e802b4d7c1bb800d0b9a06cc0dc833b01d64eca007c0e3001a16ec00781b306764ecc192935f2fc20b8c28f85e707b5003e006800f033a16ec0719291014217340de801502b614ec0ea818b016a014a0c5c00d02b616ec23c843500a6062c09e82cb0a5d062e95980be816b144c05a83510705038e07180c909ba0b2c09588b3033a4ed400682d909ba0324165812b00720fd434d833903160a6a07bc0c90b7a1374166873d264e5c8402b861901ed082e0ce820b031100be11c802e880b08e429840e184720382200c23925b50c5611c831487ef08e496f42e984720ba208cc2390231011e11c8046812708e4049426b8472101209ec23904d5014e09e8052815308e405441978472065a0b8c23902e1054e11c815280f708e403d43f38472308204dc23901350fbe11c8bc687db08e43e8405f8472017a1f2c2390fb906ae11c81aa858308e416043df84721aaa0c5c23903150f5e11c8818879308e43c143c784725e1a1e2c2390edd0efe11c87f0877b08e43f543bb847220221b2c23906c90ee611c8748876f08e4af2439f84720e7a1d1c2390afd0b0e11c82c2874308e422141678472059a098c2390261013611c804c873308e4288439584724bc21c8c239076d0e3e11c9492870f08e4263438384725f121bdc239088d022611c808886f308e45e9436384724fba1a4c23925350ce611c96a0863b08e4b6c42d1847211c2152c2392d390a3611c958884eb08e4a60423584723302119c23927ed08be11c93cc841308e4418420784724b8a0fac239256d075e11c92ae830f08e40fa416f8472))) (q (q (ReplayFast.packedGroup 6 0x3fe185921d0ed6488a07cc37b07064bbc088406b80d63e0207bc00f2c2d03d620a88f281d70064005889081d3071418e81ba816b0ebc05a8255049e08f484e81c51e9102d6861824904863d2c0e2909e81430a24190407f8412179c92d40758c3e118c03f404d815e06fa010c0e91785004601080112be22c5a008c0eb194e004453888dd194a544465085ad2a26327c1e0855900a64ef447195f900e6126c65580f519450046029804d173a0084008800d018a013c099404d814201cc15d8021009a16d493a828b193e2c5c03a8161016a328c26185d8809b008400880f9001e3284af8812f11ba2c5c64f8233009a3292050c0212be204bc4718293162e327c655811d1945004601080f7194202ec008800f037604fc02482b32be204bc46e8b17193e32941e080a081ef0044007809300d9004601080f70b7a003c00894d500e6238cb398cab0f7e32ba07bc0f9001e03dc0d180eb194e16dc0df81c1007e0a9207bc00f002200860758ca6802304440d08011077a0edc1688e3d001a00842db80e1038503ae08080eb0b9e4c3c64e8cad001e05aa075c6cd1955012e2f2804a81cf1d440ff40e5880a09a2071c36300a503761ca805281a7017402940a1895e03fa02fc05f00a502762a282a8807b003401e40838e5e2b2452b80dd14f501862ca836a809b01d43bc404381f2010c4724049850a0c749d8404389923912017c067099500961518025226609748dd40258486092c8af40158ae6397c75882471cf9001e1bd827507d5000611a862706f20f14096803b01a6001cbe1800100865e34387802f0092005476d8e31004a039a024c76120ee03941fb86d10cca10e40414015846a034c02182992f1a17d41bc8009078a003c00a836300ba049a00ac02f00865e342fa8299000e1d840698015025a0f1400782350da21994026843907ee03ac0939091212e041c10380491f8d013600386650da200bc3b080d3025a08d402690910212425a026c0070cca1b4401780432f1a1c3c00086272f861d8409683c5046a01340848e511e7a08fc0129066809b00bc021978d0e1e000431397c3078a08d40718e53004900be021978d0bea0a64069801506f200241e2800f05de00bc1b1805d04bd00be11a812d01a6001c02182992f1a003c00a82ef005e01340bf8761078a1b44332806107ee03ac90a9211020e0282030c015000e19943688235025a034c02182992f1a003c177802f009a1d841e28439021e08fc0308104809b1d848ef91db01ca0fdc3688665087204248ee402f80860a641bc803b005e3c02021c63f000d00be00086272f86034c1bc803b078a0a64bc68f091c663b0c387823f1df2009623d802f0b4500060038761002a0de401d8025001204b41e2800f046a189c2c9807f02ce013407283f70cca10e422780f705de00047758f011e0e3c147618043047e3c2c13a8ef880030bbc21c86d102fe00048ee810923b500063688439021e08fc0838105074200049079213200e0fe404e4001821200041ff920c821f3e640848f96820b46b408491aa81ef0de401d8007046a04b402680e50cca164c0b383f7089e10e4368876100120f1438282750106038c073810920ce08fc79e40e79dae08fc75f40e3a0d208fc79f4083a0ea3b640849072809b164c3138235025a01fc06983c5001e0dec093400781a600541bc803b000e04b41e2800f046a189cb53873503c251cca34808300c2049c07187af0406013410e40e3ab52038a041c12d046a1cd4b0385350b76189ca3496bb2d4e5f0c0698379078a003cb5f8365024e0e641cd800f024e00ec033935f0106496407340e3801e019c07140eb83023d02069c0f70d0e00541e2800f046a189c06982350e2204b407540e381c60d0a07bc379001204b411a862700960172075d78d2c1259c200ac3c5002a145c030c379001204b411a862706ee0182017c12d06f200240038627005d005609683790012001c313802f0029039607280c707ca0664bc1402f8b7a0c7c05f4015878a005411a81bc802b0de401d800b001204b41e282350b2e167c2d0802f08f6059c38683f707ca10e423486d12dba1bdc26e812d03d20052073c0fd0b090056007806704da0c3445f95930b0a0054b028909028e3ce411f9062805f166c1e2851706b200ba072d6bb06c5033624180cc81c70cd40d240df859a023a06ac0d52141036606c830705da3a8a06cce8b05e239da06ac30705da43d2065ceaf05f639ea05ac2970fda4a8c43a940c81534b84a7294ce81430ff4000408b87a20a0203fc7112f9901f629a8547031d01ee74e82ed1d5101de14e800e80df47ec8ad82fb2455015e13d800306ee0eda02ad1b9245a09347d2402f9036399c87f802f0455011e1b0800f801e019c023805700aa03a4596405580aa011c02b8067001e3524006835d00fe194a02ac17d008e015c029800f00ce0154179839d06ee4d7c6888d07194e562c08a837f032d0156023805700a64d7c05a404786ee003c033806f003a2cb40b080531a9201541ae82cd04c634440cd8789008e0db4653808b109e211c40888e103a60354b908d2b01ca1c64a15406f80ce003c02a8d4b00a634441b68a8b027a329a02ac00f00ce3444023806f001e019c68880531a92341c02a807b151501560298067001e352468380df0196023c688838100aa) (ReplayFast.packedGroup 6 0xc6a01bc59d006e595c04486250e7102be9c2878d061e19ec006831a805b014c006830f270a1e342d085990b2a19ec016831a81570c3c260828d099502960878052811702948e5808b23ed02968e58257047a475a045c24b234501de893911f1dde137c85e406ba55606fc09b94d680cb01dc08d40398002003c032808b0002003c28b80390ff5015e2f2838e80730c2402b402784ce08dc013806b05e2096401c407780ee0904400408b86a60392037c00f00ce13ac235806f05720354176811680df019c235806e80ab0f44007821701165b4438a858300aa0c1c118408b81161e8418482c2813f16f4ba5846e80af1fe401c80570fed022e1888250810f022c00740658236019412c807780ee124203cc0790f99019603281f6810703640658e9880df003c03384f1057201ba039c0f700e501e611d824480ef01dc18482ef23c101de83c82f120dd01ae28b82670de209043fe80ee80cb01947ce82ef1f51019618482fd1f25015e11f880e80ab06cc10c820080a315e41d4404d80ee1b54035404988be031a020d64f02ae56a404384288063033c16b8114805b172c30f82f907bd00160018004804f100c02a8517004e083c0184027804e145c201802d00820934102917e808308147b9402d804e015c01683b50c0a100c0f1862d00a2053c02483e1063201047bd824b0cde0a7c1128f9f1f42003c0eb804d1f250106013805707fa010436d806480af145c2018057049a09848db804b2365015e28b84031f463dec025824b02c10126412889b103e215c1fe810d0d1e0192013c517080646ec7d381e50492027c90f800f041e012c018922907fa009c1da8609009248bc11a82052112462c0288057103e02e442b81450251015e028862d03ca0f849508319044e061c8ff804d85a60b543eb40498492487c02592290c120ff4124921f001e0ed40f28205231618b402086490e421c6c0948855103a178411392a080830ff445b88b910ae1f9408680bb00f100be029806707de16dc026402583e200bc1e68025023e4f52012c025005e019ca88800b0bca015c0ad402f804a179402b8049005e012403380250bca015c0298041021501a60ae819f08c10106af88041004a0f3446e804900ce179402b952100a6238c3d285b7025e4f54034889101d60684a6b40698c3a189c2f285e300a6019ca6a84c30d9203cc102820f00d2057c0528083254a40c480e83032021029607f82df0496037437d406980ce02ac079808300d202948198ff51da20c047fe40a58f3e1b6c7144069a0464a7c80f4057a61a23040294049a61a014c16880250c2e188c005952100a6238c03393d50986117c0244025801a042403383b3014a16d40128057040a084419b85d680af05ac0529275004a014c10780570b6a058ca9080670b9623742eb95110bb24b0c3ca820500d2050c9a180af026105ae3d583e2804b05ac029816300ce00941434163a5e610043c787ae804b02942da828b02d6548402988e300ce0f8c1cd95110bb2130c22f80f3004a04f404180430f8a5992052c0a50016019c0b58920814b4f8c052816282d74c34029828d07d90296299805300ce172c102821100820cdc16388910b6e02943d583ac82c7058c3d785a108c1058e10793e32a42019c2db85d908c2050c3ca80af040a01a209cccc3154a035c5e84127842a1e0208ec2130f01041604e916082031e943df81090035015e2a08533041e0654029859b09fa16441ea800f06ee0f440b38101037a015c0e2811a820313e427f96c2817f0b2401a404b825a0492024c06b01e6012408e80830d721dc4431404981e601243b88083024e09240bf40498202092409c400b80a6031c005867900a601241688377020a0fdc05f861f00950416005805305a20ddc1d6404b82c605aa024c00b0cf20414029400b80a605d4025800b0092012c0dd800b82ea012c029800f06ee0fdc0c0862304fe00040a0800b05ce026604c880103fa05c411f91e105de47aa0b8c09902e23ea20c0c17500a6012c14d417f84b63f920bac0530592031a0b8c09903ee0bbc7ce410781fe041c12d838b0eda1dc48bd407790b60b1412482431edd012e02980c7038a014c1fb804b00ee05ac0b183ac81bb1db48ea404b8c3e01dc02983f7018e02fc33b8675009600fc0d681b50e664df42b880dd0f6e0ecc2a284e30f010376299853f28a1012e30f8053017e19d406383f700ee557c39c97c3009616ec2b59547284a4c942a2937d0f6d01de04781b1036606e403b852301ba5aec30f804b259e50942a2932480ef07140d9807682d70bdc07b416381ee2b4ca6c40b5816a10f206dc3f1174e036c5f74123824615e4042410182023e7a021c043099229620b0d21f049a3e7a0afcf1f1e2e092c77f415b8216014a0a9c2df01063f7200fc495003e390415c41499a9212f45484147a19e442412190aa8287011402081ba80d314dc29d8068827b5974338825d027904fe468813f0496097489c413fa3a2090c8ba413d884e597208ec175024d04562de80cf022900be017805280d709dc0358249023904e68998f7b04b646ca099ceb11c86096c742412b88422fd406d8bae824f3c9479182431e5104761218f6a822b02bc0e0410f86f60d7c07c410980ce585a083c1071f861db47d241078ed60c4a082c623017d04067bd82431ec5)) (q (ReplayFast.packedGroup 6 0xbc0148d17007205f41ea85cb000216f468b807300a603e4008849f01d200cc01f8148807301cc698956b096222c46564029800200ac0008053007203a4000800b00a60dbc01f8aa5005200ec05a403f8002002c02980c9007601b2014c00106de00ec019806d094e12f425c84551b22360c01481e6807700041398291074500e601f800100a60dbc1d9800102860034029814106f217942f3831b059201c2017c001001a014c01c803b0092050c0a083790bca179c18d83bd075a013c1ce802e8093014c5e18bd1008b0dbc001403b80a600e401d403f80a600ee0008279076e132a01cc00102fa0034029800b0b7a00ec68b8bd10b9a4d7c0ce93a704160e7401c80e907aa0b8496e96bd29b100ee000800b00a6005c000800d00e62f0c105839d039100e6000800b0b7a17340ce83d5259d00ce00080e900da117c0a34027804e092c11e91e6805f127c15f40298dde0cf2013d19d04ae46ea011c001076500660008278801f0004099825d04c238da002c029085603ca001c02b000300140768005001e019c01a8003008a014c000802f0006011400080190071003e001850306ee014c022816f000601140298001000a008c00780ed00ca0f1c0244019878e1dea002c045000a014c19c803b0006000418e81c50046003c033801906ee002c04c942b02de4d7c39e8585008a014c19c80030076071492c80fc803301140028623001a0be4001805300020c740e28023001e0bac0eb8098800b014c00180450002008c0078005004e00e40328033071e1c1c38085e30bca179c1bb81b103720f4417396d3003200fcb5186ce804f06cc001804500020f1c011800f004e0ddc1df40498366009a002c003008a0004011800f000a08241e385e70092009c1df92f524b501260d98005800601140008023001e0194281804506ee05ba001c2c906ee01241d3800500ce069c047843901da011409282110096083c0118003093e081403b4049808a0494108804b00921dec1648235078a023c076809e8093019c05f40478b7601240ac804680930684a35404789f2517c9c4807d0ada087c2a7404580a6008c022829b001e06cc14e8047008a008c005880c808f06cc0dc800f008e01d40bd4047808a008c4064045874e0114011806705920ddc0238005017a127c0d3404786ee008c03382a1093e05da022c2c901d9008e029832f06ee008c0fa8045118204441db838301620b2404785bd28de11b42b88047068e06f2023c5e50796103c0b69538808b011446081110bea006453a404581f6021c0078473010607d41c18582807f11440664023865e011c022837703ea008c3bd803f001e01540c84023804600041bb81f5008e003c95a97e107921c4409d8341070e1d9c47a8231060a1f6c0a6402380020ddc02380450046003c03c87d5035e0382023c3b1069e0eda022c377008a0ec4007822f077a0642022c3772d76230201fc3c7007100be02980330ef5004e4718025002601cc2e783cf0f8a04046ab4013abe200dc46e806700261cd4a6c401380ce23741d683d500a6171c2db810f025e00942e79617003600dc009806b0bde1c4439f866b005e013201bc0530026019c104838f037500be0298013071e019ca6c82f7007e0f0a016c67925e5004e029802d005e011401288e30c4e188c30e85e5010200342e3815d0026006427f813501a601a49ea80eb0d32130cb6980f10182000c0a9402f805a003401b80250102019c0a1802f037500de0128067005a014c16085e7001a16d414585d70a72050c03580c529fe052c0bc83a4805b00b401b800b0c3e179cb85828b0b6a019c035402d806e187c03394d9004a00342f185e7006e00b400585b50c3e185c2ec8053009250b42e7801b00ce041c1e740378b6e019c9b983d500a6019c2e383ad014a132a016c32b0015008e0168561005a06340168ad100a60eec046802d032615e4006800f006e514c9829335015205a401180ed011e030c03c4037a8b600b600681b3036e05540ab8123005a49aca1c854d270e514c54a83d9006d00b6023800d0246055c0a881af036e06cc2bc800f00ce024404b802d28a6570c3be877f023a197cbe197a905b61ce4071870f050651bc27580b30572168c03d8252805b1d3c3aa82e50e9e151429f809701220144006802d00b6168c059843501420a0a016d78d0059016e3a7800d00b61994209877703de19d4037405b8eaa016a023c157035e06dc0d98579008e083c10a81270a7e15143a8816d051202142d196d306b60aaa042c15702aa011c04b82150ef651640db81b3001a048c2bc812702da0a24a3785e50ea202440428067086613a431986ff011d011e006812324d650e42a6938728a62a540aa815707b206dc0d9803785b6038ca37808e805b5f3c3bd82132871001601b802d00a6003417c80050156189c044400580a600349c2878d0b2a0c3c33d800502ce0c6a002c4c1270a1e3401b8053001a048417c85990b96165407c830f0d7a00b43bd8625012a011c14180df0009011e18793850f1a00dc35e8053001a130417c81210ef6189404a81b32d3603ac02340958b3a165404a8332806f00b49c2878d0b2a0c3c33d84c100a602e4007808f015e00dc0b3826f03660d5c2b18305077102e6029802d270a02ac0448053046a0f1499c408983d24e143c6830f0cf6) (q (ReplayFast.packedGroup 5 0xa4237826b03560d24023822d0f26009c18d927b068d001600b85bd001a068c029800706f607b400282c904ca1794340809d0ae245843be84ef0b920a3a003c005002e0b24006930f0002014c0f5801508ba12840d180c300365eb4b8c811301e6086c196865f0caa02b2002c0530002005c003800d261e0b24008801503d612840d185bd0186006cbd69719022603cc002821b065a1cfc29081f28023003498782c903f6014c0f6837b0136068c2de82ff00be0994bb785e5020a0042003c0030002014c022803d0dbe029c164800d261e128402f80070041005e164800100a600642f683a907d2601c00b82b904ca011200cc2c9001a4c3c000805300320fbc25096d500360dec97b801f2cde18f400180218042009e01981fa80433fac12e902a80370004029803103f60a8406b8371180605cc00d40198002006402940178aea601c15c803c802336f400d84a9097636ea004c28925e5000600480530092005c029803b004200dc0018027001200941c780030c4e004418180008077071400440338086036c3de812a8043004c00b802505920104004c017004a014c00482c9002600cc0104009879a0022012c025072e003200bc3fb0026005c0044033846a00ca00bc0130076014c0248017007e1e441e280328093029c02b805c808300d4481861280770f8c006400980a6008c108800900760104309856b272e061a020c00d0046002401d96a7017e014c0968791261a4d5429c807f0a3900ee010802300a608d430982c905620032004c02300a600340049489004208d416480338c2600d2004c023001a00cc029821105321dec01d800904ea5a2405f80228077008c006805304220a643bd803302820b242f2803501a20172019c03b0066014c1c9807f004100ee020803a80030004045401580020052023c00101e90116000813e80830004030403f80020da201ec00100c500ee0009560807300040c4403380023382018c001027900be0008e3c8057000405140298002070a010c0010375007600083ac802f00041d5401181ee072a006c00100a6003401580111a220dcc6a4401186ea0dbc6cf400d801a014c00887c900e500461ba8002801b00040298011001a2d1c00e8aa5002e008c1d6803d02720acc1648d971b4a154c2d384bd02060f746c580b701260a9a00bc001001a00445a3819d03ba585c0bb400d8022003401480210002005c02940298002014c00b8b32801b0044029800d003a0114599400d8002066c008800d00a6000c1b7807302920d343e18d570b961354685838102ca469c6a084f90b7601040ab80e70ada011c02c8030802300a407b977d0002) (ReplayFast.packedGroup 2 0x1058e008a000c01300460b2400e8025006a0004006800b0006068c01c40038046000400580530592002421683f3001a046414480ad005a11940d1803f005608342b883930efa5394a7f40018046014c003837b03da005c00182c9001a4c3c00084a1034616f4002802f001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30685 : (runProg 6 (evenMask 217) (s30685,get4 s30685 0) p30685).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 57] [40] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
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
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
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
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h16 h64 h78 h80 h84 h87 h90 h92 h96 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30685 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3433,(R Z7108 u92 92),(R u1 Z3 1)⟩,⟨Z982,Z4664,(R Z7694 u92 92),Z982⟩,⟨Z1858,(R Z5305 u126 126),Z1858,Z1858⟩,⟨(R u113 Z2521 113),Z5843,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z172,Z3707,Z7244,Z172⟩,⟨Z1140,(R Z4827 u90 90),Z1140,Z1140⟩,⟨Z2022,Z5496,Z2022,Z2022⟩,⟨(R u113 Z2725 113),Z6326,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z359,Z4006,(R (R (R Z7359 u16 16) u80 80) u92 92),Z359⟩,⟨Z1319,(R Z4953 u90 90),Z1319,Z1319⟩,⟨Z2155,(R Z5585 u87 87),Z2155,Z2155⟩,⟨(R Z2888 u128 128),Z6818,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4416 u87 87) u126 126),Z7492,(R Z586 u16 16)⟩,⟨Z1584,(R Z5056 u126 126),Z1584,Z1584⟩,⟨(R u45 Z2301 45),Z5721,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3103 u92 92) u128 128),Z6966,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,Z7142,(R u65 Z32 65)⟩,⟨Z1042,(R Z4715 u126 126),(R Z7738 u92 92),Z1042⟩,⟨Z1889,(R Z5430 u87 87),Z1889,Z1889⟩,⟨(R u113 Z2554 113),Z5865,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3758,(R (R Z7296 u16 16) u80 80),(R u1 Z206 1)⟩,⟨Z1160,Z4855,Z1160,Z1160⟩,⟨Z2055,(R (R Z5513 u87 87) u90 90),Z2055,Z2055⟩,⟨Z2783,Z6526,Z2783,Z2783⟩⟩,⟨⟨Z398,Z4064,(R (R Z7381 u16 16) u80 80),Z398⟩,⟨Z1366,(R (R Z4977 u87 87) u126 126),Z1366,Z1366⟩,⟨(R u43 Z2211 43),(R Z5622 u90 90),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2962,(R (R Z6885 u16 16) u80 80),Z2962,Z2962⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4464 u90 90) u126 126),Z7574,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1611,(R Z5224 u87 87),Z1611,Z1611⟩,⟨(R u109 Z2327 109),Z5746,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3176,(R Z6993 u92 92),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3578,(R (R Z7179 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z1099,Z4747,Z7784,Z1099⟩,⟨Z1959,(R Z5452 u126 126),Z1959,Z1959⟩,⟨Z2645,Z6072,Z2645,Z2645⟩⟩,⟨⟨(R u78 Z281 78),Z3818,(R (R Z7318 u16 16) u80 80),(R u78 Z281 78)⟩,⟨(R u96 Z1241 96),Z4882,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2076,(R Z5539 u87 87),Z2076,Z2076⟩,⟨Z2827,(R (R Z6715 u16 16) u80 80),Z2827,Z2827⟩⟩,⟨⟨Z462,Z4224,Z7421,Z462⟩,⟨Z1466,Z5006,Z1466,Z1466⟩,⟨(R u107 Z2234 107),(R (R Z5641 u90 90) u126 126),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3005 43),Z6913,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R u78 Z721 78) u80 80),Z4512,Z7598,(R (R u78 Z721 78) u80 80)⟩,⟨Z1742,(R Z5244 u90 90),Z1742,Z1742⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5800 u126 126),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u64 Z3270 64),Z7027,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,Z7216,(R u65 Z126 65)⟩,⟨Z1115,Z4805,Z1115,Z1115⟩,⟨Z1987,Z5478,Z1987,Z1987⟩,⟨(R u84 Z2670 84),(R (R Z6244 u16 16) u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z330,Z3873,(R (R Z7337 u16 16) u80 80),Z330⟩,⟨(R Z1301 u90 90),Z4898,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2093,(R Z5568 u87 87),Z2093,Z2093⟩,⟨(R u64 Z2854 64),(R (R Z6766 u16 16) u80 80),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u43 Z519 43),Z4358,(R Z7450 u92 92),(R u43 Z519 43)⟩,⟨Z1507,Z5036,Z1507,Z1507⟩,⟨(R u43 Z2250 43),Z5681,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3052,Z6935,Z3052,Z3052⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4604,Z7641,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1804 43),Z5285,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2505 49),Z5823,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3351,(R (R Z7066 u16 16) u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,(R Z7128 u92 92),(R u65 Z20 65)⟩,⟨(R u84 Z1021 84),Z4680,Z7703,(R u84 Z1021 84)⟩,⟨Z1867,Z5309,Z1867,Z1867⟩,⟨(R u49 Z2525 49),(R Z5850 u126 126),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z178,Z3713,(R Z7253 u92 92),Z178⟩,⟨Z1147,(R Z4832 u90 90),Z1147,Z1147⟩,⟨Z2038,Z5500,Z2038,Z2038⟩,⟨Z2744,Z6342,Z2744,Z2744⟩⟩,⟨⟨Z366,Z4026,(R (R Z7364 u16 16) u80 80),Z366⟩,⟨Z1323,Z4959,Z1323,Z1323⟩,⟨Z2177,(R Z5594 u90 90),Z2177,Z2177⟩,⟨Z2893,Z6835,Z2893,Z2893⟩⟩,⟨⟨(R Z590 u16 16),(R Z4426 u90 90),(R Z7522 u92 92),(R Z590 u16 16)⟩,⟨Z1588,Z5211,Z1588,Z1588⟩,⟨(R u45 Z2309 45),Z5729,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3115 45),Z6971,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3527,Z7150,(R u1 Z37 1)⟩,⟨Z1051,Z4728,(R Z7750 u92 92),Z1051⟩,⟨(R u45 Z1905 45),(R Z5439 u90 90),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2558 113),(R Z5869 u126 126),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3762,(R (R Z7300 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1164,Z4869,Z1164,Z1164⟩,⟨Z2059,(R (R Z5517 u87 87) u90 90),Z2059,Z2059⟩,⟨Z2787,(R Z6548 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R Z404 u80 80),Z4104,(R (R Z7390 u16 16) u80 80),(R Z404 u80 80)⟩,⟨Z1403,(R Z4983 u90 90),Z1403,Z1403⟩,⟨(R u43 Z2218 43),(R Z5626 u90 90),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2971,Z6892,Z2971,Z2971⟩⟩,⟨⟨(R u109 Z660 109),Z4480,Z7580,(R u109 Z660 109)⟩,⟨(R u96 (R (R Z1672 u80 80) u92 92) 96),(R Z5231 u87 87),(R u96 (R (R Z1672 u80 80) u92 92) 96),(R u96 (R (R Z1672 u80 80) u92 92) 96)⟩,⟨(R u45 Z2331 45),(R Z5750 u126 126),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3237,(R Z6999 u92 92),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3591,(R (R Z7184 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1103,Z4769,Z7791,Z1103⟩,⟨Z1966,Z5457,Z1966,Z1966⟩,⟨(R Z2652 u20 20),Z6148,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u78 Z288 78),Z3830,(R (R Z7323 u16 16) u80 80),(R u78 Z288 78)⟩,⟨(R u96 (R u84 Z1245 84) 96),Z4886,(R u96 (R u84 Z1245 84) 96),(R u96 (R u84 Z1245 84) 96)⟩,⟨Z2081,(R Z5554 u87 87),Z2081,Z2081⟩,⟨(R Z2836 u87 87),(R (R Z6732 u16 16) u80 80),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z480 u14 14),Z4240,Z7430,(R Z480 u14 14)⟩,⟨Z1489,Z5022,Z1489,Z1489⟩,⟨(R u107 Z2238 107),(R (R Z5645 u90 90) u126 126),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3015 43),(R (R Z6919 u16 16) u80 80),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z736,Z4532,Z7602,Z736⟩,⟨Z1756,Z5254,Z1756,Z1756⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5805 u126 126),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u64 Z3278 64),(R (R Z7053 u16 16) u80 80),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨Z139,Z3656,Z7222,Z139⟩,⟨Z1126,Z4809,Z1126,Z1126⟩,⟨Z1991,Z5484,Z1991,Z1991⟩,⟨(R u84 Z2674 84),(R (R Z6278 u16 16) u80 80),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z341,Z3878,(R (R Z7341 u16 16) u80 80),Z341⟩,⟨Z1306,Z4902,Z1306,Z1306⟩,⟨Z2097,(R Z5572 u87 87),Z2097,Z2097⟩,⟨Z2863,(R (R Z6772 u16 16) u80 80),Z2863,Z2863⟩⟩,⟨⟨(R u107 Z542 107),Z4368,Z7455,(R u107 Z542 107)⟩,⟨Z1516,Z5043,Z1516,Z1516⟩,⟨(R u107 Z2270 107),Z5689,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3061,Z6940,Z3061,Z3061⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4620,(R Z7649 u92 92),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1827 107),(R Z5290 u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2509 113),Z5827,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3373,Z7073,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,(R Z7132 u92 92),(R u65 Z24 65)⟩,⟨(R u84 Z1028 84),Z4694,Z7714,(R u84 Z1028 84)⟩,⟨Z1876,(R Z5422 u87 87),Z1876,Z1876⟩,⟨(R u49 Z2529 49),Z5857,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3719,Z7274,(R u84 Z184 84)⟩,⟨Z1152,(R (R Z4836 u90 90) u126 126),Z1152,Z1152⟩,⟨Z2047,(R Z5504 u126 126),Z2047,Z2047⟩,⟨Z2753,Z6434,Z2753,Z2753⟩⟩,⟨⟨(R Z379 u16 16),Z4035,(R (R Z7368 u16 16) u80 80),(R Z379 u16 16)⟩,⟨Z1327,Z4963,Z1327,Z1327⟩,⟨Z2196,(R Z5603 u90 90),Z2196,Z2196⟩,⟨(R u113 Z2928 113),(R Z6846 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4448 u90 90),Z7534,(R (R Z614 u80 80) u92 92)⟩,⟨Z1592,Z5216,Z1592,Z1592⟩,⟨(R u109 Z2314 109),(R Z5736 u126 126),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3147 109),Z6980,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3553,Z7165,(R u1 Z43 1)⟩,⟨(R Z1090 u87 87),Z4736,Z7770,(R Z1090 u87 87)⟩,⟨(R u109 Z1930 109),Z5443,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2602 113),Z5964,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3767,(R (R Z7304 u16 16) u80 80),(R u65 Z237 65)⟩,⟨Z1172,Z4873,Z1172,Z1172⟩,⟨Z2063,(R Z5521 u87 87),Z2063,Z2063⟩,⟨Z2807,Z6586,Z2807,Z2807⟩⟩,⟨⟨Z429,Z4194,Z7412,Z429⟩,⟨(R Z1410 u92 92),(R Z4988 u90 90),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2225 43),(R (R Z5630 u90 90) u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2993 u126 126),Z6902,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u78 Z705 78),Z4494,Z7586,(R u78 Z705 78)⟩,⟨(R (R u96 (R (R Z1676 u80 80) u92 92) 96) u128 128),(R Z5235 u90 90),(R (R u96 (R (R Z1676 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1676 u80 80) u92 92) 96) u128 128)⟩,⟨(R u45 Z2337 45),Z5790,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3260 u128 128),Z7004,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,Z7191,(R u1 Z91 1)⟩,⟨Z1107,Z4777,Z7813,Z1107⟩,⟨Z1973,Z5461,Z1973,Z1973⟩,⟨(R u84 Z2661 84),Z6208,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u78 Z293 78),Z3849,(R (R Z7327 u16 16) u80 80),(R u78 Z293 78)⟩,⟨Z1255,Z4890,Z1255,Z1255⟩,⟨Z2085,(R Z5558 u87 87),Z2085,Z2085⟩,⟨Z2840,Z6744,Z2840,Z2840⟩⟩,⟨⟨(R u78 Z486 78),Z4252,Z7438,(R u78 Z486 78)⟩,⟨Z1496,(R Z5027 u126 126),Z1496,Z1496⟩,⟨Z2242,(R Z5649 u90 90),Z2242,Z2242⟩,⟨(R u107 Z3031 107),(R (R Z6925 u16 16) u80 80),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z749 u16 16),Z4540,Z7619,(R Z749 u16 16)⟩,⟨Z1775,(R Z5266 u126 126),Z1775,Z1775⟩,⟨(R Z2457 u16 16),Z5813,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3319,(R (R Z7057 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z150,Z3675,(R Z7228 u92 92),Z150⟩,⟨Z1130,(R (R Z4813 u87 87) u90 90),Z1130,Z1130⟩,⟨Z1995,Z5488,Z1995,Z1995⟩,⟨(R u49 Z2694 49),Z6302,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3885,(R (R Z7349 u16 16) u80 80),(R Z349 u87 87)⟩,⟨Z1311,Z4928,Z1311,Z1311⟩,⟨Z2101,(R Z5577 u87 87),Z2101,Z2101⟩,⟨Z2872,(R (R Z6777 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨(R u107 Z551 107),(R Z4392 u87 87),Z7459,(R u107 Z551 107)⟩,⟨Z1526,Z5048,Z1526,Z1526⟩,⟨(R u107 Z2274 107),(R Z5700 u126 126),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u64 Z3070 64),Z6944,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z883,Z4632,Z7658,Z883⟩,⟨Z1840,Z5295,Z1840,Z1840⟩,⟨(R u113 Z2513 113),Z5834,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3395,Z7086,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3495,Z7138,(R u65 Z28 65)⟩,⟨(R (R u84 Z1037 84) u92 92),(R Z4704 u126 126),Z7728,(R (R u84 Z1037 84) u92 92)⟩,⟨Z1885,(R Z5426 u87 87),Z1885,Z1885⟩,⟨(R u113 Z2550 113),Z5861,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z189,Z3735,Z7288,Z189⟩,⟨Z1156,Z4846,Z1156,Z1156⟩,⟨Z2051,(R Z5508 u126 126),Z2051,Z2051⟩,⟨Z2772,(R Z6496 u92 92),Z2772,Z2772⟩⟩,⟨⟨Z389,(R Z4044 u126 126),(R (R Z7375 u16 16) u80 80),Z389⟩,⟨Z1360,(R Z4971 u87 87),Z1360,Z1360⟩,⟨Z2203,(R Z5607 u90 90),Z2203,Z2203⟩,⟨Z2946,Z6852,Z2946,Z2946⟩⟩,⟨⟨Z618,(R Z4456 u90 90),Z7557,Z618⟩,⟨(R u96 Z1604 96),(R Z5220 u126 126),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u109 Z2323 109),Z5742,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3169 64),Z6987,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3570,(R (R Z7175 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z1095,Z4743,Z7778,Z1095⟩,⟨Z1943,Z5448,Z1943,Z1943⟩,⟨(R u113 Z2616 113),Z6044,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z251,Z3799,(R (R (R Z7310 u16 16) u80 80) u92 92),Z251⟩,⟨Z1211,Z4878,Z1211,Z1211⟩,⟨Z2067,(R (R Z5530 u87 87) u126 126),Z2067,Z2067⟩,⟨Z2815,Z6616,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z446 65),Z4206,Z7417,(R u65 Z446 65)⟩,⟨Z1423,Z4999,Z1423,Z1423⟩,⟨(R u107 Z2229 107),(R Z5635 u90 90),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z6907 u92 92),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u78 Z717 78),Z4502,(R Z7592 u92 92),(R u78 Z717 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5240 u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2360 109),(R Z5794 u126 126),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3265 64),Z7017,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3635,Z7196,(R u65 Z116 65)⟩,⟨Z1111,(R Z4782 u126 126),Z7838,Z1111⟩,⟨Z1982,Z5474,Z1982,Z1982⟩,⟨Z2665,(R (R Z6234 u16 16) u80 80),Z2665,Z2665⟩⟩,⟨⟨Z309,Z3861,(R (R Z7332 u16 16) u80 80),Z309⟩,⟨Z1261,Z4894,Z1261,Z1261⟩,⟨Z2089,(R (R Z5564 u87 87) u126 126),Z2089,Z2089⟩,⟨(R u64 Z2848 64),Z6752,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z500,Z4350,(R Z7444 u92 92),Z500⟩,⟨Z1500,Z5032,Z1500,Z1500⟩,⟨(R u43 Z2246 43),Z5659,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3042 107),(R (R Z6929 u16 16) u80 80),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4548 u126 126),(R Z7633 u92 92),(R Z773 u80 80)⟩,⟨Z1781,Z5281,Z1781,Z1781⟩,⟨(R (R Z2485 u80 80) u128 128),Z5817,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3326,(R (R Z7061 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3683,Z7236,(R Z164 u20 20)⟩,⟨Z1134,(R Z4822 u87 87),Z1134,Z1134⟩,⟨Z2017,(R Z5492 u126 126),Z2017,Z2017⟩,⟨(R u113 Z2714 113),(R Z6310 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z353,(R Z3996 u87 87),(R (R (R Z7354 u16 16) u80 80) u92 92),Z353⟩,⟨Z1315,Z4933,Z1315,Z1315⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5581 u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2879,Z6807,Z2879,Z2879⟩⟩,⟨⟨(R u107 Z558 107),(R Z4408 u87 87),Z7479,(R u107 Z558 107)⟩,⟨(R u78 Z1553 78),(R Z5052 u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2278 107),Z5704,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3099 u128 128),Z6960,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z958 u20 20),Z4648,(R Z7689 u92 92),(R Z958 u20 20)⟩,⟨Z1850,Z5300,Z1850,Z1850⟩,⟨(R u113 Z2517 113),Z5839,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3417,Z7101,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3434,Z7109,(R u1 Z9 1)⟩,⟨(R Z988 u87 87),(R Z4668 u126 126),(R Z7695 u92 92),(R Z988 u87 87)⟩,⟨Z1859,Z5306,Z1859,Z1859⟩,⟨Z2522,Z5847,Z2522,Z2522⟩⟩,⟨⟨(R u84 Z173 84),Z3708,Z7246,(R u84 Z173 84)⟩,⟨Z1144,(R Z4829 u90 90),Z1144,Z1144⟩,⟨Z2025,(R Z5497 u126 126),Z2025,Z2025⟩,⟨(R u113 Z2726 113),Z6328,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z360,Z4008,(R (R (R Z7360 u16 16) u80 80) u92 92),Z360⟩,⟨Z1320,Z4954,Z1320,Z1320⟩,⟨Z2170,(R (R Z5586 u87 87) u126 126),Z2170,Z2170⟩,⟨(R Z2890 u128 128),(R Z6819 u92 92),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4418 u87 87),Z7503,(R Z587 u16 16)⟩,⟨Z1585,(R Z5208 u87 87),Z1585,Z1585⟩,⟨(R u45 Z2305 45),(R Z5723 u126 126),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R Z3104 u92 92) u128 128),Z6967,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,Z7143,(R u65 Z34 65)⟩,⟨Z1044,(R Z4716 u126 126),(R Z7739 u92 92),Z1044⟩,⟨Z1890,(R Z5432 u90 90),Z1890,Z1890⟩,⟨(R u113 Z2555 113),(R Z5866 u126 126),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3759,(R (R (R Z7297 u16 16) u80 80) u92 92),(R u65 Z221 65)⟩,⟨Z1161,Z4856,Z1161,Z1161⟩,⟨Z2056,(R (R Z5514 u87 87) u90 90),Z2056,Z2056⟩,⟨(R Z2784 u126 126),Z6528,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4068 u87 87),(R (R Z7384 u16 16) u80 80),(R Z400 u80 80)⟩,⟨Z1371,(R Z4978 u87 87),Z1371,Z1371⟩,⟨(R u43 Z2212 43),(R (R Z5623 u90 90) u126 126),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2965,Z6886,Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4466 u90 90),Z7576,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1614,(R Z5227 u87 87),Z1614,Z1614⟩,⟨(R u109 Z2328 109),Z5747,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3183,(R Z6994 u92 92),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3581,(R (R Z7181 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z1100,Z4748,Z7787,Z1100⟩,⟨Z1962,Z5453,Z1962,Z1962⟩,⟨Z2649,Z6086,Z2649,Z2649⟩⟩,⟨⟨(R u78 Z282 78),Z3823,(R (R Z7320 u16 16) u80 80),(R u78 Z282 78)⟩,⟨(R u96 Z1242 96),Z4883,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2077,(R (R Z5540 u87 87) u126 126),Z2077,Z2077⟩,⟨Z2830,Z6720,Z2830,Z2830⟩⟩,⟨⟨Z463,Z4228,Z7423,Z463⟩,⟨Z1477,Z5008,Z1477,Z1477⟩,⟨(R u107 Z2235 107),(R Z5642 u90 90),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3007 43),Z6915,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u78 Z722 78),Z4520,Z7599,(R u78 Z722 78)⟩,⟨Z1745,(R (R Z5245 u90 90) u126 126),Z1745,Z1745⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5801,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u64 Z3272 64),Z7029,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3652,(R Z7217 u92 92),(R u65 Z127 65)⟩,⟨Z1119,Z4806,Z1119,Z1119⟩,⟨Z1988,(R Z5479 u126 126),Z1988,Z1988⟩,⟨Z2671,(R (R Z6246 u16 16) u80 80),Z2671,Z2671⟩⟩,⟨⟨Z331,Z3874,(R (R Z7338 u16 16) u80 80),Z331⟩,⟨(R Z1302 u90 90),(R Z4899 u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2094,(R Z5569 u87 87),Z2094,Z2094⟩,⟨(R u64 Z2855 64),(R (R Z6767 u16 16) u80 80),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u43 Z522 43),Z4360,(R Z7451 u92 92),(R u43 Z522 43)⟩,⟨Z1513,Z5038,Z1513,Z1513⟩,⟨(R u43 Z2251 43),Z5683,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u64 Z3053 64),(R Z6936 u92 92),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4608,(R Z7645 u92 92),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1807,Z5286,Z1807,Z1807⟩,⟨(R u113 Z2506 113),Z5824,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3352,Z7068,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,(R Z7129 u92 92),(R u65 Z21 65)⟩,⟨(R u84 Z1022 84),Z4684,Z7708,(R u84 Z1022 84)⟩,⟨Z1869,(R Z5310 u126 126),Z1869,Z1869⟩,⟨(R u49 Z2526 49),Z5851,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3715,(R Z7255 u92 92),(R u84 Z179 84)⟩,⟨Z1149,(R Z4833 u90 90),Z1149,Z1149⟩,⟨Z2043,(R Z5501 u126 126),Z2043,Z2043⟩,⟨Z2748,Z6344,Z2748,Z2748⟩⟩,⟨⟨Z372,Z4028,(R (R Z7365 u16 16) u80 80),Z372⟩,⟨Z1324,Z4960,Z1324,Z1324⟩,⟨Z2178,(R (R Z5596 u90 90) u126 126),Z2178,Z2178⟩,⟨(R u49 Z2902 49),Z6836,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4436 u90 90),(R Z7527 u92 92),(R Z591 u16 16)⟩,⟨Z1589,Z5213,Z1589,Z1589⟩,⟨(R u45 Z2310 45),(R Z5730 u126 126),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 Z3121 45),(R Z6972 u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3536,Z7159,(R u1 Z38 1)⟩,⟨Z1068,(R Z4730 u126 126),(R Z7757 u92 92),Z1068⟩,⟨(R u109 Z1918 109),(R Z5440 u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2576 49),Z5870,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3763,(R (R Z7301 u16 16) u80 80),(R u65 Z231 65)⟩,⟨Z1165,Z4870,Z1165,Z1165⟩,⟨Z2060,(R (R Z5518 u87 87) u90 90),Z2060,Z2060⟩,⟨Z2795,(R Z6556 u92 92),Z2795,Z2795⟩⟩,⟨⟨(R Z405 u80 80),Z4112,(R (R Z7393 u16 16) u80 80),(R Z405 u80 80)⟩,⟨(R Z1407 u92 92),(R Z4985 u90 90),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2222 43),(R Z5627 u90 90),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2972,Z6897,Z2972,Z2972⟩⟩,⟨⟨(R u109 Z664 109),Z4484,Z7581,(R u109 Z664 109)⟩,⟨(R (R u96 (R Z1673 u92 92) 96) u128 128),(R Z5232 u87 87),(R (R u96 (R Z1673 u92 92) 96) u128 128),(R (R u96 (R Z1673 u92 92) 96) u128 128)⟩,⟨(R u45 Z2332 45),Z5751,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3252,Z7001,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z88,Z3593,(R (R Z7186 u16 16) u80 80),Z88⟩,⟨Z1104,(R Z4771 u90 90),Z7792,Z1104⟩,⟨Z1967,Z5458,Z1967,Z1967⟩,⟨(R Z2653 u20 20),Z6161,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z289,Z3843,(R (R Z7324 u16 16) u80 80),Z289⟩,⟨(R u84 Z1246 84),(R Z4887 u126 126),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2082,(R Z5555 u87 87),Z2082,Z2082⟩,⟨(R Z2837 u87 87),(R Z6738 u92 92),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z483,Z4244,Z7432,Z483⟩,⟨Z1490,Z5023,Z1490,Z1490⟩,⟨(R u107 Z2239 107),(R Z5646 u90 90),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3018 43),(R (R Z6920 u16 16) u80 80),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z746 u16 16),Z4534,Z7603,(R Z746 u16 16)⟩,⟨Z1768,Z5257,Z1768,Z1768⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5807,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u64 Z3281 64),(R (R Z7054 u16 16) u80 80),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨Z141,Z3671,Z7223,Z141⟩,⟨Z1127,Z4810,Z1127,Z1127⟩,⟨Z1992,Z5485,Z1992,Z1992⟩,⟨Z2675,(R (R Z6280 u16 16) u80 80),Z2675,Z2675⟩⟩,⟨⟨Z344,Z3881,(R (R (R Z7343 u16 16) u80 80) u92 92),Z344⟩,⟨Z1308,(R Z4903 u126 126),Z1308,Z1308⟩,⟨Z2098,(R Z5574 u87 87),Z2098,Z2098⟩,⟨Z2867,(R (R Z6773 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4370 u87 87) u90 90),Z7456,(R u107 Z545 107)⟩,⟨Z1517,Z5044,Z1517,Z1517⟩,⟨(R u107 Z2271 107),Z5694,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u64 Z3063 64),Z6941,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4624,(R Z7650 u92 92),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1828 107),Z5291,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2510 113),Z5828,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3375,Z7076,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,(R Z7133 u92 92),(R u65 Z25 65)⟩,⟨(R u84 Z1031 84),Z4696,Z7718,(R u84 Z1031 84)⟩,⟨Z1879,(R Z5423 u87 87),Z1879,Z1879⟩,⟨(R u49 Z2530 49),(R Z5858 u126 126),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z185,Z3721,Z7276,Z185⟩,⟨Z1153,(R Z4837 u90 90),Z1153,Z1153⟩,⟨Z2048,Z5505,Z2048,Z2048⟩,⟨Z2754,Z6452,Z2754,Z2754⟩⟩,⟨⟨Z380,Z4036,(R (R Z7371 u16 16) u80 80),Z380⟩,⟨Z1329,(R Z4964 u126 126),Z1329,Z1329⟩,⟨Z2199,(R Z5604 u90 90),Z2199,Z2199⟩,⟨(R u113 Z2934 113),Z6849,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4450 u90 90),Z7535,(R Z615 u92 92)⟩,⟨(R u96 Z1599 96),Z5217,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u109 Z2315 109),Z5737,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3150 109),(R Z6982 u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,Z7167,(R u1 Z44 1)⟩,⟨(R Z1091 u87 87),(R Z4738 u90 90),Z7772,(R Z1091 u87 87)⟩,⟨(R u109 Z1931 109),Z5445,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2612 113),Z5988,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3773,(R (R Z7305 u16 16) u80 80),(R u65 Z239 65)⟩,⟨Z1201,(R Z4874 u126 126),Z1201,Z1201⟩,⟨Z2064,(R Z5527 u87 87),Z2064,Z2064⟩,⟨Z2808,Z6588,Z2808,Z2808⟩⟩,⟨⟨(R u65 Z434 65),Z4196,(R Z7413 u92 92),(R u65 Z434 65)⟩,⟨(R Z1411 u92 92),(R (R Z4989 u90 90) u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2226 107),(R Z5631 u90 90),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2994 u90 90) u126 126),Z6904,(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨(R u78 Z714 78),Z4496,(R Z7588 u92 92),(R u78 Z714 78)⟩,⟨(R (R u96 (R (R Z1677 u80 80) u92 92) 96) u128 128),(R Z5236 u90 90),(R (R u96 (R (R Z1677 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1677 u80 80) u92 92) 96) u128 128)⟩,⟨(R u109 Z2356 109),Z5791,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3261 u128 128),Z7005,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R Z7192 u92 92),(R u1 Z92 1)⟩,⟨Z1108,Z4778,Z7819,Z1108⟩,⟨Z1976,(R Z5462 u126 126),Z1976,Z1976⟩,⟨Z2662,Z6216,Z2662,Z2662⟩⟩,⟨⟨Z296,Z3854,(R (R Z7328 u16 16) u80 80),Z296⟩,⟨Z1257,Z4891,Z1257,Z1257⟩,⟨Z2086,(R Z5560 u87 87),Z2086,Z2086⟩,⟨(R u64 Z2842 64),Z6746,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4320 u90 90),Z7440,(R u78 Z492 78)⟩,⟨Z1497,Z5028,Z1497,Z1497⟩,⟨(R u43 Z2243 43),(R (R Z5650 u90 90) u126 126),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3033 107),(R (R Z6926 u16 16) u80 80),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z750,Z4542,Z7623,Z750⟩,⟨Z1778,Z5267,Z1778,Z1778⟩,⟨(R Z2482 u128 128),(R Z5814 u126 126),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3322,(R (R (R Z7058 u16 16) u80 80) u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z156,Z3677,Z7231,Z156⟩,⟨Z1131,(R Z4818 u87 87),Z1131,Z1131⟩,⟨Z1996,Z5489,Z1996,Z1996⟩,⟨(R u113 Z2708 113),Z6304,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3886,(R (R Z7350 u16 16) u80 80),(R Z350 u87 87)⟩,⟨Z1312,Z4929,Z1312,Z1312⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5578 u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2873,(R Z6783 u92 92),Z2873,Z2873⟩⟩,⟨⟨(R u107 Z554 107),(R Z4396 u87 87),Z7464,(R u107 Z554 107)⟩,⟨Z1528,(R Z5049 u126 126),Z1528,Z1528⟩,⟨(R u107 Z2275 107),Z5701,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u64 Z3071 64),(R Z6949 u92 92),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R Z907 u20 20),Z4636,Z7668,(R Z907 u20 20)⟩,⟨Z1841,(R Z5296 u126 126),Z1841,Z1841⟩,⟨(R u113 Z2514 113),(R Z5835 u126 126),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3399,Z7089,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3496,Z7139,(R u65 Z29 65)⟩,⟨(R (R u84 Z1039 84) u92 92),Z4708,(R Z7735 u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1886,(R Z5427 u87 87),Z1886,Z1886⟩,⟨(R u113 Z2551 113),(R Z5862 u126 126),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z194,Z3739,(R (R Z7293 u16 16) u80 80),Z194⟩,⟨Z1157,(R Z4847 u126 126),Z1157,Z1157⟩,⟨Z2052,(R (R Z5509 u87 87) u90 90),Z2052,Z2052⟩,⟨Z2776,Z6498,Z2776,Z2776⟩⟩,⟨⟨Z391,Z4048,(R (R Z7377 u16 16) u80 80),Z391⟩,⟨Z1361,(R Z4974 u87 87),Z1361,Z1361⟩,⟨Z2204,(R Z5617 u90 90),Z2204,Z2204⟩,⟨Z2950,Z6853,Z2950,Z2950⟩⟩,⟨⟨(R u45 Z634 45),(R Z4458 u90 90),Z7567,(R u45 Z634 45)⟩,⟨(R u96 Z1605 96),Z5221,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u109 Z2324 109),Z5743,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3171 64),Z6988,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,(R (R Z7176 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z1096,Z4744,Z7779,Z1096⟩,⟨Z1949,Z5449,Z1949,Z1949⟩,⟨Z2626,(R Z6064 u92 92),Z2626,Z2626⟩⟩,⟨⟨Z263,Z3800,(R (R Z7311 u16 16) u80 80),Z263⟩,⟨Z1217,Z4879,Z1217,Z1217⟩,⟨Z2068,(R Z5531 u87 87),Z2068,Z2068⟩,⟨Z2816,Z6664,Z2816,Z2816⟩⟩,⟨⟨(R u65 Z449 65),Z4208,Z7418,(R u65 Z449 65)⟩,⟨Z1429,(R Z5000 u126 126),Z1429,Z1429⟩,⟨(R u107 Z2230 107),(R (R Z5636 u90 90) u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z2998 u90 90) u126 126),Z6908,(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨(R (R u78 Z718 78) u80 80),Z4504,(R Z7593 u92 92),(R (R u78 Z718 78) u80 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5241 u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5797,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u64 Z3266 64),Z7018,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3637,Z7198,(R u65 Z117 65)⟩,⟨Z1112,(R Z4799 u87 87),Z1112,Z1112⟩,⟨Z1983,Z5475,Z1983,Z1983⟩,⟨(R u84 Z2667 84),(R (R Z6235 u16 16) u80 80),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z310,Z3864,(R (R (R Z7333 u16 16) u80 80) u92 92),Z310⟩,⟨Z1270,Z4895,Z1270,Z1270⟩,⟨Z2090,(R Z5565 u87 87),Z2090,Z2090⟩,⟨(R u64 Z2851 64),Z6760,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u78 Z503 78),Z4352,(R Z7447 u92 92),(R u78 Z503 78)⟩,⟨Z1501,Z5033,Z1501,Z1501⟩,⟨(R u43 Z2247 43),Z5660,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3044 107),(R (R Z6930 u16 16) u80 80),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z774 u80 80),Z4552,Z7636,(R Z774 u80 80)⟩,⟨Z1782,Z5282,Z1782,Z1782⟩,⟨(R (R Z2486 u80 80) u128 128),Z5818,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3327,(R (R Z7062 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3684,(R Z7238 u92 92),(R Z165 u20 20)⟩,⟨Z1135,(R Z4823 u87 87),Z1135,Z1135⟩,⟨Z2018,Z5493,Z2018,Z2018⟩,⟨(R u113 Z2718 113),(R Z6312 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z354,(R Z3998 u90 90),(R (R (R Z7355 u16 16) u80 80) u92 92),Z354⟩,⟨Z1316,Z4934,Z1316,Z1316⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5582 u87 87) u126 126),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2882,(R Z6808 u92 92),Z2882,Z2882⟩⟩,⟨⟨Z559,(R Z4410 u87 87),Z7481,Z559⟩,⟨(R u96 (R u78 Z1559 78) 96),Z5053,(R u96 (R u78 Z1559 78) 96),(R u96 (R u78 Z1559 78) 96)⟩,⟨Z2294,(R Z5705 u126 126),Z2294,Z2294⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z6961 u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z959 u20 20),Z4652,(R Z7691 u92 92),(R Z959 u20 20)⟩,⟨Z1851,(R Z5301 u126 126),Z1851,Z1851⟩,⟨(R u113 Z2518 113),Z5840,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3418,Z7102,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3436,Z7119,(R u1 Z18 1)⟩,⟨(R u84 Z1016 84),Z4672,Z7697,(R u84 Z1016 84)⟩,⟨Z1862,Z5307,Z1862,Z1862⟩,⟨(R u49 Z2523 49),(R Z5848 u126 126),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3710,(R Z7248 u92 92),(R u84 Z175 84)⟩,⟨Z1145,(R Z4830 u90 90),Z1145,Z1145⟩,⟨Z2028,Z5498,Z2028,Z2028⟩,⟨Z2731,Z6334,Z2731,Z2731⟩⟩,⟨⟨Z363,Z4016,(R (R Z7362 u16 16) u80 80),Z363⟩,⟨Z1321,Z4955,Z1321,Z1321⟩,⟨Z2175,(R Z5592 u90 90),Z2175,Z2175⟩,⟨(R Z2891 u128 128),Z6832,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4420 u87 87),Z7513,(R Z588 u16 16)⟩,⟨Z1586,(R Z5209 u90 90),Z1586,Z1586⟩,⟨(R u45 Z2306 45),Z5726,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3105,Z6968,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z35,Z3506,Z7147,Z35⟩,⟨Z1045,Z4720,(R Z7744 u92 92),Z1045⟩,⟨(R u45 Z1892 45),(R Z5435 u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2556 113),Z5867,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3760,(R (R Z7298 u16 16) u80 80),(R u65 Z225 65)⟩,⟨Z1162,(R Z4857 u126 126),Z1162,Z1162⟩,⟨Z2057,(R (R Z5515 u87 87) u90 90),Z2057,Z2057⟩,⟨(R Z2785 u126 126),(R Z6534 u92 92),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z401 u80 80),Z4080,(R (R Z7385 u16 16) u80 80),(R Z401 u80 80)⟩,⟨Z1383,(R Z4980 u90 90),Z1383,Z1383⟩,⟨(R u43 Z2214 43),(R Z5624 u90 90),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2968,Z6888,Z2968,Z2968⟩⟩,⟨⟨(R u109 Z657 109),(R Z4468 u90 90),(R Z7578 u92 92),(R u109 Z657 109)⟩,⟨(R Z1624 u87 87),(R Z5229 u87 87),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨Z2329,(R Z5748 u126 126),Z2329,Z2329⟩,⟨Z3211,(R Z6996 u92 92),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3585,(R (R Z7182 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1101,(R Z4749 u126 126),Z7788,Z1101⟩,⟨Z1964,Z5455,Z1964,Z1964⟩,⟨(R Z2650 u20 20),Z6088,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u78 Z284 78),Z3825,(R (R Z7321 u16 16) u80 80),(R u78 Z284 78)⟩,⟨Z1243,Z4884,Z1243,Z1243⟩,⟨Z2078,(R Z5541 u87 87),Z2078,Z2078⟩,⟨Z2834,(R Z6721 u92 92),Z2834,Z2834⟩⟩,⟨⟨Z469,Z4232,(R Z7424 u92 92),Z469⟩,⟨Z1487,Z5009,Z1487,Z1487⟩,⟨(R u107 Z2236 107),(R Z5643 u90 90),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3009 43),(R (R Z6917 u16 16) u80 80),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R u78 Z723 78) u80 80),Z4524,Z7600,(R (R u78 Z723 78) u80 80)⟩,⟨Z1754,(R Z5246 u90 90),Z1754,Z1754⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5803,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u64 Z3275 64),Z7032,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3653,Z7218,(R u65 Z128 65)⟩,⟨Z1124,Z4807,Z1124,Z1124⟩,⟨Z1989,Z5480,Z1989,Z1989⟩,⟨(R u84 Z2672 84),(R (R Z6248 u16 16) u80 80),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z333,Z3875,(R (R Z7339 u16 16) u80 80),Z333⟩,⟨(R Z1304 u90 90),Z4900,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2095,(R (R Z5570 u87 87) u126 126),Z2095,Z2095⟩,⟨(R u64 Z2857 64),(R (R (R Z6769 u16 16) u80 80) u92 92),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4362 u126 126),Z7453,(R u43 Z531 43)⟩,⟨Z1514,Z5039,Z1514,Z1514⟩,⟨(R u43 Z2252 43),Z5684,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u64 Z3057 64),Z6937,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4612,(R Z7647 u92 92),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1815 107),Z5288,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2507 113),Z5825,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3357,Z7069,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,(R Z7130 u92 92),(R u65 Z22 65)⟩,⟨(R u84 Z1025 84),(R Z4688 u126 126),Z7712,(R u84 Z1025 84)⟩,⟨Z1874,Z5311,Z1874,Z1874⟩,⟨(R u49 Z2527 49),(R Z5852 u126 126),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3716,Z7258,(R u84 Z181 84)⟩,⟨Z1150,(R Z4834 u90 90),Z1150,Z1150⟩,⟨Z2044,Z5502,Z2044,Z2044⟩,⟨Z2749,Z6366,Z2749,Z2749⟩⟩,⟨⟨(R Z377 u16 16),Z4032,(R (R Z7366 u16 16) u80 80),(R Z377 u16 16)⟩,⟨Z1325,Z4961,Z1325,Z1325⟩,⟨Z2179,(R Z5599 u90 90),Z2179,Z2179⟩,⟨(R u113 Z2921 113),(R Z6839 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4440 u90 90),Z7531,(R (R Z612 u80 80) u92 92)⟩,⟨Z1590,Z5214,Z1590,Z1590⟩,⟨(R u45 Z2311 45),Z5731,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3143 109),Z6973,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3540,Z7160,(R u1 Z39 1)⟩,⟨Z1088,(R Z4732 u126 126),(R Z7759 u92 92),Z1088⟩,⟨(R u109 Z1924 109),(R (R Z5441 u90 90) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2579 49),(R Z5871 u126 126),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3764,(R (R Z7302 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1166,Z4871,Z1166,Z1166⟩,⟨Z2061,(R (R (R Z5519 u87 87) u90 90) u126 126),Z2061,Z2061⟩,⟨Z2796,(R Z6562 u92 92),Z2796,Z2796⟩⟩,⟨⟨Z406,(R Z4116 u126 126),Z7402,Z406⟩,⟨(R Z1408 u92 92),(R Z4986 u90 90),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2223 43),(R Z5628 u90 90),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2975,Z6899,Z2975,Z2975⟩⟩,⟨⟨(R u78 Z702 78),Z4488,Z7583,(R u78 Z702 78)⟩,⟨(R (R u96 (R (R Z1674 u80 80) u92 92) 96) u128 128),(R (R Z5233 u87 87) u126 126),(R (R u96 (R (R Z1674 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1674 u80 80) u92 92) 96) u128 128)⟩,⟨(R u45 Z2334 45),(R Z5752 u126 126),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3255,Z7002,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3594,Z7189,(R u1 Z89 1)⟩,⟨Z1105,Z4775,Z7800,Z1105⟩,⟨Z1969,Z5459,Z1969,Z1969⟩,⟨(R Z2654 u20 20),Z6174,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u78 Z290 78),Z3847,(R (R Z7325 u16 16) u80 80),(R u78 Z290 78)⟩,⟨(R u96 Z1247 96),Z4888,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2083,(R Z5556 u87 87),Z2083,Z2083⟩,⟨(R Z2838 u87 87),Z6739,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4246 u126 126),(R Z7434 u92 92),(R Z484 u14 14)⟩,⟨Z1493,Z5025,Z1493,Z1493⟩,⟨(R u107 Z2240 107),(R Z5647 u90 90),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3019 43),(R (R (R Z6922 u16 16) u80 80) u92 92),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z747 u16 16),Z4536,Z7607,(R Z747 u16 16)⟩,⟨Z1772,Z5263,Z1772,Z1772⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5811,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3317,(R (R Z7055 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z146,Z3672,Z7225,Z146⟩,⟨Z1128,(R Z4811 u126 126),Z1128,Z1128⟩,⟨Z1993,(R Z5486 u126 126),Z1993,Z1993⟩,⟨(R u49 Z2682 49),(R (R Z6288 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3883,(R (R Z7344 u16 16) u80 80),(R Z347 u87 87)⟩,⟨Z1309,Z4922,Z1309,Z1309⟩,⟨Z2099,(R (R Z5575 u87 87) u126 126),Z2099,Z2099⟩,⟨Z2869,(R (R Z6774 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R u107 Z547 107),(R Z4380 u87 87),Z7457,(R u107 Z547 107)⟩,⟨Z1519,(R Z5045 u126 126),Z1519,Z1519⟩,⟨(R u107 Z2272 107),Z5698,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u64 Z3065 64),Z6942,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4626,Z7656,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1833,Z5292,Z1833,Z1833⟩,⟨(R u113 Z2511 113),Z5832,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3392,Z7078,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,(R Z7135 u92 92),(R u65 Z26 65)⟩,⟨(R u84 Z1034 84),Z4700,Z7723,(R u84 Z1034 84)⟩,⟨Z1880,(R Z5424 u87 87),Z1880,Z1880⟩,⟨(R u49 Z2531 49),Z5859,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3724,Z7279,(R u84 Z186 84)⟩,⟨Z1154,Z4843,Z1154,Z1154⟩,⟨Z2049,(R Z5506 u126 126),Z2049,Z2049⟩,⟨Z2755,(R Z6456 u92 92),Z2755,Z2755⟩⟩,⟨⟨Z382,Z4040,(R (R Z7373 u16 16) u80 80),Z382⟩,⟨Z1330,Z4965,Z1330,Z1330⟩,⟨Z2201,(R Z5605 u90 90),Z2201,Z2201⟩,⟨(R u113 Z2937 113),Z6850,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4452 u90 90),Z7536,(R (R Z616 u80 80) u92 92)⟩,⟨(R u96 Z1601 96),Z5218,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u109 Z2316 109),Z5740,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3151 109),Z6983,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3566,(R (R Z7173 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z1093,Z4740,Z7773,Z1093⟩,⟨(R u109 Z1936 109),Z5446,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2613 113),Z6036,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z244,Z3793,(R (R Z7307 u16 16) u80 80),Z244⟩,⟨Z1204,Z4875,Z1204,Z1204⟩,⟨Z2065,(R Z5528 u87 87),Z2065,Z2065⟩,⟨Z2809,Z6590,Z2809,Z2809⟩⟩,⟨⟨(R u65 Z437 65),(R Z4200 u87 87),Z7414,(R u65 Z437 65)⟩,⟨Z1416,Z4994,Z1416,Z1416⟩,⟨(R u107 Z2227 107),(R Z5633 u90 90),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z2995 u90 90) u126 126),Z6905,(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨(R u78 Z715 78),Z4498,(R Z7589 u92 92),(R u78 Z715 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5238 u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2357 109),Z5792,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3262 u128 128),Z7006,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,Z7193,(R u1 Z100 1)⟩,⟨Z1109,Z4780,Z7823,Z1109⟩,⟨Z1979,Z5463,Z1979,Z1979⟩,⟨(R u84 Z2663 84),Z6220,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z300,Z3858,(R (R Z7329 u16 16) u80 80),Z300⟩,⟨Z1258,(R Z4892 u126 126),Z1258,Z1258⟩,⟨Z2087,(R Z5562 u87 87),Z2087,Z2087⟩,⟨(R u64 Z2845 64),(R (R Z6748 u16 16) u80 80),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u78 Z496 78),Z4340,Z7441,(R u78 Z496 78)⟩,⟨Z1498,Z5029,Z1498,Z1498⟩,⟨(R u43 Z2244 43),(R Z5651 u90 90),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3035 107),(R (R Z6927 u16 16) u80 80),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z767,Z4544,Z7625,Z767⟩,⟨Z1779,Z5278,Z1779,Z1779⟩,⟨(R Z2483 u80 80),Z5815,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3324,(R (R Z7059 u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z159,Z3680,Z7233,Z159⟩,⟨Z1132,(R Z4820 u87 87),Z1132,Z1132⟩,⟨Z2000,Z5490,Z2000,Z2000⟩,⟨(R u113 Z2712 113),Z6306,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3976,(R (R Z7351 u16 16) u80 80),(R Z351 u87 87)⟩,⟨Z1313,Z4930,Z1313,Z1313⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5579 u87 87) u126 126),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2876,Z6784,Z2876,Z2876⟩⟩,⟨⟨(R u107 Z556 107),(R Z4402 u87 87),Z7475,(R u107 Z556 107)⟩,⟨Z1537,Z5050,Z1537,Z1537⟩,⟨(R u107 Z2276 107),Z5702,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3076,Z6950,Z3076,Z3076⟩⟩,⟨⟨(R Z934 u90 90),Z4640,Z7671,(R Z934 u90 90)⟩,⟨Z1847,Z5297,Z1847,Z1847⟩,⟨(R u113 Z2515 113),Z5836,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3401,Z7091,Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3498,Z7140,(R u65 Z30 65)⟩,⟨(R (R u84 Z1040 84) u92 92),Z4712,(R Z7736 u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1887,(R Z5428 u87 87),Z1887,Z1887⟩,⟨(R u113 Z2552 113),Z5863,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3741,(R (R Z7294 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1158,Z4850,Z1158,Z1158⟩,⟨Z2053,(R (R Z5510 u87 87) u90 90),Z2053,Z2053⟩,⟨(R Z2781 u126 126),Z6512,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z392,Z4056,(R (R Z7378 u16 16) u80 80),Z392⟩,⟨Z1362,(R Z4975 u87 87),Z1362,Z1362⟩,⟨Z2205,(R Z5620 u90 90),Z2205,Z2205⟩,⟨Z2958,Z6867,Z2958,Z2958⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4460 u90 90),(R Z7568 u92 92),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u96 Z1608 96),(R (R Z5222 u87 87) u90 90),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u109 Z2325 109),Z5744,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3172 64),Z6990,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,(R (R Z7177 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1097,Z4745,Z7782,Z1097⟩,⟨Z1955,Z5450,Z1955,Z1955⟩,⟨Z2628,Z6068,Z2628,Z2628⟩⟩,⟨⟨(R Z269 u14 14),Z3813,(R (R Z7316 u16 16) u80 80),(R Z269 u14 14)⟩,⟨(R u96 (R u84 Z1238 84) 96),Z4880,(R u96 (R u84 Z1238 84) 96),(R u96 (R u84 Z1238 84) 96)⟩,⟨Z2069,(R Z5537 u87 87),Z2069,Z2069⟩,⟨Z2818,Z6696,Z2818,Z2818⟩⟩,⟨⟨Z455,Z4212,Z7419,Z455⟩,⟨(R (R Z1434 u20 20) u32 32),Z5003,(R (R Z1434 u20 20) u32 32),(R (R Z1434 u20 20) u32 32)⟩,⟨(R u107 Z2232 107),(R Z5639 u90 90),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2999,Z6910,Z2999,Z2999⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R Z4506 u126 126),(R Z7595 u92 92),(R (R u78 Z719 78) u80 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5242 u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5798,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u64 Z3267 64),Z7020,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3639,Z7200,(R u65 Z118 65)⟩,⟨Z1113,Z4801,Z1113,Z1113⟩,⟨Z1984,Z5476,Z1984,Z1984⟩,⟨Z2668,(R (R Z6236 u16 16) u80 80),Z2668,Z2668⟩⟩,⟨⟨Z320,Z3866,(R (R Z7334 u16 16) u80 80),Z320⟩,⟨Z1278,(R Z4896 u126 126),Z1278,Z1278⟩,⟨Z2091,(R Z5566 u87 87),Z2091,Z2091⟩,⟨Z2852,(R (R Z6764 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R Z509 u90 90),Z4354,(R Z7448 u92 92),(R Z509 u90 90)⟩,⟨Z1503,(R Z5034 u126 126),Z1503,Z1503⟩,⟨(R u43 Z2248 43),Z5662,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3045 107),Z6933,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z775 u80 80),Z4592,Z7638,(R Z775 u80 80)⟩,⟨Z1784,(R Z5283 u126 126),Z1784,Z1784⟩,⟨(R u49 Z2490 49),Z5819,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3328,(R (R Z7064 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3688,Z7240,(R Z166 u20 20)⟩,⟨Z1137,(R (R Z4824 u87 87) u126 126),Z1137,Z1137⟩,⟨Z2020,Z5494,Z2020,Z2020⟩,⟨(R u113 Z2719 113),Z6314,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z356,(R Z4000 u90 90),(R (R (R Z7357 u16 16) u80 80) u92 92),Z356⟩,⟨Z1317,(R Z4935 u126 126),Z1317,Z1317⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5583 u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2885,Z6809,Z2885,Z2885⟩⟩,⟨⟨Z565,(R Z4412 u87 87),Z7484,Z565⟩,⟨Z1572,(R Z5054 u126 126),Z1572,Z1572⟩,⟨(R u45 Z2297 45),Z5706,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3101 u92 92) u128 128),Z6962,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z960 u20 20),Z4656,(R Z7692 u92 92),(R Z960 u20 20)⟩,⟨Z1853,Z5303,Z1853,Z1853⟩,⟨(R u113 Z2519 113),(R Z5841 u126 126),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3420,Z7103,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3439,Z7123,(R u65 Z19 65)⟩,⟨(R u84 Z1018 84),Z4676,Z7702,(R u84 Z1018 84)⟩,⟨Z1863,(R Z5308 u126 126),Z1863,Z1863⟩,⟨(R u49 Z2524 49),Z5849,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z176,Z3712,(R Z7251 u92 92),Z176⟩,⟨Z1146,(R Z4831 u90 90),Z1146,Z1146⟩,⟨Z2032,Z5499,Z2032,Z2032⟩,⟨Z2734,Z6336,Z2734,Z2734⟩⟩,⟨⟨Z365,Z4024,(R (R Z7363 u16 16) u80 80),Z365⟩,⟨Z1322,Z4957,Z1322,Z1322⟩,⟨Z2176,(R Z5593 u90 90),Z2176,Z2176⟩,⟨(R Z2892 u128 128),Z6834,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z589,(R Z4422 u90 90),Z7518,Z589⟩,⟨Z1587,Z5210,Z1587,Z1587⟩,⟨(R u45 Z2308 45),Z5728,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u45 Z3108 45),Z6969,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3517,Z7149,(R u1 Z36 1)⟩,⟨Z1046,(R Z4724 u126 126),(R Z7745 u92 92),Z1046⟩,⟨(R u45 Z1904 45),(R Z5438 u90 90),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2557 113),(R Z5868 u126 126),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3761,(R (R Z7299 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1163,Z4868,Z1163,Z1163⟩,⟨Z2058,(R (R Z5516 u87 87) u90 90),Z2058,Z2058⟩,⟨(R Z2786 u126 126),(R Z6540 u92 92),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z403 u80 80),Z4096,(R (R Z7388 u16 16) u80 80),(R Z403 u80 80)⟩,⟨Z1385,(R Z4982 u90 90),Z1385,Z1385⟩,⟨(R u43 Z2216 43),(R Z5625 u90 90),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2970,(R Z6891 u92 92),Z2970,Z2970⟩⟩,⟨⟨(R u109 Z659 109),Z4472,Z7579,(R u109 Z659 109)⟩,⟨(R u96 Z1653 96),(R Z5230 u87 87),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u45 Z2330 45),Z5749,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3220 64),(R Z6997 u92 92),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,(R (R Z7183 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1102,Z4750,Z7789,Z1102⟩,⟨Z1965,Z5456,Z1965,Z1965⟩,⟨(R Z2651 u20 20),(R (R Z6108 u16 16) u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u78 Z287 78),Z3829,(R (R (R Z7322 u16 16) u80 80) u92 92),(R u78 Z287 78)⟩,⟨(R u96 (R u84 Z1244 84) 96),Z4885,(R u96 (R u84 Z1244 84) 96),(R u96 (R u84 Z1244 84) 96)⟩,⟨Z2079,(R Z5552 u87 87),Z2079,Z2079⟩,⟨(R Z2835 u87 87),Z6722,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z475,Z4236,Z7425,Z475⟩,⟨Z1488,(R Z5010 u126 126),Z1488,Z1488⟩,⟨(R u107 Z2237 107),(R Z5644 u90 90),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3011 43),(R (R Z6918 u16 16) u80 80),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z724,Z4528,Z7601,Z724⟩,⟨Z1755,Z5247,Z1755,Z1755⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5804,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u64 Z3276 64),Z7049,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3654,Z7220,(R u65 Z130 65)⟩,⟨Z1125,Z4808,Z1125,Z1125⟩,⟨Z1990,Z5481,Z1990,Z1990⟩,⟨(R u84 Z2673 84),(R (R (R Z6256 u16 16) u80 80) u92 92),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z335,Z3876,(R (R Z7340 u16 16) u80 80),Z335⟩,⟨(R Z1305 u90 90),(R Z4901 u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2096,(R Z5571 u87 87),Z2096,Z2096⟩,⟨(R u64 Z2858 64),(R (R Z6770 u16 16) u80 80),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4364 u126 126),Z7454,(R u43 Z532 43)⟩,⟨Z1515,(R Z5040 u126 126),Z1515,Z1515⟩,⟨(R u107 Z2269 107),Z5686,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u64 Z3059 64),Z6938,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4616 u126 126),(R Z7648 u92 92),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1819 107),Z5289,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2508 113),(R Z5826 u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3359,Z7070,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,(R Z7131 u92 92),(R u65 Z23 65)⟩,⟨(R u84 Z1027 84),Z4692,Z7713,(R u84 Z1027 84)⟩,⟨Z1875,(R Z5312 u126 126),Z1875,Z1875⟩,⟨(R u49 Z2528 49),Z5853,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3718,Z7263,(R u84 Z183 84)⟩,⟨Z1151,(R Z4835 u90 90),Z1151,Z1151⟩,⟨Z2046,Z5503,Z2046,Z2046⟩,⟨Z2750,Z6428,Z2750,Z2750⟩⟩,⟨⟨(R Z378 u16 16),Z4033,(R (R Z7367 u16 16) u80 80),(R Z378 u16 16)⟩,⟨Z1326,Z4962,Z1326,Z1326⟩,⟨Z2195,(R Z5601 u90 90),Z2195,Z2195⟩,⟨(R u113 Z2924 113),(R Z6844 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4444 u90 90),Z7533,(R Z613 u80 80)⟩,⟨Z1591,Z5215,Z1591,Z1591⟩,⟨(R u45 Z2312 45),Z5734,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3145 109),Z6978,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3543,Z7163,(R u1 Z40 1)⟩,⟨(R Z1089 u87 87),Z4734,(R Z7764 u92 92),(R Z1089 u87 87)⟩,⟨(R u109 Z1925 109),(R Z5442 u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2588 49),(R Z5872 u126 126),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3765,(R (R Z7303 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1167,Z4872,Z1167,Z1167⟩,⟨Z2062,(R (R Z5520 u87 87) u90 90),Z2062,Z2062⟩,⟨Z2797,(R Z6564 u92 92),Z2797,Z2797⟩⟩,⟨⟨(R u1 Z414 1),Z4120,Z7411,(R u1 Z414 1)⟩,⟨(R Z1409 u92 92),(R Z4987 u90 90),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2224 43),(R Z5629 u90 90),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2986,(R (R Z6901 u16 16) u80 80),Z2986,Z2986⟩⟩,⟨⟨(R u78 Z703 78),Z4492,Z7584,(R u78 Z703 78)⟩,⟨(R (R u96 (R Z1675 u80 80) 96) u128 128),(R Z5234 u87 87),(R (R u96 (R Z1675 u80 80) 96) u128 128),(R (R u96 (R Z1675 u80 80) 96) u128 128)⟩,⟨(R u45 Z2335 45),Z5789,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3258 u128 128),Z7003,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3595,Z7190,(R u1 Z90 1)⟩,⟨Z1106,Z4776,Z7812,Z1106⟩,⟨Z1972,Z5460,Z1972,Z1972⟩,⟨Z2659,Z6176,Z2659,Z2659⟩⟩,⟨⟨(R u78 Z291 78),Z3848,(R (R Z7326 u16 16) u80 80),(R u78 Z291 78)⟩,⟨Z1254,Z4889,Z1254,Z1254⟩,⟨Z2084,(R (R Z5557 u87 87) u126 126),Z2084,Z2084⟩,⟨(R Z2839 u87 87),Z6740,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z485 u14 14),(R Z4248 u126 126),Z7436,(R Z485 u14 14)⟩,⟨Z1494,Z5026,Z1494,Z1494⟩,⟨(R u107 Z2241 107),(R (R Z5648 u90 90) u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3028 107),(R (R Z6923 u16 16) u80 80),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z748 u16 16),Z4538,Z7608,(R Z748 u16 16)⟩,⟨Z1774,Z5264,Z1774,Z1774⟩,⟨Z2435,(R Z5812 u126 126),Z2435,Z2435⟩,⟨Z3318,(R (R Z7056 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z148,Z3674,Z7227,Z148⟩,⟨Z1129,Z4812,Z1129,Z1129⟩,⟨Z1994,Z5487,Z1994,Z1994⟩,⟨(R u49 Z2688 49),Z6298,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z348,Z3884,(R (R Z7345 u16 16) u80 80),Z348⟩,⟨Z1310,(R Z4924 u90 90),Z1310,Z1310⟩,⟨Z2100,(R Z5576 u87 87),Z2100,Z2100⟩,⟨Z2870,(R (R Z6775 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨(R u107 Z548 107),(R Z4388 u87 87),Z7458,(R u107 Z548 107)⟩,⟨Z1524,Z5047,Z1524,Z1524⟩,⟨(R u107 Z2273 107),Z5699,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3067,Z6943,Z3067,Z3067⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4628,Z7657,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,Z5293,Z1837,Z1837⟩,⟨(R u113 Z2512 113),(R Z5833 u126 126),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3394,Z7082,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3493,Z7137,(R u65 Z27 65)⟩,⟨(R (R u84 Z1036 84) u92 92),(R Z4702 u126 126),Z7725,(R (R u84 Z1036 84) u92 92)⟩,⟨Z1884,(R Z5425 u87 87),Z1884,Z1884⟩,⟨(R u113 Z2549 113),(R Z5860 u126 126),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3733,Z7283,(R u84 Z187 84)⟩,⟨Z1155,Z4845,Z1155,Z1155⟩,⟨Z2050,Z5507,Z2050,Z2050⟩,⟨Z2763,(R Z6494 u92 92),Z2763,Z2763⟩⟩,⟨⟨Z386,(R Z4042 u126 126),(R (R Z7374 u16 16) u80 80),Z386⟩,⟨Z1333,(R (R Z4966 u87 87) u90 90),Z1333,Z1333⟩,⟨Z2202,(R (R Z5606 u90 90) u126 126),Z2202,Z2202⟩,⟨Z2942,Z6851,Z2942,Z2942⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4454 u90 90),Z7554,(R (R Z617 u80 80) u92 92)⟩,⟨(R u96 Z1602 96),Z5219,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u109 Z2317 109),(R Z5741 u126 126),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3153 u126 126),Z6985,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3569,(R (R Z7174 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z1094 u87 87),Z4742,Z7776,(R Z1094 u87 87)⟩,⟨Z1939,Z5447,Z1939,Z1939⟩,⟨(R u113 Z2614 113),Z6042,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z247,Z3794,(R (R Z7308 u16 16) u80 80),Z247⟩,⟨Z1205,Z4876,Z1205,Z1205⟩,⟨Z2066,(R Z5529 u87 87),Z2066,Z2066⟩,⟨Z2810,Z6592,Z2810,Z2810⟩⟩,⟨⟨(R u65 Z440 65),(R Z4202 u90 90),Z7415,(R u65 Z440 65)⟩,⟨Z1417,Z4998,Z1417,Z1417⟩,⟨(R u107 Z2228 107),(R Z5634 u90 90),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2996 u90 90),Z6906,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u78 Z716 78),Z4500,(R Z7590 u92 92),(R u78 Z716 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5239 u90 90),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5793,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3263,Z7012,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3633,Z7194,(R u65 Z115 65)⟩,⟨Z1110,Z4781,Z7827,Z1110⟩,⟨Z1981,Z5473,Z1981,Z1981⟩,⟨(R u84 Z2664 84),(R (R Z6233 u16 16) u80 80),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z308,Z3859,(R (R Z7330 u16 16) u80 80),Z308⟩,⟨Z1260,Z4893,Z1260,Z1260⟩,⟨Z2088,(R Z5563 u87 87),Z2088,Z2088⟩,⟨Z2846,Z6751,Z2846,Z2846⟩⟩,⟨⟨(R u78 Z498 78),Z4344,Z7442,(R u78 Z498 78)⟩,⟨Z1499,Z5030,Z1499,Z1499⟩,⟨(R u43 Z2245 43),(R (R Z5652 u90 90) u126 126),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3037 107),(R (R Z6928 u16 16) u80 80),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4546 u126 126),Z7628,(R Z772 u80 80)⟩,⟨Z1780,Z5279,Z1780,Z1780⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z5816 u126 126),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3325,(R (R Z7060 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3682,Z7234,(R Z162 u20 20)⟩,⟨Z1133,(R Z4821 u87 87),Z1133,Z1133⟩,⟨Z2006,Z5491,Z2006,Z2006⟩,⟨(R u113 Z2713 113),Z6308,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3984,(R (R (R Z7353 u16 16) u80 80) u92 92),(R Z352 u87 87)⟩,⟨Z1314,Z4931,Z1314,Z1314⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5580 u87 87),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2878,Z6797,Z2878,Z2878⟩⟩,⟨⟨(R u107 Z557 107),(R Z4404 u87 87),Z7477,(R u107 Z557 107)⟩,⟨(R u96 (R u78 Z1548 78) 96),Z5051,(R u96 (R u78 Z1548 78) 96),(R u96 (R u78 Z1548 78) 96)⟩,⟨(R u107 Z2277 107),(R Z5703 u126 126),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3080,Z6959,Z3080,Z3080⟩⟩,⟨⟨Z956,(R Z4644 u126 126),Z7683,Z956⟩,⟨Z1849,Z5299,Z1849,Z1849⟩,⟨(R u113 Z2516 113),(R Z5837 u126 126),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3412,Z7098,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3500,Z7141,(R u65 Z31 65)⟩,⟨(R (R u84 Z1041 84) u92 92),(R Z4714 u126 126),(R Z7737 u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1888,(R (R Z5429 u87 87) u126 126),Z1888,Z1888⟩,⟨(R u113 Z2553 113),(R Z5864 u126 126),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3756,(R (R Z7295 u16 16) u80 80),(R u1 Z200 1)⟩,⟨Z1159,Z4853,Z1159,Z1159⟩,⟨Z2054,(R (R Z5512 u87 87) u90 90),Z2054,Z2054⟩,⟨(R Z2782 u126 126),Z6520,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z395,Z4062,(R (R Z7379 u16 16) u80 80),Z395⟩,⟨Z1365,(R Z4976 u87 87),Z1365,Z1365⟩,⟨Z2206,(R Z5621 u90 90),Z2206,Z2206⟩,⟨Z2959,Z6874,Z2959,Z2959⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4462 u90 90) u126 126),Z7569,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1610,(R Z5223 u87 87),Z1610,Z1610⟩,⟨(R u109 Z2326 109),(R Z5745 u126 126),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3173 64),(R Z6992 u92 92),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R (R (R Z7178 u16 16) u80 80) u92 92),(R u65 Z66 65)⟩,⟨Z1098,Z4746,Z7783,Z1098⟩,⟨Z1956,Z5451,Z1956,Z1956⟩,⟨Z2636,Z6070,Z2636,Z2636⟩⟩,⟨⟨(R u78 Z275 78),Z3816,(R (R Z7317 u16 16) u80 80),(R u78 Z275 78)⟩,⟨(R u84 Z1239 84),(R Z4881 u126 126),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2070,(R Z5538 u87 87),Z2070,Z2070⟩,⟨Z2821,Z6714,Z2821,Z2821⟩⟩,⟨⟨Z459,Z4220,Z7420,Z459⟩,⟨(R (R Z1435 u20 20) u32 32),Z5004,(R (R Z1435 u20 20) u32 32),(R (R Z1435 u20 20) u32 32)⟩,⟨(R u107 Z2233 107),(R Z5640 u90 90),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3002 43),Z6912,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z4508 u126 126),Z7597,(R (R u78 Z720 78) u80 80)⟩,⟨Z1731,(R Z5243 u90 90),Z1731,Z1731⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5799,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u64 Z3269 64),Z7023,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3641,Z7215,(R u65 Z125 65)⟩,⟨Z1114,Z4804,Z1114,Z1114⟩,⟨Z1985,Z5477,Z1985,Z1985⟩,⟨(R u84 Z2669 84),(R (R Z6242 u16 16) u80 80),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z328,Z3868,(R (R Z7336 u16 16) u80 80),Z328⟩,⟨Z1279,Z4897,Z1279,Z1279⟩,⟨Z2092,(R Z5567 u87 87),Z2092,Z2092⟩,⟨Z2853,(R (R Z6765 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z512,Z4356,(R Z7449 u92 92),Z512⟩,⟨Z1506,Z5035,Z1506,Z1506⟩,⟨(R u43 Z2249 43),Z5676,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3047,Z6934,Z3047,Z3047⟩⟩,⟨⟨Z776,Z4596,Z7639,Z776⟩,⟨(R u43 Z1789 43),Z5284,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2496 49),(R Z5821 u126 126),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3339,(R (R Z7065 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3691,Z7242,(R Z167 u20 20)⟩,⟨Z1139,(R Z4825 u87 87),Z1139,Z1139⟩,⟨Z2021,Z5495,Z2021,Z2021⟩,⟨(R u113 Z2720 113),Z6316,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z357,Z4004,(R (R (R Z7358 u16 16) u80 80) u92 92),Z357⟩,⟨Z1318,(R Z4952 u87 87),Z1318,Z1318⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5584 u87 87) u126 126),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2887 u128 128),Z6813,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z579,(R (R Z4414 u87 87) u126 126),(R Z7491 u92 92),Z579⟩,⟨Z1583,Z5055,Z1583,Z1583⟩,⟨(R u45 Z2299 45),(R Z5707 u126 126),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3102 u92 92),Z6963,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u84 Z970 84),Z4660,(R Z7693 u92 92),(R u84 Z970 84)⟩,⟨Z1856,Z5304,Z1856,Z1856⟩,⟨(R u113 Z2520 113),Z5842,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3432,Z7107,Z3432,Z3432⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30685 ok30685)
