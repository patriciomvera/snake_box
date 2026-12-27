import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s13509 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 7674611223571009454092) (lf 1106053) (lf 1106053)) (lf 53331750412361) (lf 3539321) (lf 109955994976284)) (node (node (lf 12013723795) (lf 8707628904894762926116) (lf 12013723795) (lf 12013723795)) (lf 1827037) (lf 136352529055784) (lf 9371900839435329765406)) (node (lf 126456052375714) (lf 16040943787) (lf 1143997876691730448) (lf 1008922871206674476)) (node (lf 33539064487979) (lf 1148555360443678942) (lf 1117009263874179088) (lf 1144030862041055308))) (node (node (node (lf 11074117765) (lf 765690006139650062) (lf 11074117765) (lf 11074117765)) (lf 64327135043605) (lf 116561319460880) (lf 5100699676)) (node (node (lf 10671562903) (lf 765703200279183398) (lf 10671562903) (lf 10671562903)) (lf 778319) (lf 136350381572148) (lf 102258474123304)) (node (lf 33538124898317) (lf 15906709713) (lf 2953117712) (lf 954865381221548078)) (node (lf 34638576082975) (lf 3375389) (lf 837753097467297816) (lf 5460866824533992112136))) (node (node (node (lf 109961364447364) (lf 81368021696532) (lf 109961364447364) (lf 109961364447364)) (lf 2023641) (lf 1008913529116033048) (lf 1117009263874179100)) (node (node (lf 3959660571) (lf 1062942977796046890) (lf 3959660571) (lf 3959660571)) (lf 1876163) (lf 1116994973108994106) (lf 5100650540)) (node (lf 32439284441139) (lf 1117027414004498644) (lf 123151745122320) (lf 1008908577555300404)) (node (lf 5302198343) (lf 3391803) (lf 7822239225953552613400) (lf 801715504489578504))) (node (node (node (lf 25840603766799) (lf 11945869362) (lf 25840603766799) (lf 25840603766799)) (lf 8120901657) (lf 136352529055772) (lf 819741997224329246)) (node (node (lf 122056462254230) (lf 1071971067906097212) (lf 122056462254230) (lf 122056462254230)) (lf 16443547845) (lf 1144027568137027662) (lf 954863182198259756)) (node (lf 11363716799950764670996) (lf 1121531563521933528) (lf 837769590141796368) (lf 9371900852629469298742)) (node (lf 100344237589254090412032012) (lf 3424597) (lf 1008893184392282140) (lf 107761535320076)))) (node (node (node (node (lf 1597573) (lf 76969975185420) (lf 1597573) (lf 1597573)) (lf 44535388905489) (lf 3383707) (lf 123151745122332)) (node (node (lf 46732801155093) (lf 8707664933691781955620) (lf 46732801155093) (lf 46732801155093)) (lf 2056347) (lf 136352529055788) (lf 102258474057768)) (node (lf 57727112241189) (lf 13429720636300764741676) (lf 3489890320) (lf 1144037459110920236)) (node (lf 138001260109995) (lf 8523817057) (lf 83566373601304) (lf 9372062998708729348180))) (node (node (node (lf 13221798021) (lf 90169885884436) (lf 13221798021) (lf 13221798021)) (lf 8117540287063797563540) (lf 107212584484888) (lf 100060658843676)) (node (node (lf 12282224791) (lf 9002812839971183280166) (lf 12282224791) (lf 12282224791)) (lf 1827023) (lf 927848737836482614) (lf 139646432870440)) (node (lf 59927477723173) (lf 130857723298000) (lf 5100601360) (lf 139646433067054)) (node (lf 69823216672815) (lf 3522845) (lf 1008889885857513496) (lf 7674476113383164837896))) (node (node (node (lf 11476885643) (lf 97867541135396) (lf 11476885643) (lf 11476885643)) (lf 2023623) (lf 10939170844) (lf 819741997224230942)) (node (node (lf 12550660251) (lf 97860696113202) (lf 12550660251) (lf 12550660251)) (lf 1892547) (lf 927851487487967304) (lf 136347495284780)) (node (lf 1089973376418857106) (lf 16712130803) (lf 116553870065680) (lf 136347495530548)) (node (lf 99135754527527676485877828) (lf 3375433) (lf 9371783742546483036184) (lf 1044909887320457224))) (node (node (node (lf 113259295359110) (lf 15570108476) (lf 113259295359110) (lf 113259295359110)) (lf 14564368537) (lf 878304192522305566) (lf 954849988058710046)) (node (lf 352291) (lf 15638257863) (lf 1117015865977405536) (lf 102259682132012)) (node (lf 11437512784544503578646) (lf 2056427) (lf 1144014369366392848) (lf 954865381221695546)) (node (lf 100949364644900102929465414) (lf 3391835) (lf 3087335452) (lf 134149814779916)))) (node (node (node (node (lf 1204363) (lf 1062926485121630220) (lf 1204363) (lf 1204363)) (lf 15101206735) (lf 107212987154448) (lf 100059182383132)) (node (node (lf 116558434312338) (lf 1044925280483246116) (lf 116558434312338) (lf 116558434312338)) (lf 6510321693) (lf 113262784528430) (lf 123151745122344)) (node (lf 90068884478223274941366282) (lf 69826438094895) (lf 136347495137296) (lf 5100699694)) (node (lf 137451504222362) (lf 3457297) (lf 711652307498156056) (lf 1004392886252634124))) (node (node (node (lf 1122313) (lf 6567779561946705330196) (lf 1122313) (lf 1122313)) (lf 729111) (lf 107212584615960) (lf 954865381221548060)) (node (node (lf 1261056275853262868) (lf 1062940778772791334) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 12986944728738600517712) (lf 1144021519950659638) (lf 954873077803057192)) (node (lf 61026049810471) (lf 9224480056519836713138) (lf 136347495235600) (lf 1144030862041055278)) (node (lf 1630403) (lf 3473695) (lf 954846689523777560) (lf 666607515668217864))) (node (node (node (lf 42334217707533) (lf 114360215797796) (lf 42334217707533) (lf 42334217707533)) (lf 6510288981) (lf 102265520603164) (lf 86864908615710)) (node (node (lf 10478164998020038606860) (lf 1098976173398392882) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 8929278100447367282850) (lf 113262784528460) (lf 5100699692)) (node (lf 64325524299827) (lf 17114783975) (lf 100059182432272) (lf 1144030862041055284)) (node (lf 8560262142083443769540) (lf 3375437) (lf 8265096191712208519192) (lf 639588116927201292))) (node (node (node (lf 44531361898509) (lf 127557308317776) (lf 44531361898509) (lf 44531361898509)) (lf 16711885001) (lf 954870333990141982) (lf 7822239229252087496734)) (node (lf 1466531) (lf 66527500509225) (lf 711652306021711888) (lf 954873077803057196)) (node (lf 1499289) (lf 16443613405) (lf 954873077803057168) (lf 8265096210403906191418)) (node (lf 8781650092566125297862) (lf 3473761) (lf 5100601372) (lf 7674584201973245181964)))) (node (node (node (node (lf 1597587) (lf 7674728317161321299980) (lf 1597587) (lf 1597587)) (lf 1745107) (lf 102265520603152) (lf 139646432821276)) (node (node (lf 1237015) (lf 1062939679261179940) (lf 1237015) (lf 1237015)) (lf 15101305045) (lf 13086851124) (lf 5100650536)) (node (lf 1053944578863022218) (lf 16040960233) (lf 837756396002066448) (lf 136347495333934)) (node (lf 33538661785629) (lf 3424537) (lf 954846689523728408) (lf 679998))) (node (node (node (lf 40134926082057) (lf 765693304540315668) (lf 40134926082057) (lf 40134926082057)) (lf 974871) (lf 900827138058944536) (lf 136347495530524)) (node (node (lf 10268876937) (lf 8707664936990316838954) (lf 10268876937) (lf 10268876937)) (lf 123709958062288) (lf 927848738104918074) (lf 3490037804)) (node (lf 61027123585063) (lf 16443662549) (lf 100059182366736) (lf 1008906378532012084)) (node (lf 954873085387358340) (lf 3359031) (lf 954846689523826712) (lf 6567788562548890320904))) (node (node (node (lf 1155210) (lf 11140579366) (lf 1155210) (lf 1155210)) (lf 8120967257) (lf 113262784528412) (lf 1008893184392396830)) (node (node (lf 10551960982613777399830) (lf 130849266188348) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 15638241477) (lf 139651063988300) (lf 136347495333932)) (node (lf 33538661720085) (lf 8121147497) (lf 116553870114832) (lf 954863182198439990)) (node (lf 59928820162629) (lf 3440975) (lf 86864103194652) (lf 91268860657676))) (node (node (node (lf 1225023080250851340) (lf 6567806592340562624548) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 679963) (lf 10939105320) (lf 1144001175227039774)) (node (lf 15302172834) (lf 7315742763) (lf 837753097467133968) (lf 123151745384492)) (node (lf 1531963) (lf 16779149532) (lf 139646433067024) (lf 7822347338732888768584)) (node (lf 1712209) (lf 3482023) (lf 3087368220) (lf 747674508118507532))))) (node (node (node (node (node (lf 1138821) (lf 8707628891700623392780) (lf 1138821) (lf 1138821)) (lf 44535523123217) (lf 3187075) (lf 5100634140)) (node (node (lf 1220629) (lf 801730897652367396) (lf 1220629) (lf 1220629)) (lf 1810635) (lf 102265520603180) (lf 3087368232)) (node (lf 126455045701766) (lf 16846250155) (lf 86863432089616) (lf 1117009263874179116)) (node (lf 34638576115755) (lf 140204511772894) (lf 1144030862041055248) (lf 9371900865823608832078))) (node (node (node (lf 13221601413) (lf 936826793187835918) (lf 13221601413) (lf 13221601413)) (lf 102762089264516544363790356) (lf 123158389325840) (lf 123151745187868)) (node (node (lf 12282175639) (lf 801731997163995174) (lf 12282175639) (lf 12282175639)) (lf 1040479) (lf 136352529055796) (lf 116553870114856)) (node (lf 59927477723179) (lf 1941737) (lf 3087335440) (lf 116553870311470)) (node (lf 69823216705583) (lf 3391773) (lf 900803493190008856) (lf 76974940848136))) (node (node (node (lf 2885787659) (lf 1098959680723976212) (lf 2885787659) (lf 2885787659)) (lf 1777815) (lf 1116999920173121560) (lf 1144030862041055260)) (node (node (lf 3959676955) (lf 1071950177185005610) (lf 3959676955) (lf 3959676955)) (lf 1876131) (lf 1116999922454822970) (lf 113254932529196)) (node (lf 837769598262853778) (lf 8523817079) (lf 136347495268368) (lf 1116994970222805044)) (node (lf 13893181639) (lf 3440955) (lf 837753098675372056) (lf 8560090965708674318344))) (node (node (node (lf 43432789811215) (lf 11945885746) (lf 43432789811215) (lf 43432789811215)) (lf 15101272277) (lf 139651063988252) (lf 837756396002246686)) (node (node (lf 122056462254222) (lf 1071984262045827132) (lf 122056462254222) (lf 122056462254222)) (lf 16443547813) (lf 1008922877850550356) (lf 1008906378532012076)) (node (lf 1499191) (lf 8523833403) (lf 100060658843664) (lf 9150593966940080570422)) (node (lf 100344827939109294114947084) (lf 3539285) (lf 1116979577059786780) (lf 114358605185036)))) (node (node (node (node (lf 1138823) (lf 882782497342455820) (lf 1138823) (lf 1138823)) (lf 53331750395921) (lf 3473791) (lf 136347495268380)) (node (node (lf 46732801187861) (lf 9002812838871671652388) (lf 46732801187861) (lf 46732801187861)) (lf 9224371956932425629850) (lf 139648916504620) (lf 109955994976296)) (node (lf 57727112241161) (lf 1941739) (lf 100059182235664) (lf 1144050653250650156)) (node (lf 102816283967642) (lf 3547567) (lf 83567984214040) (lf 666609716234977292))) (node (node (node (lf 11208302727) (lf 97866467393556) (lf 11208302727) (lf 11208302727)) (lf 9003002018649834406036) (lf 878288798956634136) (lf 954863182198259740)) (node (node (lf 1253401) (lf 91263626346534) (lf 1253401) (lf 1253401)) (lf 2089183) (lf 1008913531129298998) (lf 954863182198259752)) (node (lf 59926403915789) (lf 16443662515) (lf 113254932480016) (lf 954876376337989678)) (node (lf 69823216672799) (lf 3359007) (lf 1116976278525018136) (lf 8559919828922833928200))) (node (node (node (lf 13624500363) (lf 11006345252) (lf 13624500363) (lf 13624500363)) (lf 2023575) (lf 13086654492) (lf 954849988058611742)) (node (node (lf 12550627467) (lf 882803388063383602) (lf 12550627467) (lf 12550627467)) (lf 1990891) (lf 954873085252239432) (lf 139646432821292)) (node (lf 8929061901273685835922) (lf 17114800375) (lf 123151745138704) (lf 139646433067060)) (node (lf 99135164195684672269221896) (lf 3408201) (lf 7822320290746845429784) (lf 1062924286098374664))) (node (node (node (lf 113260302033034) (lf 15838576700) (lf 113260302033034) (lf 113260302033034)) (lf 15101272265) (lf 900827138461597726) (lf 1008893184392462366)) (node (lf 1351843) (lf 16577781927) (lf 1144037463741677664) (lf 1008908577555300396)) (node (lf 11437512784544503480342) (lf 2056379) (lf 954865381221548048) (lf 1116994970222952506)) (node (lf 100948774286038799349235726) (lf 3375457) (lf 3489988636) (lf 6272631652368769122316)))) (node (node (node (node (lf 1335435) (lf 1071933684510588940) (lf 1335435) (lf 1335435)) (lf 15101206729) (lf 10939170832) (lf 116553870065692)) (node (node (lf 954846693886673028) (lf 1062939679261163556) (lf 954846693886673028) (lf 954846693886673028)) (lf 6241820749) (lf 123158389325870) (lf 136347495268392)) (node (lf 102266058326154) (lf 17114718443) (lf 139646432673808) (lf 113254932578350)) (node (lf 33539064504365) (lf 3522833) (lf 7822131139562495524888) (lf 122604942229516))) (node (node (node (lf 22541666230281) (lf 738671706776043540) (lf 22541666230281) (lf 22541666230281)) (lf 680007) (lf 107212584681496) (lf 1116994970222805020)) (node (node (lf 10330573011789929414664) (lf 1071947978161750054) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1013431976714764496) (lf 900822190994817082) (lf 1008922871206674472)) (node (lf 61027123585067) (lf 2007157) (lf 139646432772112) (lf 837769590141796404)) (node (lf 1663171) (lf 3490079) (lf 819738698689445912) (lf 107761266884616))) (node (node (node (lf 42334217805837) (lf 129753378816036) (lf 42334217805837) (lf 42334217805837)) (lf 5973385289) (lf 107214866432028) (lf 819741997224263710)) (node (node (lf 85837127663780156267462668) (lf 1044932977064656946) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1876069) (lf 116561319460940) (lf 113254932578348)) (node (lf 29140480991253) (lf 17114783927) (lf 102258474123280) (lf 1117015860944044084)) (node (lf 7969930299079227113608) (lf 3391821) (lf 9150539907251877609496) (lf 81373255860236))) (node (node (node (lf 44531361898505) (lf 6567788577942053109796) (lf 44531361898505) (lf 44531361898505)) (lf 14564270233) (lf 1008913529518686238) (lf 7822257243650597011486)) (node (lf 1351717) (lf 16712016103) (lf 83565836697616) (lf 1008916274136809516)) (node (lf 2039991) (lf 137455329968348) (lf 1144024264971190288) (lf 9150539925943575281722)) (node (lf 8191291231262545068174) (lf 3514795) (lf 116553870016540) (lf 8707601870102859120652)))) (node (node (node (node (lf 7158066364012550996100) (lf 114358739402766) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1728707) (lf 107214866432016) (lf 100059182432284)) (node (node (lf 2080579607) (lf 1071946878650138660) (lf 2080579607) (lf 2080579607)) (lf 1843421) (lf 113262784528436) (lf 123151745138728)) (node (lf 33538124898341) (lf 1958125) (lf 954849988058529808) (lf 139646432870446)) (node (lf 34638576148527) (lf 3473689) (lf 83565971079192) (lf 122606552842276))) (node (node (node (lf 83572078723204) (lf 801722101559345172) (lf 83572078723204) (lf 83572078723204)) (lf 103367511432038938879508502) (lf 107212584878104) (lf 139646433067036)) (node (node (lf 972861642219094152) (lf 93462649602090) (lf 972861642219094152) (lf 972861642219094152)) (lf 1892581) (lf 954870335869190202) (lf 100059182383148)) (node (lf 61026049777679) (lf 16712114405) (lf 102258474057744) (lf 1116992771199516724)) (node (lf 1026930679425286276) (lf 3408183) (lf 1008889885857579032) (lf 747672308961034248))) (node (node (node (lf 9463480452) (lf 114360350015526) (lf 9463480452) (lf 9463480452)) (lf 6510288921) (lf 116559171977244) (lf 1116979577059901470)) (node (node (lf 10551960982613777399822) (lf 936856480001851452) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 16443613413) (lf 954876383787122766) (lf 139646432870444)) (node (lf 64325524299813) (lf 8121131113) (lf 123151745187856) (lf 1116992771199696950)) (node (lf 44535388872717) (lf 3457359) (lf 86864371630108) (lf 93467883945996))) (node (node (node (lf 1225023080250851336) (lf 765702100633337892) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 614427) (lf 13086588968) (lf 7822347315643144585246)) (node (lf 125355399856260) (lf 16040960235) (lf 83567984181264) (lf 136347495530540)) (node (lf 34638710399027) (lf 16376496348) (lf 954876376337989648) (lf 9371900862525073948744)) (node (lf 44535523156041) (lf 3408249) (lf 3490021404) (lf 6567806579146423091212))))) (node (node (node (node (node (lf 1204357) (lf 801717703512834060) (lf 1204357) (lf 1204357)) (lf 53331750412305) (lf 3416479) (lf 113254932512796)) (node (node (lf 29139004497941) (lf 801730897786585124) (lf 29139004497941) (lf 29139004497941)) (lf 2056413) (lf 123156241842220) (lf 3490021416)) (node (lf 1035927981061849222) (lf 15772246187) (lf 2953019408) (lf 1144030862041055276)) (node (lf 94905178124558541550665754) (lf 140204511707358) (lf 1144050653250650128) (lf 9150593983432754987092))) (node (node (node (lf 11074183301) (lf 1044913185855340558) (lf 11074183301) (lf 11074183301)) (lf 102762974726248130400632852) (lf 136352529055760) (lf 136347495333916)) (node (node (lf 10671546515) (lf 801731997298212902) (lf 10671546515) (lf 10671546515)) (lf 778271) (lf 139651063988276) (lf 123151745187880)) (node (lf 59926403964941) (lf 1941713) (lf 3489988624) (lf 123151745384494)) (node (lf 69823216705567) (lf 3440925) (lf 83567984345112) (lf 630578718649188360))) (node (node (node (lf 11476770955) (lf 91270471270436) (lf 11476770955) (lf 11476770955)) (lf 1827015) (lf 1144021517937393688) (lf 86864371712030)) (node (node (lf 10671579283) (lf 936842186350641194) (lf 10671579283) (lf 10671579283)) (lf 1925351) (lf 1144021520219095098) (lf 116553870065708)) (node (lf 1089973376620322978) (lf 8121147447) (lf 139646432804880) (lf 1144016568389681204)) (node (lf 1646665) (lf 3506491) (lf 7822257240352062128152) (lf 74770951929864))) (node (node (node (lf 43433863553039) (lf 134152364916786) (lf 43433863553039) (lf 43433863553039)) (lf 14564368585) (lf 107212987285534) (lf 900806791724957726)) (node (node (lf 122056462221454) (lf 1071986461069115452) (lf 122056462221454) (lf 122056462221454)) (lf 15369543845) (lf 1117009268907638868) (lf 1116992771199516716)) (node (lf 11437260579116744491030) (lf 2089211) (lf 954863182198259728) (lf 7822320309438543102010)) (node (lf 61028331806735) (lf 3539287) (lf 1144001175226662940) (lf 129751768203276)))) (node (node (node (node (lf 1335431) (lf 936825693676208140) (lf 1335431) (lf 1335431)) (lf 123709085573321) (lf 107212584452112) (lf 139646432804892)) (node (node (lf 83572884127876) (lf 90164114718756) (lf 83572884127876) (lf 83572884127876)) (lf 6510321749) (lf 10939170862) (lf 5100634152)) (node (lf 57727112224777) (lf 1941733) (lf 102258473926672) (lf 100059182432302)) (node (lf 137451504287914) (lf 3375377) (lf 954846689523630104) (lf 9395920908))) (node (node (node (lf 11208351879) (lf 9932619796) (lf 11208351879) (lf 11208351879)) (lf 9003002017000365523092) (lf 107212584583192) (lf 1116992771199516700)) (node (node (lf 1261021641035644936) (lf 936839987327369254) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1826975) (lf 1116992774085738550) (lf 1144014369366392872)) (node (lf 59927477723149) (lf 16577880243) (lf 116553870016528) (lf 1008922871206674478)) (node (lf 69823216607263) (lf 3408159) (lf 1143997876691894296) (lf 639585917903945736))) (node (node (node (lf 24740957921293) (lf 11006361636) (lf 24740957921293) (lf 24740957921293)) (lf 9076798002143725928598) (lf 100066497314844) (lf 1144001175226744862)) (node (node (lf 10478164980977407000588) (lf 1044932977064640562) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1925315) (lf 1008916280780783688) (lf 100059182432300)) (node (lf 33538661834789) (lf 16712130791) (lf 136347495284752) (lf 1008922871206674484)) (node (lf 99135754527527676485877768) (lf 3424585) (lf 954846689524023320) (lf 1071931485487333384))) (node (node (node (lf 113260302033030) (lf 16375513148) (lf 113260302033030) (lf 113260302033030)) (lf 16711950553) (lf 107212987531294) (lf 1116979577059967006)) (node (lf 1368227) (lf 15503777959) (lf 1144050657881211000) (lf 1116994970222805036)) (node (lf 12282388647) (lf 17114816699) (lf 1116994970222805008) (lf 7822347331036307374138)) (node (lf 100949364644900102929465358) (lf 3408225) (lf 100059182333980) (lf 6567779557548658819084)))) (node (node (node (node (lf 1597579) (lf 882782497342472204) (lf 1597579) (lf 1597579)) (lf 123159329751240) (lf 13086654480) (lf 123151745138716)) (node (node (lf 116558232961156) (lf 1071946878650122276) (lf 116558232961156) (lf 116558232961156)) (lf 6241820701) (lf 102265520603188) (lf 139646432804904)) (node (lf 128655344099490) (lf 17114718439) (lf 86864908501008) (lf 116553870114862)) (node (lf 33539064504349) (lf 3375385) (lf 83565836828696) (lf 1062972117002059788))) (node (node (node (lf 40133852274697) (lf 9002749779680795328532) (lf 40133852274697) (lf 40133852274697)) (lf 974919) (lf 837759151089598488) (lf 954873077803057180)) (node (node (lf 1261056275853262856) (lf 801734196187250730) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 123709958095064) (lf 900827140340645946) (lf 1117009263874179112)) (node (lf 61026049810447) (lf 66528305913909) (lf 3087368208) (lf 100060658843700)) (node (lf 46734412161093) (lf 3162411) (lf 837753097467363352) (lf 738665109706276872))) (node (node (node (lf 9463480452) (lf 134151425392676) (lf 9463480452) (lf 9463480452)) (lf 8120901717) (lf 109964249595932) (lf 86866519228446)) (node (node (lf 1302559) (lf 127550328651836) (lf 1302559) (lf 1302559)) (lf 15906709733) (lf 123158389325900) (lf 116553870114860)) (node (lf 64324987412517) (lf 9372063017957968363702) (lf 109955995041808) (lf 1144037459110920244)) (node (lf 8560262138234951729288) (lf 3359055) (lf 9371900836136794882072) (lf 666609714825691148))) (node (node (node (lf 44531361882121) (lf 747687702123823140) (lf 44531361882121) (lf 44531361882121)) (lf 761931) (lf 1116999920575774750) (lf 954849988058906654)) (node (lf 29140078370853) (lf 16712016073) (lf 83566373568528) (lf 1144024264971190316)) (node (lf 2039961) (lf 16779215084) (lf 116553870311440) (lf 9371900854828492554298)) (node (lf 8781650092566125297806) (lf 3539297) (lf 123151745089564) (lf 6567788564747913576460)))) (node (node (node (node (lf 11074084997) (lf 738668408241160206) (lf 11074084997) (lf 11074084997)) (lf 1990867) (lf 109964249595920) (lf 102258474123292)) (node (node (lf 3691192343) (lf 6567806593440074252326) (lf 3691192343) (lf 3691192343)) (lf 1810645) (lf 116561319460916) (lf 136347495284776)) (node (lf 24741897609229) (lf 1958121) (lf 1116979577059786768) (lf 100060658843694)) (node (lf 34638576148511) (lf 3490073) (lf 83566373732376) (lf 1062972118612672548))) (node (node (node (lf 900803497552822404) (lf 8560090972305744085012) (lf 900803497552822404) (lf 900803497552822404)) (lf 1827033) (lf 927848735823216664) (lf 954876376337989660)) (node (node (lf 1269787) (lf 936842186350624810) (lf 1269787) (lf 1269787)) (lf 1925349) (lf 1008908582051905594) (lf 102258474074156)) (node (lf 61027123585039) (lf 16712114389) (lf 109955994976272) (lf 102259682132020)) (node (lf 1026937276495052932) (lf 3424567) (lf 1116976278525083672) (lf 765686707470549000))) (node (node (node (lf 1155204) (lf 11408998442) (lf 1155204) (lf 1155204)) (lf 8120901705) (lf 116561319460892) (lf 1144001175226777630)) (node (node (lf 10551960982613777367054) (lf 1062957271447273532) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 15906676933) (lf 1008919579315667022) (lf 837769590141796396)) (node (lf 64325524299797) (lf 13872496543863466164312) (lf 136347495333904) (lf 8265096208204882935862)) (node (lf 59928820162573) (lf 3375445) (lf 86864908501020) (lf 9395732492))) (node (node (node (lf 1225023080250834952) (lf 765702100767555620) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 1007643) (lf 113262784528424) (lf 8265096195010743402526)) (node (lf 30239724216359) (lf 16846266603) (lf 954846689523597328) (lf 139646433067052)) (node (lf 34638710399019) (lf 8523735103) (lf 1144027563506122768) (lf 1008922871206674508)) (node (lf 53331750412365) (lf 3449251) (lf 100059182366748) (lf 765688906493804556))))) (node (node (node (node (node (lf 1335429) (lf 8707664920497642422284) (lf 1335429) (lf 1335429)) (lf 53331750395977) (lf 3359103) (lf 116553870049308)) (node (node (lf 46731190542357) (lf 8560090981101837107236) (lf 46731190542357) (lf 46731190542357)) (lf 1810587) (lf 136350381572140) (lf 100059182366760)) (node (lf 22542605918217) (lf 1941613) (lf 3087237136) (lf 1117015860944044076)) (node (lf 94905178124558541550600218) (lf 140204243271902) (lf 83565836730392) (lf 9371954912317672259668))) (node (node (node (lf 13221666949) (lf 1062927584633257998) (lf 13221666949) (lf 13221666949)) (lf 9003002018649834406084) (lf 139651063988240) (lf 139646432870428)) (node (node (lf 10671546503) (lf 8560090982201348735014) (lf 10671546503) (lf 10671546503)) (lf 1843423) (lf 878304194132918326) (lf 136347495333928)) (node (lf 33538124849165) (lf 1908945) (lf 102258474024976) (lf 136347495530542)) (node (lf 34638307647519) (lf 3490077) (lf 954846689523761176) (lf 630578718783406088))) (node (node (node (lf 11476787339) (lf 93469494558756) (lf 11476787339) (lf 11476787339)) (lf 2023647) (lf 107212987154460) (lf 86864505929758)) (node (node (lf 10671579275) (lf 1062942977796063274) (lf 10671579275) (lf 10671579275)) (lf 1990887) (lf 109964249628744) (lf 123151745138732)) (node (lf 1089971177395601554) (lf 8523800631) (lf 3490037776) (lf 116553870311476)) (node (lf 57729796874249) (lf 3547567) (lf 9150422813661565763608) (lf 936823494652952584))) (node (node (node (lf 927828394254614662) (lf 507964) (lf 927828394254614662) (lf 927828394254614662)) (lf 16711885013) (lf 107212987334686) (lf 86866519293982)) (node (lf 999886538786652302) (lf 16577798375) (lf 1144030866671910996) (lf 1144014369366392876)) (node (lf 11437512784544503578662) (lf 2056435) (lf 1116992771199516688) (lf 8265042167208377647162)) (node (lf 61028197523471) (lf 3359067) (lf 2953117724) (lf 130851279847436)))) (node (node (node (node (lf 1597575) (lf 1044912086343712780) (lf 1597575) (lf 1597575)) (lf 14027448521) (lf 13086457872) (lf 3490037788)) (node (node (lf 954846693886673028) (lf 936838887815741476) (lf 954846693886673028) (lf 954846693886673028)) (lf 6510321741) (lf 102265520603182) (lf 116553870049320)) (node (lf 32438747504683) (lf 1957999) (lf 116553869918224) (lf 102258474123310)) (node (lf 137451504287898) (lf 3440913) (lf 711652306961285144) (lf 14966423564))) (node (node (node (lf 11208417415) (lf 107762072190996) (lf 11208417415) (lf 11208417415)) (lf 729159) (lf 89620398571544) (lf 102259682131996)) (node (node (lf 10330573011789929414664) (lf 1044926379994873894) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1843297) (lf 1116999922186387510) (lf 102259682132008)) (node (lf 34637770743847) (lf 16846315699) (lf 123151745089552) (lf 1117009263874179118)) (node (lf 1614019) (lf 3440927) (lf 83566373748760) (lf 81372987424776))) (node (node (node (lf 42333143965709) (lf 107763145932836) (lf 42333143965709) (lf 42333143965709)) (lf 1777753) (lf 107214597963804) (lf 86864505962526)) (node (node (lf 10478164998020038606868) (lf 1062947375842558002) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1990851) (lf 1117002671837872200) (lf 109955995041836)) (node (lf 33538661834773) (lf 17114783987) (lf 139646432821264) (lf 1117009263874179124)) (node (lf 128106595131529) (lf 3457353) (lf 7822347312344609701912) (lf 78074720927756))) (node (node (node (lf 9346855575561) (lf 114362363281476) (lf 9346855575561) (lf 9346855575561)) (lf 15101272217) (lf 927848736225869854) (lf 1144001175226843166)) (node (lf 1400995) (lf 9076870068535266164902) (lf 83564762955792) (lf 1144016568389681196)) (node (lf 12282388631) (lf 16846332141) (lf 1144016568389681168) (lf 8265069188806141919290)) (node (lf 100949364644900102929432590) (lf 3440993) (lf 102258474024988) (lf 738667308729532428)))) (node (node (node (node (lf 1335443) (lf 1062926485121646604) (lf 1335443) (lf 1335443)) (lf 696403) (lf 107214597963792) (lf 136347495284764)) (node (node (lf 116558434312324) (lf 1098968476816998436) (lf 116558434312324) (lf 116558434312324)) (lf 6241755165) (lf 107214866432052) (lf 100059182383144)) (node (lf 128654337392778) (lf 17114718415) (lf 819741997224149008) (lf 123151745187886)) (node (lf 33539064438813) (lf 3408153) (lf 83566373699608) (lf 81369430982676))) (node (node (node (lf 40134926016521) (lf 6567788569145960087572) (lf 40134926016521) (lf 40134926016521)) (lf 581655) (lf 878304192119652376) (lf 116553870311452)) (node (node (lf 1261056275853246472) (lf 8560090984400371990570) (lf 1261056275853246472) (lf 1261056275853246472)) (lf 123709958095056) (lf 107214866579514) (lf 1144030862041055272)) (node (lf 34637770711055) (lf 16712114419) (lf 3490021392) (lf 954863182198259764)) (node (lf 1026937276696404162) (lf 3522869) (lf 83567984410648) (lf 8560027915313891016712))) (node (node (node (lf 9463480452) (lf 11140562982) (lf 9463480452) (lf 9463480452)) (lf 5973385241) (lf 13086851100) (lf 954849988058644510)) (node (node (lf 10551960965571011592206) (lf 129749620342844) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 16443580645) (lf 136352529055820) (lf 123151745187884)) (node (lf 64324987412501) (lf 2039929) (lf 5100699664) (lf 7822257256844736544822)) (node (lf 5302231115) (lf 3408207) (lf 9150593950447406153752) (lf 90169349013516))) (node (node (node (lf 10035389073414974177288) (lf 747687702258040868) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 761883) (lf 1144021518340046878) (lf 1116979577060163614)) (node (lf 11074289796) (lf 1117020816129425608) (lf 819738698689216528) (lf 116553870311468)) (node (lf 16644489368) (lf 16779215068) (lf 136347495530512) (lf 9150593969139103825978)) (node (lf 8781650092566125265038) (lf 3178861) (lf 139646432772124) (lf 747674507984289804)))) (node (node (node (node (lf 13221568645) (lf 738668408375377934) (lf 13221568645) (lf 13221568645)) (lf 1744981) (lf 13086851088) (lf 109955995041820)) (node (node (lf 3691241495) (lf 765703200144965670) (lf 3691241495) (lf 3691241495)) (lf 794719) (lf 123158389325876) (lf 139646432821288)) (node (lf 59926403964965) (lf 1958097) (lf 1144001175226662928) (lf 954863182198259758)) (node (lf 69823216705591) (lf 3522841) (lf 819738698689380376) (lf 129757338239036))) (node (node (node (lf 109961364447366) (lf 9002812830075578630164) (lf 109961364447366) (lf 109961364447366)) (lf 1777863) (lf 954870333587488792) (lf 1008922871206674460)) (node (node (lf 2080612379) (lf 1044928579018129450) (lf 2080612379) (lf 2080612379)) (lf 1990885) (lf 1008913531397734458) (lf 109955994992684)) (node (lf 1466419) (lf 16443547861) (lf 116553870049296) (lf 954865381221548084)) (node (lf 1630279) (lf 3506487) (lf 1143997876691959832) (lf 765686707604766728))) (node (node (node (lf 1171471) (lf 129753781469226) (lf 1171471) (lf 1171471)) (lf 5973286937) (lf 123158389325852) (lf 86864908632094)) (node (node (lf 86441664369572064459407374) (lf 1062963868517138492) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 15906676901) (lf 1117005970372755534) (lf 100060658843692)) (node (lf 64324987297813) (lf 16712114409) (lf 139646432870416) (lf 9150539923744552026166)) (node (lf 59928551661581) (lf 3391829) (lf 954849988058529820) (lf 9395748876))) (node (node (node (lf 12013707411) (lf 7674611236765148987428) (lf 12013707411) (lf 12013707411)) (lf 104576584825608356753915930) (lf 116561319460904) (lf 9150539910550412492830)) (node (lf 100066766635142) (lf 15906726059) (lf 1116976278524854288) (lf 1144027563506122796)) (node (lf 67624193466427) (lf 115457101795695841518534718) (lf 1008922871206674448) (lf 1117009263874179148)) (node (lf 44535523155985) (lf 3506553) (lf 102258474057756) (lf 765688906628022284))))))
set_option maxRecDepth 524288 in
private def p13509 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf4e20283d284ff10241f3827e87cb0fa413f423b87ca08ea478c09f01b30a9406c433184b60ac614f82b082df00440a44081865602040b7814685db0ab4176407f81e201fa17cc0ef05f10ade15588f0836f06bc0db421d843a0cc2082c0ed0209044e0778112856b0a9c15b42b3854e0ad2154c2a70565040e0768102820303b408040ff81da03fa116c219045908a610c8228837306bc0dc41bb835e06ea0f9c2a903e50ae615382b8925b03bc08a411981de046208bc0ef022d07d615481f483e30aa40f841f7855207da1c0c2ab07010e161558384829303c40a4414b81e2052a0a3c0f1028d0516078814481cb0ab407240e1855a0382071c2ad01c50e1e1558386876b03bc1da40e7855a039a48ec0d704f607aa1f0c09d06f7096c14f80b507c20dea1efc33f06722472185c30b08150f3e1e783f9073602b21e5c3df080a0e5c05641cb838207840e583cb07a502ce1ef8239080a0e5c05943fb87f60d72494c92901590da6152809b01b10b461b4836705a12436186890c9257081c37e43a9878e0ea229ec0390a79243618582d087fb0a6c1ed43a58c8a02141d28399015906361b1819f03190f2602787e2869b00dc1a641c983ae07f412c829f05e206d40e081c903d60f541e44223842e088a1e6c04f01a10e3e04d8085052a0cd448642fb85f6102a1a6c34d00f60f341fe838e924f07040e6491f87aa0e322f3c2970bcd245e041822b84ce08aa48ac2970df1244e04580ce82d70ebc1de816a921f026c0584903806602d2473c2a50356239a433c2a5034e239a1c9c3c707250f5620483d490c70ccc1ae4695806600dc2d140b781de2452056c0b7046202b2349c1a9041d08ae10c822a8d23085c12a808b066a0a541124361809e07fc03c434d85e2097401b81c104060732179c34d05e60d82115c33d04551a2e12b868a8d1322c40ee87f6841f03f40b541c3841e070a342c92701611a0e15680a90192039a322c0c1032a021406745e7809e03321a4c08b052a0cd4481423d8bce0d24344823d0d0a0654433864503461a0a1a4c3490d1f0a9c14d836b056e0c941bc434986921a42343c285050e063a290c2ad1225100e153852085030a1c140840287f723e41fd4349847a0d2434983890c8b1a541c1c2ab06ca0d4c1c14185830a16561dd83c1880a0f021dcc4090771148613782b488170d3c1a882d087b70a9c109826b05650eae205836d87f20f6a127c035016908f62f3868706da191415280bf013e1484127823d0d2209bc13185950d1e021c14a80b1121a0e54199840907560a6c4738933033a1a2211ec241047a0d243498389123e1a52345c087016114862908691073f0a9c1cf45218bce0a441a4869304b202fc15286830a42069c47383ab08120fac48b4479868a23aa1b6c5e706921a4c343836d08f21a4413782630b2a1a3c04e8295010e243419a868488f3090c12083490d260e24498869486db243c34a836d0d120ab4343847906ca0e0c125834f01c21a0c062819b0296218c0a0868486db0ab41b6868b0705243e156890f073e1a42487c34907121a4a0c6c141031923b60da886e8d1b0ab4476468b848e092c476422b853a08aa1a4c3490bcd11ee1d78169077b0ff41de43e187de0e661fe83988693243c0ba8595125605cc343809d12461a5415183e108f211ec148825b01620e641fe83ef06f60444185830d0d1a24b43458361069a0d24168493386d60dda498c2ab01c20a241c1492f813a0674497468b840e0bd4345491b92360eaa497c25b053e030c02080d8925b093c13682710d221a2c14f8207056124ae0ba8685010a1652113c2190455050e10c822680ff01fc0a14929819e249e1d18396873b02fc04d839d01b1010647780b0807f00fc0008040924b0a6c1bb4903842e240a491c34b12430aac48fc36507052476189831505a1246e20483ea92230ab4201c0a901c10f862f3891102ea16541f0868901820ccc19e868f0d0a085c0458257044a06542014911852a2442486c257042e24321f0c3e10bcd245617f811687c30f8448744078812101a1f0c9150c8a0cf434780bf07c1246603780cc87c31a140458295042e0ccc128822507c20ff41d280cd0d1a013c29049178562082c346491588f20dac19b80c9055a23b40c780a50152051a489c0a911d9244619e868e921f1a44482c2a712091e8e02780350f450f2e20283ca921b0894058890b87be10141cb490986da0d2c483c2ab07052416136839e92070894201c3e107fa0e94067433b866e0cec16843b387e60eca1fbc8f3019d0e8e20283a2873f0a6c15a439d819e0e2e1d5840907410dee12d82b085db031c07042eb85da0bac126405d87e60e7202cc059000601721bac2ff02290be6023811681f703ac07d41bd87160e7a088c375050a0dea074c1af0379010e17c80e90086077c088430985c603e607580f882230c2408840f781d603da1dac30500960462184c309076a100c1fb4901871a0dce20483aa80db0b741b9406b80d6002c03648ff87f20f3a47ec2a704da0ad20e1c2a9038523ee063801a91f310141ef48f787c20ff41d248f58522033415888f3874610141f641e183ae07820e1c1c303ed23c61b6838491df0eac2048394831b03040ca818483170634144818a91db032407048eb828205a2474c4a309420b42473c09f01b1) (ReplayFast.packedGroup 6 0x22ec092880882f7251c1804025827e05ec343829b053a00944908351069e09241208365070a248c1c1831702020c6c18e831f047a04441a082e105c607440e4894109420b6c37181410dd50b6e16d86fb0caa1ba423c86de894314ec0a0853885b7082c42841c98daa14dc36b86d90da21ae436986cf00ca072203ec04f00f905ee1b2817b070900961b28385004a05ee18d837882c30664228402580b200940bd829b053a0b6c09f84a112420d3c124824106ca0e14491831706360c7418f811106660d0417081d10982142c0b084ad00a21dbc3b382031019058631786af02c21da2285c50d0ad6149c0b0c0f502c112b602884ac898318742a987410e7a12b6105880c8303021c0f140258706248c1b28385027e12840bd8059030224841808177004a128e3ed811b0fad060630e81990a1a0144317417b827e12841b2838507060c0402c817b0302050425187fd095a142c0288628895b014c02685628947060c08788090c22014c38e418182f606040c1810f1012183c0298710830322ec3fe818100a601342ab41818c1e066c30d417b832605ec0cb81810a12188402887fe85f704ac43d42db827e1284491838305b61cec25684af05f618b414e829b0ebe1d8c3ad808b03c6159a16dc13f0942248c1c182db02821304261863305f60a7414d87730eee1dac04581e30ad90bee490824106ca0e14491898f06f201b417d44a186ca0e140c7818b019625ca16dc13f1246128c25089a10d0e0b6a4d0c9230c4a0d941c28743032e0c042ae804d00b21ff40c18808933f1b640a086ec9173216c06b461d8c3a01342a9433f833a066c32f406d853a0cfc0368142876f23cc06841618d22022c1f183b702c10c06180892c9113066c07e88588c5b189431981410c591dde3a9877702821d8a403c8b91112047c08e88069113222409287ec917322e443c812b0ff51a1604e824b84b61a1205dc01101290096125824101ee007401280ba933b0a44042892884ab09541a4499b866a0fea4ccc2df01f1034e14b805301a509d6046822883db07b413a82b0932f0e243a5440b86ca24841c283130815251e0c5818f0196045a24ac0f101de062c24a4907928e0eb247dc3ad009e0a5c4a343e784c202c2013c143004e089a1efc145065e0cb44834027804e02321e9c285050e0642188c36b05150c1e1b28379060e0dda0f4c3110382075c0f4837e860f0d9418583de814b029407280e3014e23ea165c0c901c503161658340814b031405280e084f7051c00881168447094414883ad06e60e8c47c83eb019a088c0ed82b083c7094414a820b009e0ac41f383ed04f60f4c47c81e3060e0892342c08505221a14322499587121d8223cc4791327261c4a5499186d6063a4c7c92106ca0d3c4acc37712b20de2020c08704ae02fc020498d853625fa4c5c68d04860e7a498c94105660904121893092830a1c1428941120d16562ca818c87f709541fd8224931302fc1b44479813e11e24c3c3b3077d11e60ce84788083027c02088f0930b090c159497d804a0b8c07d42e984b20ba2432c09b00820da2174c25504c21742173c2e905ce0932430c28d04490b5e2e9825b0f090b5616b82d4909321944308151109121b604e80b090cb21b44be8864930706d4111471f835606b438f49818006045a4bec14d10a921260ad884890c325f4430497f84220ad24bec155109525ee04e89798282067c1a3818d0b2a05a24bbc25907cd246604280b087bb026c1ee8942812f00cc0564091812e001404843f38416013c1f343dd87e60eba1d4c27105ea074216dc36505b624ca057c09b017e095c0438295015e08941ee83e306e60ea448c80d692eb09fc1d0430786660c1a16ac2d5022125ce180811692e316b41c485aa92df1bf41c486fa92db1b241c486ca92d7011408b49698c160e24306496787720e524b2c1b3051525760d6895c92c70a341584961862e07c24afc1a712bb018406e495b8342036a16dc37905b6248417d838492b30b6c1a0495787121b6a1bdc03306f52526031894903d9255603180769287030c4a143e180660f82473c0bf11cd254e05f80d892a3018c49d43d184fe0f424a6c3a106e60f5448dc94d01ad206e031881a90e30c340dd40cf817e033a185c30d061506e60eb827e8047008c0dc485b92360ac21a5c36506960e0240cc04f10312146438885b021221424a7c3ed0561253611b81ea9297067406188f0929309ec06b4947874603324a2c36b06f1250e0d2836887b30e641ec494184960382057c0af044924fe1b683b0927b032407343e9802202321ecc3af07b20fa2179c2f305a20dda49dc1c103d50eae1f5837301ad07a61d581e89273098c1cf493787de0e6412d80b0926b0a6c15a491d84da0ae2485c27b03d50c1e183811091eb0d941c243f9852e021c1fc469386a6241a057c90b015d0b9614c8263055100a601482e501f50f7e1ef83808813075c0f4440585220cc21fcc1b504460f8c0de868a87e70e6434543e9854224721a6c20306990e76152839c87cf0a7c47a43c7868e1a4a021c12500850dd60768374822b03b408a40db854a036a0f5c2a103d5089610b822481bf0a9406f40d7854a035a06ec2a501b90dfe151837e83df0a840f741e9854207a20f6c2a103d90ede1e383b6874f0fcc1d3439187f20e421f2c40507c9)) (q (ReplayFast.packedGroup 6 0x1eda0aec55902ba05d427e415d82e6159404e81591212160c1a389050afe096c1b5850f09060e541b983b911ce146c064818f027e15240d4816882b305640b981590b02057c2bf856b02ba146c205838309fa160c0d282d902b216041c1858302ba146c2b581a506c6030c2ac83c10ad615240c3853e82bf0e24264415d82b215ac0ae815f0afd05762ac850f032a030449884a10b060a0402f82a306c6100c1ed82b509fa02442b881f912fe02142ba857b052e075c0e081eb07ae1e5c1f2415982b205742c0815f081615fa0afc0250712160a0aec17502b315942ac856b09fa02740ac851b0a1e092c23c857f120a16020acc56509fa15642b5850f013a092c4bd857f1262160a0abc30b06360e1a01bc0370bea00e40198570806f00dc2e54155817e05aa0a8c64d0d4d05360a8815902aa056c0a6883e82a305440ae889702ae220a0aec14f02ba222a0a8c8311066054441a415582b220ec0aa884282b3057c0ac815311a10bee00580030075097e17d84c1025a048c3f5424f84be093a256c28f04160cc21eac3d506e602fc2564655817e096414888b88c9b1aa41c486a48c93255c36b4633808e044a1cec6c7073a1b22181c30302310c5e18b834a85fb0bfc17e81908c5f21544148221109d18b6181892c83730a8414781b88c53082c42d842c8c3b0d1410745f9853a0cf4499453b84c21b0429a829b073e0ff413186bf12fe1b140da86c3052600d40e5c1cb009e17e2182c305022d123e0438864873b0e2401286ca845f021c1ce41ef87aa0dcc29d41ed876207b41b6822f03dd094e128886083f7094c2474043852a010a0f4c1fb03d10fe612b83f8839707ec0e54611840a08da2fac52d006a1ac211bc3d506e6018c06e80db046e242a2ccc09b01b9158e10d89648ac30b0416783408a77018c4a4823703dd11ee061847a8a6f081414782b107d60dcc1ea84ac86a70d4c1c344ad83ae018c48d41ed87620dcc1b683eb03d911ee030895a81a706640694409834e02fc4784225810e08921c0c007002e023208fc11f10b9083e04f81a7041d05ae04f81a710ce03f40b54285920201ea141c04d01a109264bf831704220a0c14281f104920e021f1c06303ae253406842a987260f8a0f0c1ff03c1077e46d81df10190a9610481d712a108ce15281d700c607fc25680d704660f941d6420d841a0aa21aac14f08f50bae0eb83d504fe08cc204424d85920b3c1aa824c806f166401b84fc836f07240db402f81fe040401782ea85f30be40d281ab0ac1143617f892c8a170b7c07d42d9875a0b62268c209038212b2264c3830b0501e60308078818b0af406241878326043c0c344ad83ae018c06b893f03d5116e32e86ff00c61512126c1b104360932227c21705260f9200dc45b08ba006a226c44f089a006a250c0e301ca0a1c4c2448f8526260a1e6c2970799120e04e891888ff098448142d785d20b5a216c09f12bd033e14880ce81c30284070442181421a3218cc2630631102e137839e8287098c14c814285130a241bc43df871211121d4c50d0a1503ce07982fb02521302103c2ab043606c4051c353014508060fc8351040207f410384c88403134410084c686d306cc0d8896086a306bc0d883a88147028c126434f880a23cc322434d8112021422e431d835e06ea18cc29904510b76023897281d30b7407442f98ade06742b442d385a61e4c3c881290f290b861628116808b011408942d981860da2169c2d30256049c3cf42d38f3604b43ce402d805a03fa015c02b01fd0b0e1c485f484f709ec32681a70d5909ee0d681a90c91090634d869f07121a720e8c0bf052203320b3c25112c505960b3823902c9073e17f82f88377099c14e833d028505f60ff89548087089447b85e6803f007c16c81cf03750096491836512420d3c012804302fa0de4088829d05820d020bec36506360e1205cc47f08e2108426580b909b505ee216842b087a10e420680b980c60d32036c29d01d100961618921069e0d941c28923004a0c641bc8111053a0d02009c00700260152012c0ef01d6001c00980f1004a01b402a852680db009407780f1031603ac076823d00da21e4441888510e604bc256848e80db0744077800701da03c4006810900da227445288a3007605f405c817b0929074607780f1031603ac44388cd11a622dc08d817d0905072616e82e10221010e1a8840b04f60164021417b82b220da036c06d021a04243dc406d914e041c3e1404386ca2484120806d05aa0b4c15e8025069e09241c2892307060c5c18d831f047a0de4088829b05c20b8c0e881c902f60f4c1ef804309421fb4256831c808722d446788c9100a228c465812f008512860ac84a10212041c41e87c301720242250c8a5113a12843fa427b88162484185827a8a4f149c29b88b5024e1fea29bc11b023a2012293c879110604843f6450d8a1a223c08e880c8a1b048408d87f08a1722f4400812710fd09ee15e802512420d3c1b2838507060de408882e300b2142c0bdc27b02f5142e1e983df100d0bee28582fb0ffa047c3f742fb824a0bea285c8111126047446044c18982048409388808983200c08d87f2895b22140be8878894305f418e435192420d441c1810080b70054004805a863b14ec2ff804f0dd10b6e16d831d118e048440b431d824604b43ff42db91ae) (q (ReplayFast.packedGroup 6 0xd1c2a186c901fa06a40aa865b030b01fc42c4155841e261c216402f815a0bf40128345047a09641c4802f12da15144b7828f0c520b6432e8421064100be01283890d960e2401286ef047a0bf405a80ad068a05541c480250dde00bc11e8359015a0bf41a2824b018605aa0aac07f111102960c28164805f0bf40178025014905160308540814b25a43044099932605a203fc101005a03fc1648001014900be04c802f00fd02d6245848680ff0bf4380870307120094382402f85ca026417e80ad047a0bc41348025068a02d41568421014201fc126802e80ff1b5c38486eb039608e40c6814101fa0f0c1de8164805f0bf417282f10132009405a80a108420ab4056834504d2086411e802f00fe03f44b6407f868a01fc36c870b133e1bb40cf859502c901fe10c838909161b6c3778141032a22bc45182d505ce0514168832d00fd02d605682fd068a08f41ce8155046a02d20aac70b0cb60d1c0aa42f1885e10c41838320847306a40e5409985ca0bf40568099004a0c841a2823905e21c2c36c865b12f21084376434589f61b8a178c0bf04721c1c38586d911ce022c111896e84730d141788648846b0d140aa4099804a0bf404c808b0c921b6204cc2fd04720264056834909f608d438586d9013e196c34686ed02bf06340608195078a0e9c0af4235871208d436d43498e0e08d436b432192e216a217ec0ad081605da178c08b04690b9605680ab02ed0b6610583e0816b195c49c824a816726641848110815b0e0c29a80b5015a02cc16c424b8cba0e2432c40b3870605c41fe823d016616b436d865d0e12148448886ef017a06544ce80330a8902ce0b883fd047a0e2436b85a90cb2021429086eb032a1be414b80b3122202f449441cd806624a2059c0330a8102b60b883830a6a08f405689690c1a18242fd85870c020d0c17889390c0e1324301833505260fea056c171070614d411e81cd0b5a1b6c37a8261010a0bc401c80ad12721c1434880b3046902b60428709015a0e641f7892b0809073605a81710a6a08f41c48343039a1b5c2d486f30cb202141788039046a1c0410c829d05fa1bac0608195122a24a211ac295133507360e689390122083411e803f0a5a1eba106c0850a1d073611e859d073e13cc01f82630b4a016434a80910b4e013c04587a0816b05c41c18535047a02d40e685870b4225c41b585a905360ff42d2805906f2168c279803f009e0bc434a82090f520c843d541cd816a0e0c29a823d04c2026c10681cd12d2183430486010bfe0d0c14d82f112660ccc1ae850507fe017412741cd841a02d40b88535047a07341c48343046a24e4048809b007e092c042838f006e1eba125c6cf0daa0fe436842358136098436b86eb0de602141c782f107ce1c040de829d0802218c49941cd813614d41308383047a1b6c37a86ef010a0e3c178803907ce1c141cd81bd053a23fc200893306660d7411a81cd03f20b944958708841b026c06a83830a6a0b6405f824b0db602141c783e70e0a0e541cb839906e60e8c1f780d70692083422d43498e12074420280710a89092e05f853504c20e241fe86d7010a21940d681ca816b0e0c29a8349016a092c16cc96907fa1822125c09b0186035416c86db010a0e3c12583e70e0a1c241ca820d06e6116c06b42d984c2030c1c481a510ca02141fe86d6816b14d41a4826101aa05c41c180b50dea1b3c30081a507ba0b6437840b58692026c1c18535047a00e405a860d0a0a14ee12788ef128502d604d8261016a0e541cb83730746250c36d8645052e1bf21a4c0c302e20e0c29a858712e216740ca85a907fa168c12e83491272169a29ac1710b5614d438386d9047a150c019860b010a02b41cc83ef095a1bea1d2c291074914d60b8823d0b56150c01986d9073e182c1358263010a00fc04887ae8a5b1a5429e422f852a08ba28dc2970439143e04386d489fb02fc30444fb8dca0e2437342fd855a0dac064837905fa0644145804b022d13be2d486e30dd61c2404e89790c1111e604e8478891712141c4848a85b3021416c80bf10c90c1e14e830689930224042860689830a3c1584479849618321f2c083011208ac3824021804203da1f1c84710a6048c425411f87c604a408f43e390be046c435401d803a03ea092c12502430484423812710b90486090811d109504964cc812487af0f5c028805309dd0f5e27d804d0b150f2e1e5804d00a218e2092c12510be04844354125825a049442e43cb8aee014c28843878152039214cc035040601da112c3cb0449010e0438257008505f602783d5071a05f2106c29904c60832113c295010e03320f0c297009e07820e2c29d0515008e0e281b504121f8c011886e81b701840d680da843b02fc02781ff07c501fe14e8339043a01fc113430b8bde17dc2f481ad0352176429085ec85ef04e41be869e85b3163c2ed89390cb20aae328825b004a0aac32e865b02e6194c11e809d09060e541dc83c70c9d0aae1c480250cb9028e15580a283971b1c360840b0b3624e41fe86c50d7e095c14981b505b21b2448e8535042200d40e586c285b3102c29d859a83d7095c05f808b10c9061e0e7811082bf0a54489415982b200942c1415982ba16040ac83890afe0dac1fe840b05360de44ac830d058e14fc2b8855902ba1604296803f006e266417b82f101ea) (ReplayFast.packedGroup 6 0x104200dc02304e602e400d817b08e5006e004801500ae024c0eb82a10032003c12c828f02c60fac1f683a30146111c0bf80e1017a113c092801a82ff0d8c01284628147030402783cd0f1a09fc0bf87de804702e410a8093035e005400780a3004603540338201084610740fe88ec8047028c10f80b9042a0614072844708d6013c01140e5802a003c050806901c9061621183890479028e05c8215012606140f08093002a003c06a80670402103c211829104b207f41c482b1084e0fac051820386e6252c20b420183fe206a0f0c0930172085409281858012005402b84e308ba05640fe83c8824b02e404981af04d20a74114808302f610440ff812482f7083c15680a1004a05c41264125841a111c239804f12ed02e620580b901260a8401d8125085210ac21d8439081a030414b893103ae111449c8363087e085c0da81e0824b00ec004801500ae024c092808f8012003c01e81af0032005449c808f02f6115400d840f036a00d43d9417b82f605643d184ca82f706bc043882f0fa606d4027841c824b115c263841f006a080c49c818509a504661008159054a132a05cc0c301aa05e40498009059a006400a83fd1272023c02d8119017205ec04d8125010e115422b84d1081d04963e98125005d094e1c4847284270194232403b835e00240d8800f04d6084c01d41d384ca06bc0048019053a09d2051c21b036209a4051403b8076074a127c34303d1092e18c897d028507861e881e0841f248c107423581820a44202804d032e0eda107c093120a05d411a824b041e110424f845f12f608e60b984aa841f024c11a820502ea06bc0dd820f086610fc14684290182022c0ca8238841f024c11a8905041e08140d781bb049e0cc41f683a304a6112c06080870bce1262129c2050012006400a800f069e0d34129809d02e61132129c9370661093e0048019002a003c00d834f0939092e22284eb040a118c148823a846b08d411ec025084d08ee1a784a4846b08d40b9841684730fdc0b34235846a103c4bd8414846b05d42064233805e03ce079825e845706740cf8476844b216c4a941fb835e07ea107c20f08be0a540a4420f85220a34082420d81860304223415b80c6056a100c1d701860a84149844f04020eb44a184268403026c11941fb837611c20b1c1fd098105260d781bb09c504160d780090032005400781bb003502c60d780090032023418c40ab86d60ab40648562812702c426f802509c2058c05884df004a138404981490879024e05884df0126009427080ab020a079e1b581af00120b3c00c82c106ee023418c834082c70a6c0824149881604161c484dc8127126c04984db0162137c14e802509c20e2426e82630565024e00c82cf029212e405884df0592003c10f83350ac2024c254814108fa041445480fd0921024e00c82cf029202c410f856100120064160817101f6024c0a640b1816205cc25440b18162241426e40b180320b3c0b1814709360c7426d80090162138448484b9028205d421e8093011220aa058c31d093602c421e84db055e08040f383eb06e611640af88e708de108425c40b189b609441578089013a02c41cc83ef0402079a08fc11f07c507de05f88fb12a5079e26d816709b907460cb828283970a1c14441c180a601342bc41bf80a6014428340ad863a099c05641bd87121c620c8c73107121cba0c3c04f0da105f60ff817c830b021c14a825d079e249c1ad822482d7084448e416580c6080c0e0809b07b2093a0adc04f0f9d02be19980ae80fb021c01a81fb055201f20a7c1b51029036605f80cf071603620a2c0bf009e0d1c473809f03560eb41d783a3077a07441e6814f02d1037604e83c6816b0a3c314409981ae0fac020c231056100be0208923005d010601789050081017605f8257091d0106017817502e6010402e80990ca61b342cf86e70136096c05a890f072a0dcc35d81ad12a617f205ac083011208ac370409980ba00bc11e809902ea16b42c783470b0e02fc0b5859a8133010402e802f02ea026432e86db04b60f94497890f0dde0e5c2fc83a311f21c1405982530c1a0244067815b10510266020805d005e02d406e80830456083404c40dd83560d1c04e825b053e243c4328395073206f413b827904fa02fc1b9840707de08ec06e837f066206fc02f81e7061e07e40fb8604816b0aac2ed4099899217ea02ec041005e05cc0ba823d016a01742cd859f0b3a026404080fd0b4205040b283bb078206342c3405d805e08f402e8185013a05144b38186830b08f401981730d9a020436e83a50bf9017601781730a7200bc11e809d030e0efc02e81850a09061e1a383c70d72020435e819f11d5061604e825b02aa1a2c05889170da9055612d8482816b02d4017414584b6037e04e8902816b05cc0ba86e70b5a1b6c04084790ddd02b60dd833d053a0724179409982e605d42cf8081033e1682020c70900821964017817302ea1b5c277808186d603240c8818f0d1a0b2c0408186808300bc0b986e3035605d42d480990dd617e438080410c11026601781730dc606ac0ba85a9013a0d1c36b8141013100be01782fd047a1c1c05686e3039602d432c809f0c3a069c1df83b3028a13f406f40b5804a0bf401780ad0dc6072c38481a9047a03f42428184805f0bf4056823d004a0d1405a802f0e16)))) (q (q (ReplayFast.packedGroup 6 0x5cc0bdc0250eba1e1c4bd874c82df03040e840c7855e052401180c70d0a26520a4c1490ba905a62ea818d0b71059e0ba81658ee60e24012877482c719c42418668823300942ea40cd804a058c3be811902ce00940b1877d023218dc0b280cd0ed200943c0897b0e8d033601281630efa04643a380250f0218dc0668675084214842e680910eb2021441681a90e45033631b81590e8e059c0b1877d04b6026c04280cd121d059e0ba85cc82cb05cc3ac4163881605642e68747012218dc04286f700b2057602687d282b706c40d981f1001d053e0f882dd00f607ca08cc77f07121e02058c29d06ce0ce41bb402781620044001829d004e046413288708047008c3a741498712174a0a1c681071219fa09fc2190389049638a860f010e16ba073c1130c66012407340e381c61d1208cc29d045904160d2822e81cb0d9c0b7830281c70e243a140bb800602ea070c641071218fa06cc3890c29035e1c485e281ab0e242b7403b8136096c01d409592720252069c3890d69024e13d80930d2d033614880bf072a0e5c1cc837307460fbc06b80cd00e20ac202bc05711cd033e04581e280830e341c8837307e2010406b40cb822e01ec49680cb0515032616b82e904a2095c2eb40c3867e030c33040c78ebe1a143c240c3833a068438640bd810a0732052c19b01fa029205cc3c5074e0f3204ec09d0f7502c600183e8815705d42c4409d915e043443a40938d3e06ac323408f82e60d02046c813112a04ac4724083851e0b6203dc04b060901761b4800e80b70a84175405787160f3201dc2910449008e3a883890e99006e3198113018e038a00cc5eb01fa186a007c01b0032035400780930076009401180e509a9008e05f82590522017415883eb0046020c29b861106fa136201dc025024a117a00dc01b0076003a021c38d06c100ee14d83570816079a00dc019001e006c049803b097e106c2298063040a020c32a830f013e129c1a98389098900ee1fe80190036024c20584b50836059421b4019803600ec03d8019097e0a6c1ed8009086e005402d84b68033003c01d807b00ae110400c804308be138c043852109560274064836b031e04fc01284eb068609844368395077205a40d4849280af015c00c4089864a0ae203dc0190842006401d801b097e019e0708287080500ee01d801880bb08140fe841e80870a74055403b801e0e2400d803b004a131201dc00f071210840128463088a02ac26c8427053a06042734019801e0064129802508ed006600d8469001e006405e8447073e11b4131826f082200ec2388043085500ee0d78333028611c419a8466801f00ec482800e80330a9c0d9821b05360c42007c00f0076006c25f8019121213aa00cc00f003200ec0a4817508e6117c220805d08e606ac11c4057853602aa00cc03b120a003c00d84bf003200ea018c0850fa5003e01d8089001e0054033808f055e024c0d781b100ae085413882f503aa00c4046820500f611b40fd828f04a2111c158804f01470fd41c9807680f706bc0dd820500f604140be84d280f7059c1fa839300f5015e1028351103606bc004801508da07ec23581b500ae206422340898076006400d81af037612ec25b808f02ea10dc24b808903c6114a047c01b0836023c00cc0c9059e0064050c36b0133063c0b98146811f107c04981fd035e023c1b983eb02ce06ec0ae408f8036106c4848427082205cc20b88e7081d0236031821280b7015c047403b811a003c00a803b00ce006c4c584c28077024c00d84c3084a023404c805b088611841658475013602fc06b83b106da109401d84d7054a133a04cc05f00c60b2c23a408d802a003c034801b0986023423a8683095e109402d844309d2024c102846105220f84240408d884a016c22184e901260814031809b08c202fc1d5840481070a4405f820500c607b40f7809880b7024c02d8475001e00540338461084a002400a80b909ad016e00d84210985006e00d820f0126016c0418443004a13b41b1894307620dcc1b683eb011a13a405883fd0232135a046c25b02c6135a041c40b09d20234257838309da11840d283630146030c04184e5042e059c1f581b909ad020e14881af059a0b3c16482c1053a09a44748229032a020c06780d9074608c44a7408d859a0b3c16482c112960eb41e08461004a23a40c684ec80b7006c1078475055a0094276808d014205c4257824d033e09cc13484cf09ca11840d7848900b6135c029814e811b006c107802509da0d8c04982a100120b34167801905920b0422184610182023447480850912016c26b81d7052e034c02983a10f1609fa05cc05702b5028e1028424803702e405184d5014602e4211845f0182006c22080930542002400a81d7052e013c0ff805702f600940e984eb09c60d8c10b8975044d05ee21184410012003c01e8215099a00d43d440e58012005402b842308be024c007806702b611ca051c01b0126028c01280e505220e2426c81fd0475039601283de81470094092401b8172028c00d84d48147006c04980a301ca00940bd822b071205c4258417b840a096422b829105620fac11b846c824b0e2423140a38036107a011c389084d006e05c8093004609cc00d80c3014609641c4853702c6109c1f582070405028e22f8423052e08740ca849e8037008c139801b02f6) (q (ReplayFast.packedGroup 6 0x1b6005899900160c9403682ff017a03240e7817512d601ec05b82fb03ea027400785290a5e148c29581fd018d03260e7802f05fe25ac068809f0482032c02680510be102f6191800a80db01b4050c9990015023e038802e811b2244407811d117d01d644688bb023a2022036c02f00160c9403680d30d36148c02c83a904161a62038c1210fb901b6005832301a1003e03680708017003c04680df0222023c081800b0226045c03a81730189023e08882bb058a0b1c08a8075011d023602c8233011a0b8c088408d81f208ca03ac29d128901be2a6854b0712153a036c06d101a01bc411406d80ea01cc3e8401f81f203dc15e8980801f04440178059003e02cc11980cd01de003c036831f064e023407082f706fa04e407381bf0e5101b600f8059016608cc088833703960d7c194897306020044050401f816600bc02c8233019a007c18f8327011a038406d837d02720bdc05e81c101cd007e01280590466039406481c9003e25cc180800300da251200fc059005e0334046801f05ee0382072c02f00b20334119810105ba039407081370e4e1c941c48728820300bc02c80cd011a038409c837d0e51007e19480c9003e04043448109020e224c0ee87ee82131f2c0ee87a482031f1c4478107115901c63e387a500e21eb2063c0c71159036606c88e3104a04f446a40e78fde042440740d19096215c08488688197032c3fb40c98192237c068881081b3036408687cd0f5a04f43e240d9912a207409e888c813b036404e40e5904e1f44095881c81c3223446b812b1011037e07f810100160b8206dc2b70c5a0e12066c0cd1161036606c810902161ed206cc8910f92041c45740d381b2034c459812f1185036645d88d9026222aa069c1390266227a068c1db11b903363fb812b10e9032e409813b0fa103260ef81dd03b2202a063c8e10276208a05ec61701b2186205cc2c30bed02960c4832f0295027e2988533071214ba04bc50d06d6032a00ec2df003902163e987e104421fa201dc86b0076212a03fc895102604744614065852a019203ec18901c901e60ff83d4801f0d2c1898315062e003c19d407781da01fa014c029049501760ab832500b9019614b80cc80b71ccc38780fd0d41015e104807c807704ac3ee4031843e00c201bc0cf0ced00c60458124804700c40ba8023004a190c018840b01c1008e018817500ae008c0188037084200940a14023806205d401d80cd00ae056401282af0046016c3c4876104b202d40c8405b871205143af404180f201840204057806200dc21080cd0816009433e81590f0e02fc3a6803b0eba027c02b88e703560d1c1aa81f6806f00c402d840b006d016e0188175019a056402d820b006205c402780250816030414b8023032a03441d183ed056208c412c878912f21d7a02dc03102e2009420587870eba0d8c06086b30e9a06540a080a50e5900ee0b88030806f059c3b84031806200ec4c58037006200ec1fe86351262190c066863106c6184c0d18905131a1904127863c807700dc2c68031019a177c04d83fd0c6a056410480250c86181c028861312ba240403c403780621a3c01880cd053624d41ed81f912fe056402780370b8a1d943b681d700ca1c8201bc0cd006200dc14d897f07b62414498803b0b9617542e985cf06c60d0c04285b0807703040668031006e0564027829b12fe0f6c498829700761de43bd836300b60e84063403b8062056414d897f126a07e41cf82431262033403b8363012e00ec395409780b60e340c0829880ef1e0c0eb873100cb019414c891f127500ee017805901ce043c3ed403780620a6c06683fd0076164c01b897f0b9d00ee0668159009e00c41fe803b012e02e4339876d0eca092410480350eea1c84030807701b502e604b8031053602e44bf867a817300c404b80b902b20ff40668297017a1dec4a183ad0746031e0b7802e817b00c404b80b901360564066804f041200d405e853b0e6102f623d806100ef0ec41c8807681730564066804f04921cac035802f00b201840cb87d0812f00c41fe80cd012e00dc3394097819a056401d8097052e192c3348195017900de0ac803702f9025e28d8197005d016e15181d700b609fc1be879880b707fc02d4085834607a201dc0bf018219ca018c0cd006218fc2c6825b0192056425683ef073205cc31580df0be500c606680310ba2009408c814902b2013c0b985c100b216c40d487de806302e4066802502b2013c0b4820b095a0fbc1fa8399072600c401d80c7010a055404b86aa818f1cdc04186a280770564341805f00ee00cc35b817301a500c6066815902d212b41f7839907d60dcc105825b004a00c406381630e3e00ea018c159019a013c01281730122008c02c803082d30564066804f00b20244018874c82cb066401740c78d021d8420487308173033406380b90c7e16340ac81730c56020c2f940b9818e03340b280b90b8a056425683ef07321cfc0aa81730ead02e606380cd018205ec012815902e617042dc8169032a02e20bdc165019a05641058235005d059606385d102fe1dc2063c0c9018e05943b840c981c2009432140c7819205ec01280c682f703240bd85d081bb037c4b380dc8193030406480cd030a0e0c0a48023010a0fcc0ac41858182033414b85d102b21d340ca80bd0d65060602f84a082ff) (ReplayFast.packedGroup 6 0xb443b40218032001c00b802f0052006c010800b0062048c08d8898806321f409488c6805300640038017005e009616d801b801e030c33181a70e65006602c800f002e006c05b8003008e142c18d80df001600643ec87cf02761f9a00cc017005e005402681270032211200dc02f003e0032003c017002a001c00d80330c36003c012805f0712189405680230bd6094406e80aa803b00bc02c80708037003c00a802f0c46013400b8739004a017c0d480590fbd005e0178017003a006c311800b032e14843a0401b8152148402c83870502006c176897f056a01a4192800101ee08ca00bc171001e00c400b838307fa00d400a80610b121884313861f035a00a201ac017002a003c0308031005e013402c898d00d61f3a018c00f003a0e0c00b817302e200542dd87550ea6026c4ae83af073211fc3524029806a00f200bc01d0cd605c42c880150cce24e41fe86690cca015c2ee4015802a145400b89390a1201641fe81590aae15540da802f00a6262c0db8553032e202a00bc0150a2a156c0198508802b009400b855b081600540bb80170ab6102c27a85570abe00542a881ab005e001c056850900460194029803a802f001c03b80ad00d900562af8015003a156a00ac50907fa155420584f50aae00bc02980590a4a00fc01c87a7035a003e2a3802f00b2183c007870f032e1c4402887dc801f003c38b80150102197c1e980310052005c38a4031802a01c200bc40b126602bc2d74015801e1c5c00a80170c66128200bc081002b003c38b865f0c1e00c438880170e25003e0038015015a003c3074015800e06f438d860f002a003a01ec209008100ee043807e8063084403d814f047e0ae200bc07900c6010a004c009121900560048306802700bc006c0310075001e027802f01de03ac00380f1001a062c00a8013083212f41fe840b096610d401e838108a200d40cc80bc802703bc078802f01d6004c00b8526802b00bc157801501de03c40c5802f02c201d200bc055009e00bc0c980eb002e001c0c1888d02a6002c04a884080ab013c017819301de03ac00b800701e222d443d815310720254005404f892a1234017810f082600bc07784490026065c02687fc808b016c02e80198032183a00ac1930015002600a800900aa0b0402780fb0089013e192831b02b501161668015022e08ca00ec171003900c60188129024e1f92018c7d7025a214a00ec01d005e0abc0058173016601142868059006101160e58111008a03cc16983b50c5a02344964045808a047a018c121094500762908173009e0abc0058179070600bc0378059016600c4045812707ae0f2c426809b071202e4041801d0c75022e3eb808b0fbd00c615785890a12024c0188150809f0dac1c1802f055e003c027821902e60a741bb8945061201dc02c8093009a1e3c1058325012e0ea2045c0f50615020e2898503035a141a038c121094601c203fc0bf120e2622037c5e501ae1782036c00f0a11017e31380330ea901061428598806f0afc0a3403181360076147820b06f5003e00e800f004600dc012805f017e0a44157804f00620104105809280bf017c1c4871b019e1ca201bc01d001e008c0198025006e0e2433780cf0cf1017e39380cf0e3100de01980370cd900c60268186803b05d40078023012200c4045801c8063003c0b98091004600741288033010e00c42c885b7016a16ca007c2af009e003c0128076801f003c011806d00be24242af855702ea02fc27a80870136088c4a981ad0a8d01b601982af009e1452007c025001e020c011800f00da154c03781eb02ea13e2037c17305f101b60198518801f008c0378025018200cc03b819504aa1614007815f09fe05c4036406f82ea248c037802302e60be404781eb00fd01be0ba803300de0d9434984f10a2a1a1428b406f806605cc27885150a3e25ec28b4033804a00cc21082af00de05d402780e280df0abc037408381aa15b2036c567071215a2019c025055e002c0b28083006601b4017809d0bf205da04ec05900460244043809d013e01340f187d50e9606a4388409f8aae014c3e9409d8aa2078c39a4083855e013c0368033011e00bc157805d0e661a84041873c811f0abc0378552806700cc02fc2af009f00bc0cc800a806701b4157808f0d0605cc02f815100ee00cc04984ad009e082c0514093932e1d22047c2af02e601bc071408d827e031203bc55f07121572036c025055e002c0b2808d00ee16fc2d783890b7a16dc02781730b2e01b42d980fd035201643fc408d855e002c0b284f480ef009403b808d0b9210d41c480ad0b8d01de03b8023011a13e406785c2811b01dc1578195001501fe280815f09ed01de15785b5001606540cb859c80eb0abc005406f80ba00ba036c02d01fe029c49e405d832e002a00ec05902ba00ba007c5110b0a1474082856c80170284007800b039e00bc02c8070801f01b4007800b003a0164063808e801f0164005806d01da0174192831b064601d4007809f00de02cc06c407580b2002c017806d01da0c8c18d832500ba02cc063817300ea01fc03b809280ff003c04683a9013a01d403f810d038e0df440e857303ca070c2be40c786ea037c05b836b02da01240c7409d813a1e9205ec7b50f62054c3e0406d80160c6c036409d8f7a04743da406d91ea01b204bc2ff012d))) (q (ReplayFast.packedGroup 3 0xdc41b7850d13220cac04c8958801303bc058813f0012091c122831b06461434177899102da037a002c059000a00ba003c62f024e0212002c0b300e100060178059001e0004006800700ce100c017801700b2003c002801f0d0e0092000c007005e005c02c800f02ee23f40b5801501ee001400f800100061a1c16d80690942006a00ac02f00b20034007c007002e0224136826f02ed001e0038019002e062c00e800581ee03e40028036800f00844cc8007001e002a003c007002e006a007c0210032005c0178015001e0c9418d8029023623140158045114100ae015802d0f7e01cc410402990fa226c09a8131103e) (q (ReplayFast.packedGroup 1 0x240b880a51091001e0068001000a0bfc08b8003061a03ec02c802301d202ec0a6807d124a00bc003800a801b001417f811700960124008836f0012) (ReplayFast.packedGroup 0 0x2cc02c8013000a0bfc08b804b0092000c18680fb002200040068007004e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13509 : (runProg 6 (evenMask 217) (s13509,get4 s13509 0) p13509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [40] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 29] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  intro h16 h64 h78 h88 h90 h92 h96 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u96 (R u88 Z1236 88) 96) 120)
  have u86 := (R u120 (R u96 (R u88 Z1242 88) 96) 120)
  have u84 := (R u120 (R u96 (R u88 Z1245 88) 96) 120)
  have u72 := (R u120 (R u96 (R u88 Z1247 88) 96) 120)
  have u28 := (R u92 Z1413 92)
  have u95 := (R u96 (R u92 (R u88 Z1656 88) 92) 96)
  have u94 := (R u96 (R u92 (R u88 Z1662 88) 92) 96)
  have u80 := (R u96 (R u92 (R u88 Z1668 88) 92) 96)
  have u128 := (R u96 (R u92 (R u88 Z1669 88) 92) 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s13509 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z6965,(R u65 Z19 65),(R u65 Z19 65)⟩,Z2054,Z3864,(R (R Z5093 u78 78) u86 86)⟩,⟨⟨(R u65 Z446 65),Z7419,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u109 Z2313 109),(R Z4304 u84 84),Z5302⟩,⟨(R (R Z984 u84 84) u87 87),(R u113 Z2720 113),(R Z4750 u72 72),(R Z5494 u86 86)⟩,⟨Z1471,(R Z3258 u128 128),(R Z4891 u72 72),(R Z5827 u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7099 u95 95),(R u65 Z67 65),(R u65 Z67 65)⟩,Z2175,(R Z4028 u72 72),(R (R (R Z5119 u78 78) u90 90) u102 102)⟩,⟨⟨(R u107 Z545 107),(R Z7493 u95 95),(R u107 Z545 107),(R u107 Z545 107)⟩,(R u45 (R u43 Z2393 43) 45),(R Z4458 u90 90),(R (R Z5341 u84 84) u90 90)⟩,⟨Z1103,(R u120 Z2878 120),(R (R (R Z4784 u72 72) u84 84) u86 86),(R Z5536 u87 87)⟩,⟨Z1586,Z3451,(R Z4955 u86 86),Z6714⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z7257 u94 94) u95 95),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,(R u107 Z2229 107),Z4104,(R Z5180 u78 78)⟩,⟨⟨(R u45 Z628 45),(R Z7601 u94 94),(R u45 Z628 45),(R u45 Z628 45)⟩,(R u113 Z2509 113),Z4542,(R (R (R Z5423 u86 86) u87 87) u102 102)⟩,⟨Z1255,(R Z2996 u90 90),(R (R Z4808 u72 72) u86 86),(R Z5603 u90 90)⟩,⟨(R u43 Z1789 43),Z3591,Z4996,(R Z6830 u94 94)⟩⟩,⟨⟨⟨Z308,(R (R (R Z7344 u16 16) u80 80) u94 94),Z308,Z308⟩,(R u43 Z2252 43),(R Z4180 u78 78),(R Z5235 u90 90)⟩,⟨⟨(R (R Z773 u80 80) u95 95),(R Z7784 u94 94),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,(R u113 Z2556 113),Z4672,(R Z5448 u86 86)⟩,⟨(R Z1333 u28 28),(R Z3099 u128 128),(R Z4838 u72 72),Z5697⟩,⟨Z1965,Z3710,(R Z5068 u78 78),(R (R Z6925 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7001 u94 94) u95 95),(R u65 Z23 65),(R u65 Z23 65)⟩,Z2062,Z3881,(R (R Z5097 u78 78) u86 86)⟩,⟨⟨Z475,Z7440,Z475,Z475⟩,(R u109 Z2327 109),(R Z4360 u86 86),(R (R Z5316 u84 84) u86 86)⟩,⟨Z993,(R Z2757 u56 56),(R (R (R Z4755 u72 72) u78 78) u90 90),(R Z5502 u86 86)⟩,⟨Z1510,(R u64 Z3270 64),(R (R Z4908 u78 78) u90 90),Z5861⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7173 u16 16) u80 80),(R u65 Z71 65),(R u65 Z71 65)⟩,Z2203,(R Z4052 u78 78),(R (R Z5130 u78 78) u102 102)⟩,⟨⟨(R u107 Z557 107),Z7520,(R u107 Z557 107),(R u107 Z557 107)⟩,(R u109 (R u107 Z2419 107) 109),Z4488,(R (R Z5351 u84 84) u90 90)⟩,⟨Z1113,(R (R u120 Z2887 120) u128 128),(R (R (R Z4791 u72 72) u84 84) u102 102),(R (R Z5565 u87 87) u102 102)⟩,⟨Z1590,Z3458,(R Z4961 u86 86),Z6725⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z7296 u16 16) u80 80),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u107 Z2238 107),(R (R Z4138 u78 78) u90 90),(R Z5196 u84 84)⟩,⟨⟨(R u109 Z660 109),(R (R Z7697 u94 94) u95 95),(R u109 Z660 109),(R u109 Z660 109)⟩,(R u113 Z2513 113),Z4596,(R (R Z5428 u86 86) u87 87)⟩,⟨(R Z1305 u90 90),(R u107 Z3028 107),(R (R Z4820 u72 72) u87 87),(R (R Z5629 u90 90) u102 102)⟩,⟨Z1858,Z3652,Z5011,(R Z6851 u94 94)⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u87 87),(R (R (R Z7365 u16 16) u80 80) u94 94),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,(R u107 Z2272 107),Z4212,(R Z5241 u90 90)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u113 Z2604 113),Z4700,(R (R Z5456 u86 86) u102 102)⟩,⟨(R Z1383 u28 28),(R u126 (R u109 Z3139 109) 126),(R Z4848 u72 72),(R Z5726 u102 102)⟩,⟨Z2017,Z3735,(R (R (R Z5074 u78 78) u84 84) u87 87),(R (R Z6930 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7005 u94 94),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u120 Z2083 120),(R Z3984 u72 72),(R (R Z5103 u78 78) u87 87)⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z7456 u94 94),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,(R u45 Z2333 45),(R Z4396 u87 87),(R (R Z5322 u84 84) u86 86)⟩,⟨Z1065,Z2807,(R (R Z4765 u72 72) u78 78),(R (R (R Z5513 u87 87) u90 90) u102 102)⟩,⟨(R (R Z1516 u94 94) u95 95),Z3395,(R Z4924 u90 90),Z6044⟩⟩,⟨⟨⟨Z141,Z7191,Z141,Z141⟩,(R u43 Z2214 43),(R Z4064 u86 86),(R Z5142 u78 78)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z7535 u94 94),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,(R Z2457 u16 16),Z4512,(R Z5384 u84 84)⟩,⟨Z1161,Z2942,(R (R Z4796 u72 72) u84 84),(R Z5576 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z3464,(R Z4973 u87 87),(R Z6755 u94 94)⟩⟩,⟨⟨⟨Z263,(R (R Z7301 u16 16) u80 80),Z263,Z263⟩,(R u43 Z2243 43),(R Z4146 u78 78),(R (R Z5209 u86 86) u90 90)⟩,⟨⟨(R Z695 u16 16),(R Z7703 u94 94),(R Z695 u16 16),(R Z695 u16 16)⟩,(R u113 Z2521 113),(R Z4624 u102 102),(R (R (R Z5435 u86 86) u90 90) u102 102)⟩,⟨Z1314,(R u107 Z3042 107),(R (R Z4826 u72 72) u90 90),(R Z5642 u90 90)⟩,⟨Z1884,Z3671,Z5042,(R Z6892 u94 94)⟩⟩,⟨⟨⟨Z357,(R (R Z7383 u16 16) u80 80),Z357,Z357⟩,(R u107 Z2276 107),Z4232,Z5252⟩,⟨(R u113 (R u65 Z876 65) 113),Z2648,(R Z4734 u72 72),(R Z5475 u86 86)⟩,⟨(R u96 (R u92 Z1445 92) 96),(R u126 Z3201 126),(R Z4870 u72 72),Z5738⟩,⟨Z2043,Z3761,(R (R (R Z5080 u78 78) u84 84) u102 102),Z6940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7016,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u109 (R u107 Z2129 107) 109),(R Z4006 u72 72),(R (R Z5114 u78 78) u87 87)⟩,⟨⟨Z512,(R Z7464 u95 95),Z512,Z512⟩,(R u109 Z2356 109),(R (R Z4440 u90 90) u102 102),(R (R (R Z5332 u84 84) u87 87) u102 102)⟩,⟨(R Z1093 u86 86),(R u120 Z2867 120),(R Z4773 u72 72),(R (R Z5518 u87 87) u90 90)⟩,⟨Z1536,Z3434,(R Z4946 u84 84),(R (R (R Z6261 u16 16) u80 80) u95 95)⟩⟩,⟨⟨⟨Z161,(R Z7218 u94 94),Z161,Z161⟩,(R u43 Z2224 43),Z4088,(R (R Z5169 u78 78) u102 102)⟩,⟨⟨(R u92 Z605 92),Z7584,(R u92 Z605 92),(R u92 Z605 92)⟩,(R (R Z2486 u80 80) u128 128),Z4528,(R (R (R Z5418 u86 86) u87 87) u90 90)⟩,⟨Z1166,(R u126 Z2978 126),(R (R Z4801 u72 72) u86 86),(R Z5593 u90 90)⟩,⟨(R Z1779 u102 102),Z3572,(R Z4985 u90 90),Z6795⟩⟩,⟨⟨⟨(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),(R (R (R Z7312 u16 16) u80 80) u95 95),(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102)⟩,(R u43 Z2248 43),(R Z4164 u78 78),(R Z5217 u86 86)⟩,⟨⟨(R Z747 u16 16),(R (R Z7773 u94 94) u95 95),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u113 Z2551 113),(R Z4648 u102 102),(R (R Z5440 u86 86) u90 90)⟩,⟨Z1324,(R u64 Z3057 64),(R (R Z4832 u72 72) u90 90),(R Z5681 u102 102)⟩,⟨Z1955,Z3683,(R (R Z5057 u78 78) u84 84),(R (R Z6918 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R Z377 u16 16) u24 24),Z7412,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,(R u45 Z2308 45),(R (R Z4254 u84 84) u86 86),(R Z5291 u102 102)⟩,⟨(R (R (R Z931 u84 84) u86 86) u90 90),(R u49 Z2688 49),(R Z4740 u72 72),(R (R Z5483 u86 86) u102 102)⟩,⟨Z1466,(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R Z4882 u72 72) u102 102),Z5796⟩,⟨Z2049,Z3830,(R (R (R Z5088 u78 78) u86 86) u87 87),(R Z6951 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6967,(R u65 Z20 65),(R u65 Z20 65)⟩,Z2056,Z3866,(R (R (R Z5094 u78 78) u86 86) u102 102)⟩,⟨⟨Z459,(R Z7435 u94 94),Z459,Z459⟩,(R u109 Z2315 109),(R Z4326 u86 86),(R (R (R Z5313 u84 84) u86 86) u87 87)⟩,⟨(R (R Z985 u84 84) u87 87),(R u113 Z2725 113),(R (R Z4751 u72 72) u78 78),(R Z5496 u86 86)⟩,⟨Z1477,(R (R Z3260 u95 95) u128 128),(R Z4893 u72 72),Z5842⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7139 u94 94),(R u65 Z68 65),(R u65 Z68 65)⟩,Z2177,(R Z4032 u72 72),(R (R Z5122 u78 78) u90 90)⟩,⟨⟨(R u107 Z548 107),(R Z7513 u94 94),(R u107 Z548 107),(R u107 Z548 107)⟩,(R u45 (R u43 Z2394 43) 45),(R Z4460 u90 90),(R (R Z5346 u84 84) u90 90)⟩,⟨Z1104,(R u120 (R u88 Z2879 88) 120),(R (R (R Z4785 u72 72) u84 84) u87 87),(R (R Z5560 u87 87) u102 102)⟩,⟨Z1587,Z3452,(R Z4957 u86 86),(R (R Z6715 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z7263 u94 94),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u107 Z2230 107),Z4112,(R Z5182 u78 78)⟩,⟨⟨(R u45 Z634 45),(R Z7602 u94 94),(R u45 Z634 45),(R u45 Z634 45)⟩,(R u113 Z2510 113),Z4544,(R (R Z5424 u86 86) u87 87)⟩,⟨(R Z1301 u90 90),(R u43 Z3005 43),(R (R Z4810 u72 72) u86 86),(R Z5605 u90 90)⟩,⟨(R u107 Z1815 107),Z3593,(R Z5004 u102 102),Z6834⟩⟩,⟨⟨⟨Z309,(R (R (R Z7345 u16 16) u80 80) u95 95),Z309,Z309⟩,(R u107 Z2269 107),(R Z4188 u78 78),(R Z5236 u90 90)⟩,⟨⟨(R (R Z774 u80 80) u95 95),(R Z7788 u94 94),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,(R u113 Z2557 113),Z4676,(R Z5449 u86 86)⟩,⟨Z1360,(R u45 Z3121 45),(R (R Z4841 u72 72) u102 102),Z5699⟩,⟨Z1967,Z3715,(R Z5070 u78 78),(R (R Z6926 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7002 u94 94),(R u65 Z24 65),(R u65 Z24 65)⟩,Z2064,Z3884,(R (R Z5099 u78 78) u86 86)⟩,⟨⟨Z478,Z7442,Z478,Z478⟩,(R u109 Z2328 109),(R Z4366 u86 86),(R (R Z5318 u84 84) u86 86)⟩,⟨Z999,(R u126 (R u120 Z2762 120) 126),(R (R Z4756 u72 72) u78 78),(R Z5507 u86 86)⟩,⟨(R (R Z1513 u94 94) u95 95),Z3339,(R (R Z4913 u78 78) u102 102),Z6033⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7177 u16 16) u80 80),(R u65 Z117 65),(R u65 Z117 65)⟩,Z2204,Z4056,(R Z5132 u78 78)⟩,⟨⟨Z565,(R (R Z7531 u94 94) u95 95),Z565,Z565⟩,(R u109 (R u107 Z2420 107) 109),Z4496,(R Z5357 u84 84)⟩,⟨Z1114,(R u113 Z2928 113),(R (R Z4792 u72 72) u84 84),(R Z5566 u87 87)⟩,⟨Z1591,Z3460,(R Z4963 u86 86),Z6726⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z7298 u16 16) u80 80) u94 94),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u107 Z2240 107),(R (R Z4140 u78 78) u90 90),(R Z5202 u84 84)⟩,⟨⟨(R u109 Z664 109),(R Z7698 u94 94),(R u109 Z664 109),(R u109 Z664 109)⟩,(R u113 Z2515 113),Z4600,(R (R Z5430 u86 86) u87 87)⟩,⟨Z1306,(R u107 Z3031 107),(R (R Z4821 u72 72) u87 87),(R (R Z5631 u90 90) u102 102)⟩,⟨Z1859,Z3653,Z5023,(R Z6852 u94 94)⟩⟩,⟨⟨⟨(R (R Z350 u72 72) u87 87),(R (R (R Z7366 u16 16) u80 80) u94 94),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,(R u107 Z2273 107),Z4220,(R Z5242 u90 90)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u113 Z2616 113),Z4708,(R Z5459 u86 86)⟩,⟨(R Z1385 u28 28),(R u126 (R u109 Z3141 109) 126),(R Z4853 u72 72),(R Z5729 u102 102)⟩,⟨Z2018,Z3758,(R (R (R Z5075 u78 78) u84 84) u90 90),Z6933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7006 u94 94),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u120 Z2092 120),(R (R Z3998 u72 72) u90 90),(R (R Z5109 u78 78) u87 87)⟩,⟨⟨(R Z509 u90 90),(R Z7457 u94 94),(R Z509 u90 90),(R Z509 u90 90)⟩,(R u45 Z2334 45),(R Z4404 u87 87),(R (R Z5324 u84 84) u86 86)⟩,⟨(R (R Z1089 u86 86) u87 87),(R u120 Z2815 120),(R (R Z4767 u72 72) u78 78),(R (R Z5514 u87 87) u90 90)⟩,⟨Z1524,Z3399,Z4931,(R Z6068 u94 94)⟩⟩,⟨⟨⟨Z158,(R Z7193 u94 94),Z158,Z158⟩,(R u43 Z2216 43),(R Z4072 u90 90),(R Z5145 u78 78)⟩,⟨⟨(R Z589 u28 28),(R Z7536 u94 94),(R Z589 u28 28),(R Z589 u28 28)⟩,(R Z2482 u128 128),Z4518,(R Z5403 u84 84)⟩,⟨Z1163,Z2946,(R (R Z4798 u72 72) u84 84),(R Z5587 u90 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z3465,(R Z4979 u90 90),(R (R Z6772 u16 16) u80 80)⟩⟩,⟨⟨⟨Z267,(R (R Z7303 u16 16) u80 80),Z267,Z267⟩,(R u43 Z2244 43),(R Z4148 u78 78),(R Z5210 u86 86)⟩,⟨⟨Z696,(R Z7707 u95 95),Z696,Z696⟩,Z2522,(R Z4628 u102 102),(R (R Z5436 u86 86) u90 90)⟩,⟨Z1315,(R u107 Z3044 107),(R (R Z4827 u72 72) u90 90),(R Z5644 u90 90)⟩,⟨Z1885,Z3672,Z5044,(R (R Z6901 u16 16) u80 80)⟩⟩,⟨⟨⟨Z360,Z7400,Z360,Z360⟩,(R u107 Z2277 107),Z4236,Z5262⟩,⟨Z883,(R u120 Z2659 120),(R (R Z4736 u72 72) u86 86),(R Z5476 u86 86)⟩,⟨(R u96 (R u92 Z1446 92) 96),(R (R u126 Z3205 126) u128 128),(R Z4875 u72 72),Z5740⟩,⟨Z2044,Z3763,(R (R Z5082 u78 78) u84 84),Z6942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z7062 u16 16) u80 80),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u109 (R u107 Z2139 107) 109),(R Z4008 u72 72),(R (R Z5115 u78 78) u90 90)⟩,⟨⟨(R u43 Z519 43),(R Z7465 u95 95),(R u43 Z519 43),(R u43 Z519 43)⟩,(R u126 (R u109 Z2358 109) 126),(R Z4444 u90 90),(R (R Z5335 u84 84) u87 87)⟩,⟨Z1100,(R u120 (R u88 Z2870 88) 120),(R Z4778 u72 72),(R (R Z5520 u87 87) u90 90)⟩,⟨Z1583,Z3436,(R (R Z4952 u86 86) u87 87),(R Z6316 u94 94)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R Z7239 u94 94),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,(R u43 Z2225 43),(R Z4092 u102 102),(R (R Z5171 u78 78) u102 102)⟩,⟨⟨(R Z613 u80 80),(R (R Z7597 u94 94) u95 95),(R Z613 u80 80),(R Z613 u80 80)⟩,(R u113 Z2506 113),Z4532,(R (R Z5419 u86 86) u87 87)⟩,⟨Z1167,(R u126 Z2983 126),(R (R Z4802 u72 72) u86 86),(R Z5595 u90 90)⟩,⟨(R Z1780 u102 102),Z3574,(R Z4986 u90 90),(R Z6797 u94 94)⟩⟩,⟨⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R (R Z7314 u16 16) u80 80),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,(R u43 Z2249 43),(R Z4166 u78 78),(R Z5219 u86 86)⟩,⟨⟨(R Z748 u16 16),(R Z7776 u94 94),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u113 Z2553 113),Z4652,(R (R Z5442 u86 86) u90 90)⟩,⟨Z1325,(R u64 Z3063 64),(R (R Z4833 u72 72) u90 90),(R Z5684 u102 102)⟩,⟨Z1956,Z3684,(R (R Z5058 u78 78) u86 86),(R (R Z6919 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R Z378 u16 16) u24 24),(R Z7414 u94 94),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,(R u45 Z2310 45),(R (R Z4256 u84 84) u86 86),Z5292⟩,⟨(R (R Z934 u86 86) u90 90),(R u113 Z2708 113),(R (R Z4743 u72 72) u102 102),(R (R Z5485 u86 86) u102 102)⟩,⟨Z1467,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z4883 u72 72),Z5806⟩,⟨Z2050,Z3859,(R (R (R Z5089 u78 78) u86 86) u90 90),Z6960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6983 u94 94),(R u65 Z21 65),(R u65 Z21 65)⟩,Z2058,Z3875,(R (R Z5095 u78 78) u86 86)⟩,⟨⟨Z471,(R Z7436 u95 95),Z471,Z471⟩,(R u109 Z2316 109),(R Z4350 u86 86),(R (R (R Z5314 u84 84) u86 86) u90 90)⟩,⟨(R Z986 u84 84),(R u113 Z2726 113),(R (R (R Z4753 u72 72) u78 78) u86 86),(R Z5498 u86 86)⟩,⟨Z1489,(R (R Z3261 u95 95) u128 128),(R Z4902 u72 72),Z5854⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7140 u94 94),(R u65 Z69 65),(R u65 Z69 65)⟩,Z2178,(R Z4040 u72 72),(R (R Z5124 u78 78) u90 90)⟩,⟨⟨(R u107 Z551 107),(R Z7514 u95 95),(R u107 Z551 107),(R u107 Z551 107)⟩,(R u45 (R u43 Z2395 43) 45),(R Z4468 u90 90),(R (R Z5347 u84 84) u90 90)⟩,⟨Z1105,(R u120 (R u88 Z2882 88) 120),(R (R (R Z4786 u72 72) u84 84) u90 90),(R (R Z5561 u87 87) u102 102)⟩,⟨Z1588,Z3454,(R (R Z4958 u86 86) u102 102),(R Z6722 u94 94)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z7293 u16 16) u80 80),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u107 Z2235 107),Z4120,(R (R Z5193 u84 84) u86 86)⟩,⟨⟨(R u109 Z657 109),(R Z7606 u95 95),(R u109 Z657 109),(R u109 Z657 109)⟩,(R u113 Z2511 113),Z4552,(R (R Z5425 u86 86) u87 87)⟩,⟨(R Z1302 u90 90),(R u43 Z3009 43),(R (R Z4812 u72 72) u86 86),(R Z5607 u90 90)⟩,⟨Z1837,Z3595,Z5006,(R (R Z6848 u94 94) u95 95)⟩⟩,⟨⟨⟨Z310,(R (R Z7351 u16 16) u80 80),Z310,Z310⟩,(R u107 Z2270 107),(R Z4200 u87 87),(R Z5238 u90 90)⟩,⟨⟨(R (R Z775 u80 80) u95 95),(R Z7791 u94 94),(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,(R u113 Z2558 113),Z4684,(R Z5451 u86 86)⟩,⟨(R Z1381 u28 28),(R u126 (R u109 Z3134 109) 126),(R Z4843 u72 72),Z5719⟩,⟨Z2006,Z3724,(R Z5072 u78 78),(R (R Z6928 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7003 u94 94),(R u65 Z26 65),(R u65 Z26 65)⟩,Z2080,(R Z3976 u72 72),(R (R Z5101 u78 78) u86 86)⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z7453 u94 94) u95 95),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,(R u45 Z2330 45),(R (R Z4370 u87 87) u90 90),(R (R (R Z5319 u84 84) u86 86) u102 102)⟩,⟨Z1005,(R u126 (R u120 Z2771 120) 126),(R (R Z4757 u72 72) u78 78),(R (R Z5509 u87 87) u90 90)⟩,⟨(R (R Z1514 u94 94) u95 95),Z3392,(R Z4915 u78 78),(R (R Z6037 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z7180 u16 16) u80 80) u95 95),(R u65 Z126 65),(R u65 Z126 65)⟩,Z2206,(R Z4060 u84 84),(R Z5135 u78 78)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z7533 u94 94),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R u109 (R u107 Z2421 107) 109),Z4502,(R Z5362 u84 84)⟩,⟨Z1115,(R u113 Z2934 113),(R (R Z4793 u72 72) u84 84),(R Z5572 u87 87)⟩,⟨Z1592,Z3462,(R Z4965 u86 86),(R Z6739 u94 94)⟩⟩,⟨⟨⟨Z261,(R (R (R Z7299 u16 16) u80 80) u95 95),Z261,Z261⟩,(R u107 Z2241 107),(R Z4142 u78 78),(R Z5207 u84 84)⟩,⟨⟨(R Z693 u16 16),(R Z7700 u94 94),(R Z693 u16 16),(R Z693 u16 16)⟩,(R u113 Z2516 113),Z4604,(R (R Z5431 u86 86) u90 90)⟩,⟨Z1312,(R u107 Z3033 107),(R (R Z4823 u72 72) u87 87),(R Z5638 u90 90)⟩,⟨Z1862,Z3654,(R Z5030 u102 102),(R Z6853 u94 94)⟩⟩,⟨⟨⟨(R (R Z351 u72 72) u87 87),(R (R (R Z7368 u16 16) u80 80) u94 94),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,(R u107 Z2274 107),(R Z4224 u102 102),(R Z5244 u90 90)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u113 Z2617 113),Z4728,(R Z5461 u86 86)⟩,⟨(R u92 Z1388 92),(R u109 Z3147 109),(R Z4856 u72 72),Z5732⟩,⟨Z2020,Z3759,(R (R Z5076 u78 78) u84 84),Z6935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7009 u95 95),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z2097 u72 72) u102 102),(R (R Z4000 u72 72) u90 90),(R (R Z5110 u78 78) u87 87)⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z7458 u94 94),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,(R u45 Z2336 45),(R Z4426 u90 90),(R (R Z5326 u84 84) u86 86)⟩,⟨(R (R Z1090 u86 86) u87 87),(R u120 Z2818 120),(R (R Z4771 u72 72) u90 90),(R (R Z5515 u87 87) u90 90)⟩,⟨Z1525,Z3432,(R (R Z4937 u84 84) u86 86),Z6088⟩⟩,⟨⟨⟨Z159,Z7200,Z159,Z159⟩,(R u43 Z2222 43),Z4078,(R Z5159 u78 78)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z7579 u94 94),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,(R (R Z2484 u80 80) u128 128),Z4520,(R Z5405 u84 84)⟩,⟨Z1164,Z2962,(R (R (R Z4799 u72 72) u86 86) u87 87),(R (R Z5590 u90 90) u102 102)⟩,⟨Z1742,Z3517,(R Z4980 u90 90),(R Z6784 u94 94)⟩⟩,⟨⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R (R Z7305 u16 16) u80 80),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,(R u43 Z2245 43),(R Z4156 u78 78),(R (R Z5214 u86 86) u102 102)⟩,⟨⟨Z724,(R (R Z7771 u94 94) u95 95),Z724,Z724⟩,(R u113 Z2549 113),(R Z4632 u102 102),(R (R Z5437 u86 86) u90 90)⟩,⟨Z1316,Z3047,(R (R Z4829 u72 72) u90 90),(R Z5646 u90 90)⟩,⟨Z1887,Z3680,Z5046,(R Z6909 u95 95)⟩⟩,⟨⟨⟨Z366,(R Z7402 u94 94),Z366,Z366⟩,(R u45 Z2299 45),Z4244,(R Z5286 u102 102)⟩,⟨Z894,(R u120 Z2671 120),(R (R Z4738 u72 72) u90 90),(R Z5480 u86 86)⟩,⟨(R u96 (R u92 Z1458 92) 96),(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R Z4877 u72 72) u102 102),Z5742⟩,⟨Z2046,Z3764,(R (R Z5083 u78 78) u84 84),Z6948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z7073 u94 94),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u109 (R u107 Z2140 107) 109),(R Z4016 u72 72),(R (R Z5116 u78 78) u90 90)⟩,⟨⟨(R u43 Z522 43),Z7490,(R u43 Z522 43),(R u43 Z522 43)⟩,(R u126 (R u109 Z2361 109) 126),(R Z4448 u90 90),(R (R Z5337 u84 84) u87 87)⟩,⟨Z1101,(R u120 (R u88 Z2873 88) 120),(R Z4781 u72 72),(R (R Z5524 u87 87) u102 102)⟩,⟨Z1584,Z3437,(R (R Z4953 u86 86) u90 90),Z6336⟩⟩,⟨⟨⟨(R Z189 u72 72),Z7243,(R Z189 u72 72),(R Z189 u72 72)⟩,(R u107 Z2227 107),Z4096,(R Z5172 u78 78)⟩,⟨⟨Z618,(R Z7599 u94 94),Z618,Z618⟩,(R u113 Z2507 113),Z4534,(R (R Z5420 u86 86) u87 87)⟩,⟨Z1168,(R u126 Z2984 126),(R (R Z4804 u72 72) u86 86),(R (R Z5600 u90 90) u102 102)⟩,⟨(R Z1782 u102 102),Z3575,(R Z4988 u90 90),(R Z6809 u94 94)⟩⟩,⟨⟨⟨(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),(R (R (R Z7323 u16 16) u80 80) u94 94),(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102)⟩,(R u43 Z2250 43),(R Z4168 u78 78),(R Z5221 u86 86)⟩,⟨⟨(R Z749 u16 16),(R Z7778 u94 94),(R Z749 u16 16),(R Z749 u16 16)⟩,(R u113 Z2554 113),Z4656,(R Z5443 u86 86)⟩,⟨Z1326,(R Z3076 u28 28),(R (R Z4835 u72 72) u90 90),Z5693⟩,⟨Z1959,Z3707,(R (R Z5060 u78 78) u90 90),(R (R (R Z6923 u16 16) u80 80) u94 94)⟩⟩,⟨⟨⟨(R (R Z379 u16 16) u24 24),(R Z7415 u95 95),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,(R u45 Z2311 45),(R Z4288 u84 84),Z5298⟩,⟨Z941,(R u113 Z2712 113),(R Z4745 u72 72),(R (R Z5487 u86 86) u102 102)⟩,⟨Z1468,(R u64 Z3220 64),(R Z4888 u72 72),(R Z5823 u102 102)⟩,⟨Z2051,Z3861,(R (R Z5090 u78 78) u86 86),(R Z6962 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z6988,(R u65 Z22 65),(R u65 Z22 65)⟩,Z2060,Z3880,(R (R Z5096 u78 78) u86 86)⟩,⟨⟨Z472,Z7439,Z472,Z472⟩,(R u109 Z2317 109),(R Z4358 u86 86),(R (R Z5315 u84 84) u86 86)⟩,⟨Z992,Z2734,(R (R (R Z4754 u72 72) u78 78) u87 87),(R Z5500 u86 86)⟩,⟨Z1490,(R (R Z3262 u95 95) u128 128),(R (R Z4906 u78 78) u86 86),Z5856⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7141 u94 94),(R u65 Z70 65),(R u65 Z70 65)⟩,Z2202,(R Z4048 u72 72),(R (R Z5126 u78 78) u90 90)⟩,⟨⟨(R u107 Z556 107),Z7517,(R u107 Z556 107),(R u107 Z556 107)⟩,(R u109 (R u107 Z2409 107) 109),Z4472,(R (R Z5349 u84 84) u90 90)⟩,⟨Z1112,(R u120 (R u88 Z2885 88) 120),(R (R Z4788 u72 72) u84 84),(R (R Z5563 u87 87) u102 102)⟩,⟨Z1589,Z3456,(R Z4960 u86 86),(R Z6723 u95 95)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z7294 u16 16) u80 80),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u107 Z2236 107),(R Z4124 u78 78),(R (R Z5194 u84 84) u87 87)⟩,⟨⟨(R u109 Z659 109),(R Z7608 u95 95),(R u109 Z659 109),(R u109 Z659 109)⟩,(R u113 Z2512 113),(R Z4592 u102 102),(R (R Z5426 u86 86) u87 87)⟩,⟨(R Z1304 u90 90),(R u43 Z3018 43),(R (R (R Z4813 u72 72) u87 87) u90 90),(R (R Z5626 u90 90) u102 102)⟩,⟨Z1856,Z3620,Z5009,(R Z6850 u94 94)⟩⟩,⟨⟨⟨(R Z348 u72 72),(R (R (R (R Z7362 u16 16) u80 80) u94 94) u95 95),(R Z348 u72 72),(R Z348 u72 72)⟩,(R u107 Z2271 107),(R Z4204 u90 90),(R (R Z5239 u90 90) u102 102)⟩,⟨(R Z776 u95 95),(R u113 Z2603 113),Z4692,(R Z5453 u86 86)⟩,⟨(R Z1382 u28 28),(R u126 (R u109 Z3137 109) 126),(R Z4846 u72 72),Z5720⟩,⟨Z2015,Z3733,(R (R (R Z5073 u78 78) u84 84) u86 86),(R (R Z6929 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7004 u94 94),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u120 Z2081 120),(R (R Z3980 u72 72) u78 78),(R (R (R Z5102 u78 78) u87 87) u90 90)⟩,⟨⟨(R Z507 u78 78),(R Z7455 u94 94),(R Z507 u78 78),(R Z507 u78 78)⟩,(R u45 Z2331 45),(R Z4378 u87 87),(R (R Z5321 u84 84) u86 86)⟩,⟨Z1044,Z2787,(R (R Z4762 u72 72) u78 78),(R (R Z5510 u87 87) u90 90)⟩,⟨(R (R Z1515 u94 94) u95 95),Z3394,(R Z4922 u86 86),(R (R Z6040 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7181 u16 16) u80 80),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u43 Z2212 43),(R Z4062 u86 86),(R (R Z5140 u78 78) u102 102)⟩,⟨⟨(R Z587 u16 16),(R Z7534 u94 94),(R Z587 u16 16),(R Z587 u16 16)⟩,Z2435,Z4504,(R (R Z5365 u84 84) u102 102)⟩,⟨Z1159,(R u113 Z2937 113),(R (R Z4794 u72 72) u84 84),(R Z5574 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z3463,(R (R Z4966 u87 87) u90 90),(R (R Z6748 u16 16) u80 80)⟩⟩,⟨⟨⟨Z262,(R (R Z7300 u16 16) u80 80),Z262,Z262⟩,Z2242,(R Z4144 u78 78),(R (R Z5208 u86 86) u87 87)⟩,⟨⟨(R Z694 u16 16),(R Z7701 u94 94),(R Z694 u16 16),(R Z694 u16 16)⟩,(R u113 Z2518 113),Z4612,(R (R Z5434 u86 86) u90 90)⟩,⟨Z1313,(R u107 Z3037 107),(R (R Z4825 u72 72) u87 87),(R Z5640 u90 90)⟩,⟨Z1879,Z3656,Z5036,(R (R Z6885 u16 16) u80 80)⟩⟩,⟨⟨⟨Z354,(R (R Z7377 u16 16) u80 80),Z354,Z354⟩,(R u107 Z2275 107),Z4228,(R Z5246 u90 90)⟩,⟨(R u113 (R u65 Z875 65) 113),Z2626,(R (R Z4733 u72 72) u78 78),(R Z5463 u86 86)⟩,⟨(R u92 Z1389 92),(R u126 Z3189 126),(R Z4858 u72 72),Z5733⟩,⟨Z2021,Z3760,(R (R Z5077 u78 78) u84 84),(R Z6937 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7012 u95 95),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u45 (R u43 Z2103 43) 45),(R Z4004 u72 72),(R (R Z5112 u78 78) u87 87)⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z7459 u94 94),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,(R u45 Z2338 45),(R Z4428 u90 90),(R (R Z5328 u84 84) u87 87)⟩,⟨(R (R Z1091 u86 86) u87 87),(R u120 Z2821 120),(R Z4772 u72 72),(R (R Z5516 u87 87) u90 90)⟩,⟨Z1527,Z3433,(R (R Z4939 u84 84) u90 90),(R Z6197 u94 94)⟩⟩,⟨⟨⟨Z160,Z7204,Z160,Z160⟩,(R u43 Z2223 43),Z4080,(R (R Z5166 u78 78) u102 102)⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z7583,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,(R (R Z2485 u80 80) u128 128),(R Z4524 u102 102),(R Z5407 u84 84)⟩,⟨Z1165,(R u126 Z2973 126),(R (R (R Z4800 u72 72) u86 86) u90 90),(R Z5592 u90 90)⟩,⟨(R Z1778 u102 102),Z3570,(R (R Z4983 u90 90) u102 102),Z6788⟩⟩,⟨⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z7311 u16 16) u80 80) u94 94),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,(R u43 Z2246 43),(R (R Z4160 u78 78) u102 102),(R Z5216 u86 86)⟩,⟨⟨(R Z746 u16 16),(R (R Z7772 u94 94) u95 95),(R Z746 u16 16),(R Z746 u16 16)⟩,(R u113 Z2550 113),(R Z4640 u102 102),(R (R Z5438 u86 86) u90 90)⟩,⟨Z1317,Z3052,(R (R (R Z4830 u72 72) u90 90) u102 102),Z5657⟩,⟨(R u45 Z1892 45),Z3682,Z5048,(R (R Z6917 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z375 u16 16),(R Z7403 u95 95),(R Z375 u16 16),(R Z375 u16 16)⟩,(R u45 Z2301 45),Z4252,(R Z5289 u102 102)⟩,⟨(R (R (R Z930 u84 84) u86 86) u90 90),(R Z2678 u84 84),(R Z4739 u72 72),(R (R Z5482 u86 86) u102 102)⟩,⟨(R u92 (R (R Z1463 u84 84) u90 90) 92),(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R Z4880 u72 72) u102 102),Z5744⟩,⟨Z2047,Z3810,(R (R Z5087 u78 78) u84 84),(R Z6950 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z7074 u95 95),(R u65 Z65 65),(R u65 Z65 65)⟩,Z2155,(R (R Z4020 u72 72) u102 102),(R (R Z5118 u78 78) u90 90)⟩,⟨⟨(R u43 Z531 43),(R Z7492 u94 94),(R u43 Z531 43),(R u43 Z531 43)⟩,(R u45 (R u43 Z2383 43) 45),(R Z4452 u90 90),(R (R Z5339 u84 84) u87 87)⟩,⟨Z1102,(R u120 (R u88 Z2876 88) 120),(R Z4783 u72 72),(R Z5526 u87 87)⟩,⟨Z1585,Z3439,(R Z4954 u86 86),(R Z6588 u94 94)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z7246,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,(R u107 Z2228 107),Z4100,(R Z5178 u78 78)⟩,⟨⟨(R u45 Z622 45),(R Z7600 u94 94),(R u45 Z622 45),(R u45 Z622 45)⟩,(R u113 Z2508 113),Z4536,(R (R Z5422 u86 86) u87 87)⟩,⟨Z1254,(R u126 Z2989 126),(R (R Z4807 u72 72) u86 86),(R Z5602 u90 90)⟩,⟨Z1784,Z3578,(R Z4990 u90 90),(R Z6810 u95 95)⟩⟩,⟨⟨⟨Z300,(R (R Z7328 u16 16) u80 80),Z300,Z300⟩,(R u43 Z2251 43),(R Z4172 u78 78),(R (R Z5222 u87 87) u90 90)⟩,⟨⟨Z750,(R Z7783 u94 94),Z750,Z750⟩,(R u113 Z2555 113),Z4664,(R (R Z5446 u86 86) u102 102)⟩,⟨Z1327,(R u92 Z3093 92),(R (R Z4837 u72 72) u90 90),Z5695⟩,⟨Z1962,Z3708,(R Z5067 u78 78),(R (R (R Z6924 u16 16) u80 80) u95 95)⟩⟩,⟨⟨⟨(R u65 Z440 65),Z7417,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u45 Z2312 45),(R Z4292 u84 84),Z5300⟩,⟨(R (R Z983 u84 84) u87 87),(R u113 Z2714 113),(R Z4748 u72 72),(R Z5493 u86 86)⟩,⟨Z1470,Z3237,(R Z4889 u72 72),(R Z5825 u102 102)⟩,⟨Z2053,Z3863,(R (R Z5091 u78 78) u86 86),(R Z6963 u95 95)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13509 ok13509)
