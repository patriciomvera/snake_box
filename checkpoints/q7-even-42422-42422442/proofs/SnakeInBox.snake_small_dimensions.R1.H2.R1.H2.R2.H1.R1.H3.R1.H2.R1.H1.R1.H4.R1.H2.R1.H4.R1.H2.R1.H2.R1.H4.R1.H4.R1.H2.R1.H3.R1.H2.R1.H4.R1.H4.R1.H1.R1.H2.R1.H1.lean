import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s38381 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 91270203015206) (lf 57349)) (node (lf 12953329809) (lf 864791194952532022) (lf 12953329809) (lf 12953329809)) (node (lf 12819325087) (lf 927828392710619166) (lf 12819325087) (lf 12819325087)) (node (lf 1810637) (lf 936823495659749384) (lf 1810637) (lf 1810637))) (node (node (lf 79790579942186610048679940) (lf 3244349) (lf 6789167521225479897124) (lf 79790579942186610048679940)) (node (lf 12550758539) (lf 1135030262339436640) (lf 12550758539) (lf 12550758539)) (node (lf 99135754527527676485877828) (lf 123153356161064) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 116010288382000) (lf 16040927463) (lf 16040927463))) (node (node (lf 1225023082331250702) (lf 3342701) (lf 855775192826740774) (lf 1225023082331250702)) (node (lf 12953460881) (lf 7822338300747308433424) (lf 12953460881) (lf 12953460881)) (node (lf 1071971074416656526) (lf 9298059833138968330294) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 9298240007368015970476) (lf 6789149491433807593480) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 6715326495144419672198) (lf 1008895936929988632) (lf 8707800048277673082928) (lf 6715326495144419672198)) (node (lf 1515577) (lf 1080969473886257176) (lf 1515577) (lf 1515577)) (node (lf 679959) (lf 1008911877701107776) (lf 679959) (lf 679959)) (node (lf 16577781943) (lf 747675607495917582) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335431) (lf 3326229) (lf 96767761154096) (lf 1335431)) (node (lf 10773096719422698307588) (lf 102265521111098) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 4362543153) (lf 918828887084204072) (lf 4362543153) (lf 4362543153)) (node (lf 942181) (lf 950356288330924052) (lf 942181) (lf 942181))) (node (node (lf 2885804043) (lf 3375433) (lf 801730897652367396) (lf 2885804043)) (node (lf 130304007577771) (lf 6346391609265000529936) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107668906121) (lf 1080966176693501996) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789388489) (lf 1062965522885083192) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14027071633) (lf 3449251) (lf 8707655929791062081578) (lf 14027071633)) (node (lf 12550824083) (lf 131951059992592) (lf 12550824083) (lf 12550824083)) (node (lf 123709085573325) (lf 7379562422871689527354) (lf 123709085573325) (lf 123709085573325)) (node (lf 1958123) (lf 8707655911099364409352) (lf 1958123) (lf 1958123))) (node (node (lf 119309428072601) (lf 1008895937332641822) (lf 9003074058645175894072) (lf 119309428072601)) (node (lf 105565532897432) (lf 9298113859841822457880) (lf 105565532897432) (lf 105565532897432)) (node (lf 5973385289) (lf 1008916275747618888) (lf 5973385289) (lf 5973385289)) (node (lf 2056435) (lf 747685509006147604) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10000343173) (lf 3260709) (lf 855785095008075832) (lf 10000343173)) (node (lf 15503646887) (lf 107215269593152) (lf 15503646887) (lf 15503646887)) (node (lf 1663171) (lf 1008908577555300392) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 127557510103144) (lf 1925283) (lf 1925283))) (node (node (lf 11611021445) (lf 3424597) (lf 1044925280483246116) (lf 11611021445)) (node (lf 12819243151) (lf 7084324422609508073488) (lf 12819243151) (lf 12819243151)) (node (lf 1679437) (lf 9298059827641410191404) (lf 1679437) (lf 1679437)) (node (lf 16846282987) (lf 720654014831771656) (lf 16846282987) (lf 16846282987))) (node (node (lf 46730922074131) (lf 878296495001272336) (lf 8560145027595900534826) (lf 46730922074131)) (node (lf 101167016476820) (lf 1008889885857480728) (lf 101167016476820) (lf 101167016476820)) (node (lf 123709085524113) (lf 9298077849736501100602) (lf 123709085524113) (lf 123709085524113)) (node (lf 8892402629997261095088) (lf 1062924286098374664) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12550660251) (lf 113262784528424) (lf 1062977062656868412) (lf 12550660251)) (node (lf 1126004372998078634) (lf 7527046288075924013086) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 761939) (lf 131955086524492) (lf 761939) (lf 761939)) (node (lf 139104664527069) (lf 6494019607249497178132) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 9597689991) (lf 3178801) (lf 1062957274937262148) (lf 9597689991)) (node (lf 57727649128485) (lf 112161125761100) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630279) (lf 131954817695784) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 1062965521677123622) (lf 15906709733) (lf 15906709733))) (node (node (lf 13892722831) (lf 3514795) (lf 6494019617145101828134) (lf 13892722831)) (node (lf 1071961176731336846) (lf 8264979093723850162192) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 15906611405) (lf 9298167914032467279916) (lf 15906611405) (lf 15906611405)) (node (lf 139104127639757) (lf 936836692550746120) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1220741) (lf 131952335257616) (lf 7010591507102250238000) (lf 1220741)) (node (lf 105015777091751) (lf 7822239225953552613400) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327672045589) (lf 9298059838636526469184) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936103172250681444) (lf 7231790287708884205582) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 105014166282383) (lf 927836092177694764) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356244511) (lf 7600923336363444011038) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056347) (lf 1135023662652391508) (lf 2056347) (lf 2056347)) (node (lf 8389599329) (lf 8781713109969049321492) (lf 8389599329) (lf 8389599329))))) (node (node (node (node (lf 90119) (lf 3326217) (lf 792727003643379754) (lf 90119)) (node (lf 123708011454617) (lf 131954483052598) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819292319) (lf 954849990474891294) (lf 12819292319) (lf 12819292319)) (node (lf 778271) (lf 950352989393338382) (lf 778271) (lf 778271))) (node (node (lf 79791760605869320014209030) (lf 3244351) (lf 7674611236765148987428) (lf 79791760605869320014209030)) (node (lf 26941055131685) (lf 138554572562556) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614661) (lf 138546787581992) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911015) (lf 1098994319367241776) (lf 16040911015) (lf 16040911015))) (node (node (lf 10805715087) (lf 3260783) (lf 1062940778772791334) (lf 10805715087)) (node (lf 132504104607917) (lf 7822347307946563190800) (lf 132504104607917) (lf 132504104607917)) (node (lf 44535523156041) (lf 1080977172481032246) (lf 44535523156041) (lf 44535523156041)) (node (lf 1648378493627318350) (lf 8707610875103090622472) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 10330573011789929414664) (lf 89620399194136) (lf 1062947375842558002) (lf 10330573011789929414664)) (node (lf 31339772715033) (lf 1080973871932833816) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777863) (lf 1135012667536113728) (lf 1777863) (lf 1777863)) (node (lf 8121131113) (lf 801718803024461838) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 1597579) (lf 3473689) (lf 1044931881311469616) (lf 1597579)) (node (lf 10773348923200854310916) (lf 900827140743299136) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691323553) (lf 131952938418216) (lf 106115691323553) (lf 106115691323553)) (node (lf 106994141370981130044981282) (lf 1044951121959649300) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1400971) (lf 3539273) (lf 8707664933691781955620) (lf 1400971)) (node (lf 11879686309) (lf 1080950781651435536) (lf 11879686309) (lf 11879686309)) (node (lf 8560262138234951729288) (lf 7527136367765052981292) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108541542600) (lf 127550328823868) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114910844559497) (lf 3187075) (lf 828755793951522858) (lf 114910844559497)) (node (lf 133602945163411) (lf 6862900447727854010392) (lf 133602945163411) (lf 133602945163411)) (node (lf 132505178595529) (lf 8265006138411358617658) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107241) (lf 828737102253850632) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7969822190145161576596) (lf 107212987891742) (lf 1062953972912341052) (lf 7969822190145161576596)) (node (lf 33539064487979) (lf 131951596863512) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120967257) (lf 1135017065582624840) (lf 8120967257) (lf 8120967257)) (node (lf 16846250171) (lf 1044923084413141012) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1351813) (lf 3211559) (lf 1062950677867495480) (lf 1351813)) (node (lf 26940786663461) (lf 927851485340483656) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681079912863791333380) (lf 900825483422728232) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 950356289404665892) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1417349) (lf 3408215) (lf 8560145024297365651492) (lf 1417349)) (node (lf 11476983951) (lf 1080958478232944656) (lf 11476983951) (lf 11476983951)) (node (lf 12249124504285802504266) (lf 9298077842039919706156) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 15772246187) (lf 6789068426640514777096) (lf 15772246187) (lf 15772246187))) (node (node (lf 10182981044251920580612) (lf 878304191582781456) (lf 8707746001783609655338) (lf 10182981044251920580612)) (node (lf 134152767963284) (lf 6715389545532692463640) (lf 134152767963284) (lf 134152767963284)) (node (lf 8265082710607389065360) (lf 9298113878533520130106) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1990771) (lf 7674728314962298044424) (lf 1990771) (lf 1990771))) (node (node (lf 1319067) (lf 16107462696) (lf 1099008059235991612) (lf 1319067)) (node (lf 9224227823600260169882) (lf 1080958479172468766) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 679963) (lf 9298113889528636407886) (lf 679963) (lf 679963)) (node (lf 139105000063196) (lf 792714902304587796) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 10134610055) (lf 3162419) (lf 1099005863165591656) (lf 10134610055)) (node (lf 31339370061833) (lf 1008919579315667022) (lf 31339370061833) (lf 31339370061833)) (node (lf 13490512007) (lf 1008918473160097832) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 950360687853895722) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671480967) (lf 3342691) (lf 7231889380094826070054) (lf 10671480967)) (node (lf 26941055115281) (lf 7379562399781945344016) (lf 26941055115281) (lf 26941055115281)) (node (lf 61028331806735) (lf 7084387493895012302902) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057823949) (lf 1098966279136378888) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 2080579607) (lf 79172890812432) (lf 855780690384879664) (lf 2080579607)) (node (lf 135802102669479) (lf 9297978751853001097240) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632852) (lf 1080976073640476736) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980549875) (lf 792721504877281294) (lf 16980549875) (lf 16980549875))) (node (node (lf 855771900802154638) (lf 1008900880973791267) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1432179870104240158) (lf 864777997927317534) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 8389402717) (lf 138554572243064) (lf 8389402717) (lf 8389402717)) (node (lf 3162371) (lf 801730904363253796) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408145) (lf 855777398426681386) (lf 77978150488493595035746308)) (node (lf 319523) (lf 878307492936286266) (lf 319523) (lf 319523)) (node (lf 35738356260913) (lf 9298167906335885885470) (lf 35738356260913) (lf 35738356260913)) (node (lf 123709622460577) (lf 116008006680590) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 110511187435657) (lf 3506497) (lf 6789194542823244169252) (lf 110511187435657)) (node (lf 59926403964965) (lf 6346364587667236257808) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595147913) (lf 7527091331768779194412) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 950373882530496562) (lf 1908841) (lf 1908841))) (node (node (lf 97316511015049) (lf 3391859) (lf 8560226090190170095654) (lf 97316511015049)) (node (lf 63225878470707) (lf 9298086833846011674640) (lf 63225878470707) (lf 63225878470707)) (node (lf 44535523123217) (lf 954863184614424630) (lf 44535523123217) (lf 44535523123217)) (node (lf 201218077802574) (lf 7231889363602151653384) (lf 201218077802574) (lf 201218077802574))) (node (node (lf 84122774184073) (lf 878296495940796446) (lf 855785088431390776) (lf 84122774184073)) (node (lf 66524816023593) (lf 1080976070956122136) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023635) (lf 918844283200045128) (lf 2023635) (lf 2023635)) (node (lf 8121032761) (lf 936826793187835918) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1089541) (lf 3408159) (lf 828760198708920370) (lf 1089541)) (node (lf 1026915284114751620) (lf 927848738507571264) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115624272032) (lf 900819985864507432) (lf 106115624272032) (lf 106115624272032)) (node (lf 1876163) (lf 116009886548010) (lf 1876163) (lf 1876163))) (node (node (lf 13624270987) (lf 3359055) (lf 7674674287159932289060) (lf 13624270987)) (node (lf 1062946280693907620) (lf 837748699420753936) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5302231115) (lf 1080969475228434476) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 129749620613180) (lf 7449976939) (lf 7449976939))) (node (node (lf 3422724115) (lf 3383707) (lf 9002839863767970807850) (lf 3422724115)) (node (lf 16443187379) (lf 9297870665461944008728) (lf 16443187379) (lf 16443187379)) (node (lf 132505178595473) (lf 7527172404258653405242) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192074417) (lf 8560117987306438590472) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1269787) (lf 100066497314856) (lf 1044942872669356092) (lf 1269787)) (node (lf 105015911276715) (lf 864777994169024542) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901657) (lf 927853681478058060) (lf 8120901657) (lf 8120901657)) (node (lf 8389566573) (lf 738671706776043540) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 13221798021) (lf 3326247) (lf 107762877497404) (lf 13221798021)) (node (lf 31339370061863) (lf 1008916280780783688) (lf 31339370061863) (lf 31339370061863)) (node (lf 125907840344261) (lf 1008911876090232872) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 950373881590972452) (lf 7047258181) (lf 7047258181))) (node (node (lf 1171471) (lf 3359067) (lf 8707745998485074772004) (lf 1171471)) (node (lf 16040419471) (lf 8264961079325340647440) (lf 16040419471) (lf 16040419471)) (node (lf 13758980293) (lf 927836089292013612) (lf 13758980293) (lf 13758980293)) (node (lf 13429788191944845590604) (lf 747685508200841224) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10268876947) (lf 900827137522073616) (lf 8707908131370195288106) (lf 10268876947)) (node (lf 34638441930791) (lf 7527046284777389129752) (lf 34638441930791) (lf 34638441930791)) (node (lf 8855446076609772716176) (lf 131953878564922) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16846332147) (lf 8560226073697495678984) (lf 16846332147) (lf 16846332147))) (node (node (lf 1810581) (lf 819749701120606252) (lf 8707908145663846449220) (lf 1810581)) (node (lf 68723839311917) (lf 1080963976730689566) (lf 68723839311917) (lf 68723839311917)) (node (lf 1810635) (lf 131955220742222) (lf 1810635) (lf 1810635)) (node (lf 16846348479) (lf 855765297222090772) (lf 16846348479) (lf 16846348479)))) (node (node (node (lf 13356032135) (lf 3309875) (lf 6567788577942053109796) (lf 13356032135)) (node (lf 10994520700901422022666) (lf 1135020368882270286) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1646665) (lf 1008919572671741992) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 950373881993625642) (lf 16443547813) (lf 16443547813))) (node (node (lf 7600770206283894702214) (lf 3260777) (lf 7674638259462424887334) (lf 7600770206283894702214)) (node (lf 1369129474381414440) (lf 8265006115321614434320) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 100949364644900102929465358) (lf 9297996782744185028662) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057627309) (lf 6789140484234552836104) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10671562903) (lf 1135014318145765392) (lf 1062946276330930224) (lf 10671562903)) (node (lf 100617327796375) (lf 1080966175351324696) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834406084) (lf 8265069192104676802624) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443547861) (lf 855771899660582926) (lf 16443547861) (lf 16443547861))) (node (node (lf 12953329823) (lf 131952939393068) (lf 12953329823) (lf 12953329823)) (node (lf 12953575611) (lf 900806794946347038) (lf 12953575611) (lf 12953575611)) (node (lf 15101305045) (lf 950352988990685192) (lf 15101305045) (lf 15101305045)) (node (lf 3252619) (lf 882795697656070180) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 1062942981286101034) (lf 1335429)) (node (lf 1368227) (lf 1008908582051905594) (lf 1368227) (lf 1368227)) (node (lf 4362592305) (lf 819749693805658152) (lf 4362592305) (lf 4362592305)) (node (lf 123709823778976) (lf 1098994317085540366) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 900803497552822404) (lf 3227973) (lf 7674638258362913259556) (lf 900803497552822404)) (node (lf 59927477755949) (lf 8264825971336519286800) (lf 59927477755949) (lf 59927477755949)) (node (lf 128106595131529) (lf 819749698234925100) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282128667113555558440) (lf 116010825252920) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10805715081) (lf 3277173) (lf 792726996932493354) (lf 10805715081)) (node (lf 11289920815357025861650) (lf 9298113855443775946768) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53331750395921) (lf 9298167919530025418806) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194343) (lf 6789194527430081380360) (lf 16175194343) (lf 16175194343))) (node (node (lf 88520954912905) (lf 900827138461597726) (lf 1071957873766400056) (lf 88520954912905)) (node (lf 11511308765289750265880) (lf 9298086838244058185752) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 2023575) (lf 927851482454802504) (lf 2023575) (lf 2023575)) (node (lf 2072827) (lf 1098956382189092878) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2483200005) (lf 3522847) (lf 1044932980823097394) (lf 2483200005)) (node (lf 10847144904496058220550) (lf 1008913531800387648) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 565315) (lf 100063611633704) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 14161281084) (lf 1892547) (lf 1892547))) (node (node (lf 11611021451) (lf 3539279) (lf 9002839860469435924516) (lf 11611021451)) (node (lf 16040468651) (lf 1008885487810969616) (lf 16040468651) (lf 16040468651)) (node (lf 15772262603) (lf 7822320301741961707564) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 1098994321514725456) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013723795) (lf 711647910458277904) (lf 1044928579018129450) (lf 12013723795)) (node (lf 12416491669) (lf 864774695634141208) (lf 12416491669) (lf 12416491669)) (node (lf 132506252353741) (lf 7600977394952135344186) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057660081) (lf 855758700152324104) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269899) (lf 107215269134376) (lf 1044949469739221052) (lf 1269899)) (node (lf 138001528610987) (lf 1134993975837786142) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101272265) (lf 9298113888429124780108) (lf 15101272265) (lf 15101272265)) (node (lf 8389369917) (lf 747678906030800916) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 4764803079) (lf 3260715) (lf 130852622024764) (lf 4764803079)) (node (lf 57728185999399) (lf 954875282128011340) (lf 57728185999399) (lf 57728185999399)) (node (lf 7822338331541218279556) (lf 918844280247222312) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 950360687585460262) (lf 7315693605) (lf 7315693605))) (node (node (lf 113809185431691) (lf 3375457) (lf 9003056033251550101540) (lf 113809185431691)) (node (lf 16040583311) (lf 7084387473004291375120) (lf 16040583311) (lf 16040583311)) (node (lf 15906513101) (lf 954857687056285740) (lf 15906513101) (lf 15906513101)) (node (lf 13429788191944442740780) (lf 828750301493657608) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 1253525) (lf 954870333050617872) (lf 7010564485504485965872) (lf 1253525)) (node (lf 93696104730989123407855638) (lf 1080958478769815576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728707) (lf 7600959383852160712768) (lf 1728707) (lf 1728707)) (node (lf 16846315699) (lf 8707908112678497615880) (lf 16846315699) (lf 16846315699))) (node (node (lf 10551960982613777399830) (lf 864785697394393132) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1423205656064114732) (lf 837756400163045406) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 2056403) (lf 1008922872817385556) (lf 2056403) (lf 2056403)) (node (lf 16779231422) (lf 1062930883168141332) (lf 16779231422) (lf 16779231422)))) (node (node (node (lf 22541666230281) (lf 3506487) (lf 8560036937906308562980) (lf 22541666230281)) (node (lf 10994736881380117200906) (lf 1135023667417153620) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 44535120437257) (lf 131955623100456) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274567) (lf 1098994318964588586) (lf 7047274567) (lf 7047274567))) (node (node (lf 44533509398543) (lf 3195245) (lf 7674647266661679644710) (lf 44533509398543)) (node (lf 11215908654132547092496) (lf 7822320286348798918672) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 131405666967695) (lf 1080969475899523126) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127393965) (lf 8560027915313891016712) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12282159251) (lf 878307490654584856) (lf 8707718983484380266544) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 7527136356769936703512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729171) (lf 1080980471687053376) (lf 729171) (lf 729171)) (node (lf 2023667) (lf 1098966279539032078) (lf 2023667) (lf 2023667))) (node (node (lf 123708011454623) (lf 1135001675037114412) (lf 123708011454623) (lf 123708011454623)) (node (lf 1581247) (lf 1080976071358775326) (lf 1581247) (lf 1581247)) (node (lf 14832804045) (lf 116007604027400) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 765703206855852070) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3227913) (lf 1044926383753330726) (lf 90117)) (node (lf 15100813457) (lf 878307492667850806) (lf 15100813457) (lf 15100813457)) (node (lf 1564859) (lf 9298086841542593069086) (lf 1564859) (lf 1564859)) (node (lf 2072797) (lf 1062965519663857672) (lf 2072797) (lf 2072797))) (node (node (lf 79791760533807327459983364) (lf 3277117) (lf 765702100633337892) (lf 79791760533807327459983364)) (node (lf 15772115115) (lf 1135030264486920288) (lf 15772115115) (lf 15772115115)) (node (lf 99135164195684672269221896) (lf 1135030259721961512) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 950367285326413872) (lf 16577798375) (lf 16577798375))) (node (node (lf 10035389090457605750792) (lf 3162479) (lf 882796790993616934) (lf 10035389090457605750792)) (node (lf 16174817457) (lf 1080976070419251216) (lf 16174817457) (lf 16174817457)) (node (lf 1071971074416623758) (lf 1080976072969388086) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 9298226494919463764140) (lf 747672308961034248) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1253401) (lf 1008913529116033048) (lf 8707908134668730171440) (lf 1253401)) (node (lf 35737953558569) (lf 864774699392434200) (lf 35737953558569) (lf 35737953558569)) (node (lf 581655) (lf 9298167925027583557696) (lf 581655) (lf 581655)) (node (lf 8121147497) (lf 765690006005432334) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 1597575) (lf 3375385) (lf 855780696961564720) (lf 1597575)) (node (lf 10773348923201055662114) (lf 107214866939962) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 11806208975238779568176) (lf 927836086473162792) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876647) (lf 950357387842568212) (lf 876647) (lf 876647))) (node (node (lf 5033517067) (lf 3408201) (lf 7010564478907416199204) (lf 5033517067)) (node (lf 11611234469) (lf 6715326490739862650896) (lf 11611234469) (lf 11611234469)) (node (lf 8560262142083443769540) (lf 837764096744439852) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080992019110461640) (lf 1098994319904112696) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14027202705) (lf 3473785) (lf 9002803834970951778346) (lf 14027202705)) (node (lf 16308986035) (lf 1135039057157390352) (lf 16308986035) (lf 16308986035)) (node (lf 132505178595533) (lf 7527136375461634375738) (lf 132505178595533) (lf 132505178595533)) (node (lf 16040911055) (lf 801715504489578504) (lf 16040911055) (lf 16040911055))) (node (node (lf 119309428007049) (lf 1008913529518686238) (lf 882809985133166652) (lf 119309428007049)) (node (lf 1531963) (lf 1080987066072563736) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 9298167929425630068808) (lf 8120901717) (lf 8120901717)) (node (lf 2056427) (lf 765699907515662356) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074084997) (lf 3309861) (lf 882806692772347960) (lf 11074084997)) (node (lf 15503515783) (lf 1135012670153392192) (lf 15503515783) (lf 15503515783)) (node (lf 1613893) (lf 131953878057000) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 129756533358700) (lf 1990851) (lf 1990851))) (node (node (lf 1417361) (lf 3473749) (lf 1062939679261163556) (lf 1417361)) (node (lf 16040583345) (lf 7379472327789397770256) (lf 16040583345) (lf 16040583345)) (node (lf 59928820162629) (lf 7600977387255553949740) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 6789041405042750504968) (lf 16040943819) (lf 16040943819))) (node (node (lf 46730922074117) (lf 819734301515366416) (lf 8707718980185845383210) (lf 46730922074117)) (node (lf 134152768077988) (lf 131951596208152) (lf 134152768077988) (lf 134152768077988)) (node (lf 132505178546321) (lf 927843785873408058) (lf 132505178546321) (lf 132505178546321)) (node (lf 1085498367919390896) (lf 1071931485487333384) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12550627475) (lf 116561319460904) (lf 1071984262045827132) (lf 12550627475)) (node (lf 1126004372998078618) (lf 7600833264370896437278) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 761931) (lf 1135039061183922252) (lf 761931) (lf 761931)) (node (lf 1139548161054703836) (lf 765693304540315668) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 10134560903) (lf 3211569) (lf 1044949473497514064) (lf 10134560903)) (node (lf 31338833158153) (lf 112163273244748) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302198343) (lf 109959216431144) (lf 5302198343) (lf 5302198343)) (node (lf 16443580645) (lf 1098994318696153126) (lf 16443580645) (lf 16443580645))) (node (node (lf 10671480971) (lf 3539297) (lf 6789167522324991524902) (lf 10671480971)) (node (lf 1071961176328683662) (lf 1080966174814453776) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8707854109071898132676) (lf 131952939040812) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639725) (lf 1044923083607834632) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14295408773) (lf 131951059558416) (lf 8560118009296671146032) (lf 14295408773)) (node (lf 105015777091735) (lf 8264961083723387158552) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327135043605) (lf 7600977398250670227520) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724918087124272316500) (lf 8707529813608332689422) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 720663361889681550) (lf 927848737165393964) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 35738356211743) (lf 7822284265248361283614) (lf 35738356211743) (lf 35738356211743)) (node (lf 1126020867216195738) (lf 131956428701792) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 8389599297) (lf 747687708834709540) (lf 8389599297) (lf 8389599297))))) (node (node (node (node (lf 155655) (lf 3162383) (lf 801734202898137130) (lf 155655)) (node (lf 123708011454609) (lf 107214598504502) (lf 123708011454609) (lf 123708011454609)) (node (lf 1564831) (lf 9298113863140357341214) (lf 1564831) (lf 1564831)) (node (lf 1843297) (lf 950356287928270862) (lf 1843297) (lf 1843297))) (node (node (lf 79791760605869320014209028) (lf 3277119) (lf 8560054952304818077732) (lf 79791760605869320014209028)) (node (lf 33538393350187) (lf 138554572824700) (lf 33538393350187) (lf 33538393350187)) (node (lf 128106595147973) (lf 6863008545114027376684) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 950360688390766642) (lf 16577781927) (lf 16577781927))) (node (node (lf 11879456911) (lf 3285391) (lf 1071947978161750054) (lf 11879456911)) (node (lf 132504104607889) (lf 8265069165716397735952) (lf 132504104607889) (lf 132504104607889)) (node (lf 53331750412365) (lf 927841586850152502) (lf 53331750412365) (lf 53331750412365)) (node (lf 201218077835366) (lf 6494019600652427411464) (lf 201218077835366) (lf 201218077835366))) (node (node (lf 10330573028832560988180) (lf 107212585238552) (lf 8560145031993947045938) (lf 10330573028832560988180)) (node (lf 66524279136297) (lf 900803496411463704) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023641) (lf 7822338331533634011208) (lf 2023641) (lf 2023641)) (node (lf 8121131065) (lf 828740400788733966) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 1335443) (lf 3490073) (lf 1062946279820984368) (lf 1335443)) (node (lf 11611185285) (lf 918839888039215168) (lf 11611185285) (lf 11611185285)) (node (lf 106115288670369) (lf 94566053412904) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892581) (lf 1062965520469164052) (lf 1892581) (lf 1892581))) (node (node (lf 1663115) (lf 3375437) (lf 828752495416639524) (lf 1663115)) (node (lf 130304007577765) (lf 711647914015047696) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443769480) (lf 7600923344060025405484) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 131957033582792) (lf 127557509644348) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 114910844690577) (lf 3219847) (lf 7674674290458467172394) (lf 114910844690577)) (node (lf 8929061901273685835922) (lf 7084261376612771282968) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858284177) (lf 1080969476167958586) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192107217) (lf 7010591485112017682440) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7969822186296669536392) (lf 1135014319085289502) (lf 1071961172301299772) (lf 7969822186296669536392)) (node (lf 33539064422427) (lf 1135039057694261272) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510288921) (lf 7822347340931912024140) (lf 6510288921) (lf 6510288921)) (node (lf 2072701) (lf 1062937482922655764) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1613957) (lf 3227943) (lf 1071957877122252856) (lf 1613957)) (node (lf 31338833174565) (lf 927851487487967304) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115941660810297348) (lf 918839882200645672) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 90165524004900) (lf 1876069) (lf 1876069))) (node (node (lf 1679493) (lf 3424599) (lf 8707718976887310499876) (lf 1679493)) (node (lf 16040419495) (lf 774698308798349328) (lf 16040419495) (lf 16040419495)) (node (lf 12249124504285802504260) (lf 7822347323339725979692) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 9224444023324234301610) (lf 666607515668217864) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1243039678052057092) (lf 864780748316999696) (lf 8781532978078582079530) (lf 1243039678052057092)) (node (lf 1499191) (lf 6862963498122637312024) (lf 1499191) (lf 1499191)) (node (lf 8855378520966094717072) (lf 1080987068354265146) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7852679219) (lf 8560172030501967134728) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269909) (lf 16107724840) (lf 8560172060188781084734) (lf 1269909)) (node (lf 35738222026797) (lf 774706005379743774) (lf 35738222026797) (lf 35738222026797)) (node (lf 614427) (lf 1080987069696442446) (lf 614427) (lf 614427)) (node (lf 1139548161054703836) (lf 7231916391796985692180) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11208351879) (lf 3195187) (lf 1099008062188847212) (lf 11208351879)) (node (lf 57728186064937) (lf 131955221356622) (lf 57728186064937) (lf 57728186064937)) (node (lf 15503843527) (lf 131955086164008) (lf 15503843527) (lf 15503843527)) (node (lf 15906676933) (lf 116009885728810) (lf 15906676933) (lf 15906676933))) (node (node (lf 113810124955783) (lf 3178857) (lf 8560054953404329705510) (lf 113810124955783)) (node (lf 35737416605713) (lf 7527136352371890192400) (lf 35737416605713) (lf 35737416605713)) (node (lf 61028197523471) (lf 8264979114614571089974) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057823917) (lf 6125057697579801018376) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3691192343) (lf 107212048367632) (lf 882802288551755824) (lf 3691192343)) (node (lf 105015642841255) (lf 7084387477402337886232) (lf 105015642841255) (lf 105015642841255)) (node (lf 134704738771141) (lf 918839885153534016) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662549) (lf 801728704132038670) (lf 16443662549) (lf 16443662549))) (node (node (lf 855771350710796430) (lf 1008900885470511148) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115691405495) (lf 9298023791147809767454) (lf 106115691405495) (lf 106115691405495)) (node (lf 6241820749) (lf 950340894362599432) (lf 6241820749) (lf 6241820749)) (node (lf 3187075) (lf 828752502127525924) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 3440913) (lf 882798996190953514) (lf 1106053)) (node (lf 352291) (lf 900822190994817082) (lf 352291) (lf 352291)) (node (lf 4362592317) (lf 131951999516702) (lf 4362592317) (lf 4362592317)) (node (lf 123709823844560) (lf 950367283044712462) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 684626317392527492) (lf 3547567) (lf 792723698397610020) (lf 684626317392527492)) (node (lf 59927477723179) (lf 6862873421732043227152) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107132035269) (lf 7822239236948668891180) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500509225) (lf 1044951123972915250) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 114908697059465) (lf 3178869) (lf 8707908129171172032550) (lf 114908697059465)) (node (lf 11289668611578869858322) (lf 8265096187314162008080) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53331750412305) (lf 9298113876334496874550) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194347) (lf 7674611221371986198536) (lf 16175194347) (lf 16175194347))) (node (node (lf 88520954929289) (lf 878304192522305566) (lf 936849882932019256) (lf 88520954929289)) (node (lf 66524816023577) (lf 918817894920978456) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728663) (lf 9298077857433082495048) (lf 1728663) (lf 1728663)) (node (lf 113643491687329514818043960) (lf 1044913185855340558) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1409359877) (lf 3440927) (lf 97867272781874) (lf 1409359877)) (node (lf 1368103) (lf 954868685058244672) (lf 1368103) (lf 1368103)) (node (lf 106115624206496) (lf 954863182198259752) (lf 106115624206496) (lf 106115624206496)) (node (lf 1876131) (lf 116010289201200) (lf 1876131) (lf 1876131))) (node (node (lf 11476885643) (lf 3408207) (lf 8560118002699601379364) (lf 11476885643)) (node (lf 11879669927) (lf 864770297587630096) (lf 11879669927) (lf 11879669927)) (node (lf 7181295691) (lf 864785694508711980) (lf 7181295691) (lf 7181295691)) (node (lf 7315742763) (lf 134154579509308) (lf 7315742763) (lf 7315742763))) (node (node (lf 10134659219) (lf 89619861889040) (lf 855777391849996330) (lf 10134659219)) (node (lf 12013838485) (lf 774702701744554008) (lf 12013838485) (lf 12013838485)) (node (lf 123709085556937) (lf 1080973874214535226) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507191877809) (lf 8707691939896383438856) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3959676955) (lf 107214597963816) (lf 1062957271447273532) (lf 3959676955)) (node (lf 105015911276699) (lf 1008893184392364062) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272277) (lf 8265096220299510841420) (lf 15101272277) (lf 15101272277)) (node (lf 8389566525) (lf 8560027921910960783380) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1105927) (lf 3162411) (lf 114359947362364) (lf 1105927)) (node (lf 26940786663433) (lf 131954818703432) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111478853765) (lf 131954280759336) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 1062965521542905892) (lf 7047258149) (lf 7047258149))) (node (node (lf 43432789811215) (lf 3391835) (lf 8560226089090658467876) (lf 43432789811215)) (node (lf 12819161231) (lf 1080963975791165456) (lf 12819161231) (lf 12819161231)) (node (lf 15906480331) (lf 9298086849239174463532) (lf 15906480331) (lf 15906480331)) (node (lf 13429788191944845590572) (lf 765699906710355976) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1220755) (lf 927831143100301328) (lf 9003056036550084984874) (lf 1220755)) (node (lf 34638307680295) (lf 7600833261072361553944) (lf 34638307680295) (lf 34638307680295)) (node (lf 696403) (lf 1135039059975962682) (lf 696403) (lf 696403)) (node (lf 16443662515) (lf 8707800026287440527368) (lf 16443662515) (lf 16443662515))) (node (node (lf 120957017735316) (lf 878301994438541356) (lf 8781713136357328388164) (lf 120957017735316)) (node (lf 1423172670715281452) (lf 819742001653530654) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 2056413) (lf 1135039061318139982) (lf 2056413) (lf 2056413)) (node (lf 16846282943) (lf 882786895388966932) (lf 16846282943) (lf 16846282943)))) (node (node (node (lf 7305658333200028598407) (lf 3359031) (lf 6789149506826970382372) (lf 7305658333200028598407)) (node (lf 10994736881380184383522) (lf 1008922877850550356) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 57729259987013) (lf 131955220398120) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 1044951123436044330) (lf 15369543845) (lf 15369543845))) (node (node (lf 1187857) (lf 3309929) (lf 8560081975002093977638) (lf 1187857)) (node (lf 1369121227708629008) (lf 1080969473349386256) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 100949364644900102929432590) (lf 7379562420672666271798) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127590605) (lf 738665109706276872) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10268893319) (lf 878288798956634136) (lf 1071953475719888944) (lf 10268893319)) (node (lf 135801968418983) (lf 837753101628162072) (lf 135801968418983) (lf 135801968418983)) (node (lf 8117540287063797563540) (lf 1080977173152120896) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135041812513980628) (lf 882793497424855054) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 15100813471) (lf 131954482970668) (lf 15100813471) (lf 15100813471)) (node (lf 12953575607) (lf 9298059819944828796958) (lf 12953575607) (lf 12953575607)) (node (lf 15101305037) (lf 950356287525617672) (lf 15101305037) (lf 15101305037)) (node (lf 3293443) (lf 936838893184614436) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597573) (lf 3227925) (lf 1098971778305130538) (lf 1597573)) (node (lf 1400995) (lf 1008913531397734458) (lf 1400995) (lf 1400995)) (node (lf 35738222010417) (lf 837764092583575592) (lf 35738222010417) (lf 35738222010417)) (node (lf 123709555343520) (lf 116009215361044) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 900803498022609030) (lf 3260741) (lf 8560081973902582349860) (lf 900803498022609030)) (node (lf 59927477723173) (lf 1080947483116503056) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107668971721) (lf 9297978762848117375020) (lf 128107668971721) (lf 128107668971721)) (node (lf 13282196222757367775272) (lf 950367285863284792) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 11879456905) (lf 3309941) (lf 7231916403891613597738) (lf 11879456905)) (node (lf 12550856883) (lf 1080987065535692816) (lf 12550856883) (lf 12550856883)) (node (lf 53331750363153) (lf 131953610129462) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194319) (lf 792708305234821128) (lf 16175194319) (lf 16175194319))) (node (node (lf 101715094446217) (lf 918841536971112478) (lf 1098979471933276216) (lf 101715094446217)) (node (lf 12953526455) (lf 8265096191712208519192) (lf 12953526455) (lf 12953526455)) (node (lf 1108004269683425430) (lf 9298086864632337252424) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 16980599027) (lf 7674728318260832927758) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4630683653) (lf 3178789) (lf 1062947379332612146) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 131954281570368) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 581699) (lf 1135007169977434152) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 104464342736958) (lf 1892515) (lf 1892515))) (node (node (lf 1417355) (lf 3244369) (lf 855774093315112996) (lf 1417355)) (node (lf 12819243175) (lf 131951059337232) (lf 12819243175) (lf 12819243175)) (node (lf 15772278987) (lf 8265042159511796252716) (lf 15772278987) (lf 15772278987)) (node (lf 16846266603) (lf 1062977069569114216) (lf 16846266603) (lf 16846266603))) (node (node (lf 12013756563) (lf 878288798419763216) (lf 1062942977796046890) (lf 12013756563)) (node (lf 16443187365) (lf 900803493189976088) (lf 16443187365) (lf 16443187365)) (node (lf 123709085556881) (lf 7822338323837052616762) (lf 123709085556881) (lf 123709085556881)) (node (lf 132506789224625) (lf 882780298319200264) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1532059) (lf 109962102112296) (lf 1062963868517138492) (lf 1532059)) (node (lf 102816351084699) (lf 6715389548831227346974) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272217) (lf 1080987069562224716) (lf 15101272217) (lf 15101272217)) (node (lf 68727329366077) (lf 7231871355800711905300) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2617368583) (lf 3309867) (lf 134151156957244) (lf 2617368583)) (node (lf 57727112241161) (lf 954875284275494988) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412634141899923931268) (lf 927851479636181032) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 116009617293350) (lf 7852564549) (lf 7852564549))) (node (node (lf 87420906365063) (lf 3408225) (lf 8781713118765142343716) (lf 87420906365063)) (node (lf 1071961176731369638) (lf 7379535378184181071888) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 130306960629957) (lf 9298113870836938735660) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091627) (lf 87970057519112) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14295441557) (lf 1008895936393117712) (lf 8560090987698906873904) (lf 14295441557)) (node (lf 93696104730989123407757334) (lf 774702706844860440) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990867) (lf 8265042170506912530496) (lf 1990867) (lf 1990867)) (node (lf 9224480056519836713138) (lf 9003056017858387312648) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960982613777399822) (lf 878307491996762156) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1423205656265465900) (lf 9297996769550045495326) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1728667) (lf 9298167936022699835476) (lf 1728667) (lf 1728667)) (node (lf 16779165886) (lf 8707745989688981749780) (lf 16779165886) (lf 16779165886)))) (node (node (node (lf 40133852274697) (lf 3227961) (lf 8707610890496253411364) (lf 40133852274697)) (node (lf 12550774955) (lf 131956429054048) (lf 12550774955) (lf 12550774955)) (node (lf 48933166948361) (lf 116556286296104) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274535) (lf 950357389721616432) (lf 7047274535) (lf 7047274535))) (node (node (lf 44533509398537) (lf 3244397) (lf 8560090982201348735014) (lf 44533509398537)) (node (lf 12953460909) (lf 1080973871395962896) (lf 12953460909) (lf 12953460909)) (node (lf 131405532717199) (lf 864791192066850870) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298240007368016167116) (lf 8707601867903835865096) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10671546503) (lf 900827138058944536) (lf 7674728336952530599984) (lf 10671546503)) (node (lf 9076653869361651925142) (lf 7600923333064909127704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 729159) (lf 954868682172563520) (lf 729159) (lf 729159)) (node (lf 16577880247) (lf 6272631653468280750094) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805780625) (lf 1135014320024813612) (lf 10805780625) (lf 10805780625)) (node (lf 12953575583) (lf 918821193455861790) (lf 12953575583) (lf 12953575583)) (node (lf 16980353237) (lf 950367282642059272) (lf 16980353237) (lf 16980353237)) (node (lf 3547567) (lf 792724804620124198) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3260681) (lf 1062940782262845478) (lf 155653)) (node (lf 15101075617) (lf 1008913531129298998) (lf 15101075617) (lf 15101075617)) (node (lf 12819325087) (lf 8265096195010743402526) (lf 12819325087) (lf 12819325087)) (node (lf 794719) (lf 1098994316682887176) (lf 794719) (lf 794719))) (node (node (lf 79791760605864921497911300) (lf 3162431) (lf 7010528450110397169700) (lf 79791760605864921497911300)) (node (lf 8633913990596238000266) (lf 16107462776) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135754527527676485877768) (lf 16107110440) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 950373882396278832) (lf 15638257863) (lf 15638257863))) (node (node (lf 1225023082331250696) (lf 3211631) (lf 936839987327369254) (lf 1225023082331250696)) (node (lf 16174686353) (lf 918813496874467344) (lf 16174686353) (lf 16174686353)) (node (lf 1071970524325265550) (lf 9298077847537477845046) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 9298240007367613317292) (lf 7674593206973476683784) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 31337759285257) (lf 131952335323160) (lf 9003074054247129382960) (lf 31337759285257)) (node (lf 35737953558553) (lf 9298023787849274884120) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038938879508502) (lf 131954281218112) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121147449) (lf 6789194530728616263694) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 1204363) (lf 3408153) (lf 882802294725836848) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 1135014320964337722) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115691389105) (lf 954857684640038952) (lf 106115691389105) (lf 106115691389105)) (node (lf 942183) (lf 950360686377500692) (lf 942183) (lf 942183))) (node (node (lf 1171595) (lf 3424585) (lf 7674647265562168016932) (lf 1171595)) (node (lf 130303739125925) (lf 7084261372214724771856) (lf 130303739125925) (lf 130303739125925)) (node (lf 7969930299079227113608) (lf 9297996777246626889772) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 131957033582820) (lf 116011630624828) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 97317584773257) (lf 3506553) (lf 8560090984400371990570) (lf 97317584773257)) (node (lf 102816619585683) (lf 1134986279257047056) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912858316945) (lf 7600923351756606799930) (lf 114912858316945) (lf 114912858316945)) (node (lf 1958119) (lf 7674647250169005228040) (lf 1958119) (lf 1958119))) (node (node (lf 6789122479188201341064) (lf 131952335372318) (lf 936853181466918972) (lf 6789122479188201341064)) (node (lf 34638710399027) (lf 1008889887468552216) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973385241) (lf 131954818089032) (lf 5973385241) (lf 5973385241)) (node (lf 2056379) (lf 792721505279934484) (lf 2056379) (lf 2056379)))) (node (node (node (lf 13221568645) (lf 3326245) (lf 936849888300892216) (lf 13221568645)) (node (lf 127005875298439) (lf 1135014321366990912) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734412161093) (lf 102262634922024) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 134154579869812) (lf 1990819) (lf 1990819))) (node (node (lf 1679505) (lf 3539285) (lf 1071946878650122276) (lf 1679505)) (node (lf 16040468623) (lf 7822194185559232315408) (lf 16040468623) (lf 16040468623)) (node (lf 100344827939109294114947140) (lf 1080976072298299436) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 639585917903945736) (lf 16040943787) (lf 16040943787))) (node (node (lf 1243006692703223812) (lf 837759150552727568) (lf 7674728333653995716650) (lf 1243006692703223812)) (node (lf 134152768077972) (lf 83570937102360) (lf 134152768077972) (lf 134152768077972)) (node (lf 132506252353681) (lf 9298086856935755857978) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367650955440) (lf 1098953083654209544) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12550627467) (lf 123156241842216) (lf 1099005860212703292) (lf 12550627467)) (node (lf 1126004372998013082) (lf 7822194193255813709854) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 761883) (lf 1135019264605880396) (lf 761883) (lf 761883)) (node (lf 139105000128748) (lf 7231889370199221420052) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 11208302727) (lf 3244337) (lf 1062977066146562152) (lf 11208302727)) (node (lf 57728185999397) (lf 1135019269370642508) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893181639) (lf 1135017065582231592) (lf 13893181639) (lf 13893181639)) (node (lf 15638241477) (lf 950356289807319082) (lf 15638241477) (lf 15638241477))) (node (node (lf 113810124955787) (lf 3195235) (lf 765703200144965670) (lf 113810124955787)) (node (lf 1450033) (lf 837748703581650960) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 1135039059036438572) (lf 1695823) (lf 1695823)) (node (lf 130307900154029) (lf 1062937482117349384) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1745045) (lf 131954482741264) (lf 8707691961886615994416) (lf 1745045)) (node (lf 135802505339063) (lf 1080963976328036376) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632900) (lf 7822338327135587500096) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13724936101522781798484) (lf 738678309348737038) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 855771900802187414) (lf 954857689941966892) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 34638576148511) (lf 8265006123018195828766) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321749) (lf 1135039062526099552) (lf 6510321749) (lf 6510321749)) (node (lf 8389402689) (lf 765702107344224292) (lf 8389402689) (lf 8389402689))))) (node (node (node (node (lf 155659) (lf 3293455) (lf 828755800662409258) (lf 155659)) (node (lf 8265006124671624741008) (lf 1135014320695902262) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1581121) (lf 1080987066475216926) (lf 1581121) (lf 1581121)) (node (lf 6510321745) (lf 950357387439915022) (lf 6510321745) (lf 6510321745))) (node (node (lf 110510650499207) (lf 3350935) (lf 8707628904894762926116) (lf 110510650499207)) (node (lf 59926672416811) (lf 138549404860536) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107132035271) (lf 7084369473998944649260) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 116010422599730) (lf 15503777959) (lf 15503777959))) (node (node (lf 14026940559) (lf 3342703) (lf 1098969576328626214) (lf 14026940559)) (node (lf 1080969475564863632) (lf 1080977169930895376) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 44535523155985) (lf 9298086854736732602422) (lf 44535523155985) (lf 44535523155985)) (node (lf 1648378493627318350) (lf 6789167505832317108232) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 10330573028832560988168) (lf 1135014318682636312) (lf 8707718984583891894322) (lf 10330573028832560988168)) (node (lf 66524279136281) (lf 9298059816646293913624) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777815) (lf 8265060189303468556360) (lf 1777815) (lf 1777815)) (node (lf 66528306077753) (lf 855761998687207438) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1597587) (lf 3522841) (lf 1071953479075741744) (lf 1597587)) (node (lf 15369347237) (lf 918841539252813888) (lf 15369347237) (lf 15369347237)) (node (lf 869299194036617376) (lf 1135001672419213352) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1925349) (lf 1098994317488193556) (lf 1925349) (lf 1925349))) (node (node (lf 10403045515) (lf 3391821) (lf 7010591500505180471332) (lf 10403045515)) (node (lf 15906250925) (lf 9297870661063897497616) (lf 15906250925) (lf 15906250925)) (node (lf 8560262142083443753096) (lf 7822284272944942678060) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 131957033566408) (lf 129749620514876) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 7674638256168252850312) (lf 3391869) (lf 8560118005998136262698) (lf 7674638256168252850312)) (node (lf 12416606373) (lf 1080950782188306456) (lf 12416606373) (lf 12416606373)) (node (lf 132506252353743) (lf 864793391090106426) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107185) (lf 7231952413996934955016) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7969822190145161576584) (lf 94568939094056) (lf 1098982770468175932) (lf 7969822190145161576584)) (node (lf 67624059232299) (lf 1134990677303558168) (lf 67624059232299) (lf 67624059232299)) (node (lf 8120901705) (lf 8265069198701746569292) (lf 8120901705) (lf 8120901705)) (node (lf 8389615725) (lf 6272631656766815633428) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 11074183301) (lf 3260711) (lf 1098979474886524984) (lf 11074183301)) (node (lf 22542605918217) (lf 954873085252239432) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115943859833552900) (lf 927847081589604392) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 116009483075620) (lf 7315726437) (lf 7315726437))) (node (node (lf 1679533) (lf 3473751) (lf 7674728330355460833316) (lf 1679533)) (node (lf 12819193999) (lf 9297933711458680799248) (lf 12819193999) (lf 12819193999)) (node (lf 14027432139) (lf 8265069181109560524844) (lf 14027432139) (lf 14027432139)) (node (lf 1941613) (lf 7674512142180183867400) (lf 1941613) (lf 1941613))) (node (node (lf 1243039678253408260) (lf 864770297789153296) (lf 8560226092389193351210) (lf 1243039678253408260)) (node (lf 34638441930803) (lf 7084324427007554584600) (lf 34638441930803) (lf 34638441930803)) (node (lf 8855446076609906966672) (lf 1008908579166224442) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 111830139851395719213236274) (lf 8707745983091911983112) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1319061) (lf 10939727912) (lf 9003074061943710777406) (lf 1319061)) (node (lf 68723839311931) (lf 9297933719155262193694) (lf 68723839311931) (lf 68723839311931)) (node (lf 104576584825608356753915930) (lf 1008919574282502222) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104597410012) (lf 8707655917696434176020) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 13355835527) (lf 3227955) (lf 6272640672762163413028) (lf 13355835527)) (node (lf 57727649128457) (lf 113260637388878) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893165191) (lf 112158239719464) (lf 13893165191) (lf 13893165191)) (node (lf 15906676901) (lf 950363986388828202) (lf 15906676901) (lf 15906676901))) (node (node (lf 13892706439) (lf 3211625) (lf 6789194543922755797030) (lf 13892706439)) (node (lf 35737416572945) (lf 7600923328666862616592) (lf 35737416572945) (lf 35737416572945)) (node (lf 100949364644900102929465414) (lf 1080966177364590646) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091597) (lf 6272631650169745866760) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3691241495) (lf 1134996725959720976) (lf 936845484885508144) (lf 3691241495)) (node (lf 105015642841239) (lf 7379535382582227583000) (lf 105015642841239) (lf 105015642841239)) (node (lf 134705007206597) (lf 9298077853035035983936) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549861) (lf 828750301896310798) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805829785) (lf 1008900880973979692) (lf 10805829785) (lf 10805829785)) (node (lf 12953575611) (lf 8265042151815214858270) (lf 12953575611) (lf 12953575611)) (node (lf 8389369941) (lf 87970057707528) (lf 8389369941) (lf 8389369941)) (node (lf 3219847) (lf 90170691387428) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 3457297) (lf 936842191719497770) (lf 1138821)) (node (lf 417827) (lf 900827140340645946) (lf 417827) (lf 417827)) (node (lf 35738356228145) (lf 1135039058096914462) (lf 35738356228145) (lf 35738356228145)) (node (lf 1013430876934635680) (lf 1044951121556996110) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 7379382255801213173892) (lf 3178821) (lf 7010555471708161441828) (lf 7379382255801213173892)) (node (lf 33538393350181) (lf 7084234350616960499728) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912455598217) (lf 8264961094718503436332) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196222757368004680) (lf 1062965522482430002) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 97317584773263) (lf 3195253) (lf 6567833617236861780010) (lf 97317584773263)) (node (lf 11289920815357227327522) (lf 1080980468465827856) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 53331750395977) (lf 1080987068085829686) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194343) (lf 8560054936911655288840) (lf 16175194343) (lf 16175194343))) (node (node (lf 101715631349911) (lf 878307491057238046) (lf 1044936275599523896) (lf 101715631349911)) (node (lf 66524279021593) (lf 9298077831044803428376) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023623) (lf 8265069196502723313736) (lf 2023623) (lf 2023623)) (node (lf 2056315) (lf 1062927584633257998) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483101701) (lf 3473695) (lf 855781796473192498) (lf 2483101701)) (node (lf 10846928731713944436742) (lf 954870336271843392) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 869299194036617376) (lf 1008906378532012072) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1925351) (lf 116010423418930) (lf 1925351) (lf 1925351))) (node (node (lf 13624500363) (lf 3440975) (lf 8707691955289546227748) (lf 13624500363)) (node (lf 12819243179) (lf 927820693310341136) (lf 12819243179) (lf 12819243179)) (node (lf 5302214667) (lf 9298023798844391161900) (lf 5302214667) (lf 5302214667)) (node (lf 7449960491) (lf 1062965523690389572) (lf 7449960491) (lf 7449960491))) (node (node (lf 10403094675) (lf 734170311808974864) (lf 882798990016872490) (lf 10403094675)) (node (lf 16443138213) (lf 819738698689347608) (lf 16443138213) (lf 16443138213)) (node (lf 132505178579145) (lf 900822188109135930) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856721) (lf 8781478916191355863048) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1302683) (lf 102265520603176) (lf 1071964470836232252) (lf 1302683)) (node (lf 138001528610995) (lf 131951998861342) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564368585) (lf 1080980472492359756) (lf 14564368585) (lf 14564368585)) (node (lf 8389501021) (lf 8707601874500905631764) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 1006706695) (lf 3195179) (lf 127554087092284) (lf 1006706695)) (node (lf 57727649128487) (lf 109964249989192) (lf 57727649128487) (lf 57727649128487)) (node (lf 125908377247941) (lf 105561169854504) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 950352991003951142) (lf 7852630117) (lf 7852630117))) (node (node (lf 9961593089371192508422) (lf 3539291) (lf 8707800041680603316260) (lf 9961593089371192508422)) (node (lf 16040583335) (lf 819734305072136208) (lf 16040583335) (lf 16040583335)) (node (lf 14027432133) (lf 8265096202707324796972) (lf 14027432133) (lf 14027432133)) (node (lf 13429720636300764741676) (lf 792721504474628104) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14295408787) (lf 927848735286345744) (lf 9003074050948594499626) (lf 14295408787)) (node (lf 34638307581975) (lf 7822194189957278826520) (lf 34638307581975) (lf 34638307581975)) (node (lf 680003) (lf 1135009369001230394) (lf 680003) (lf 680003)) (node (lf 16846348531) (lf 8781587002582412951560) (lf 16846348531) (lf 16846348531))) (node (node (lf 1302559) (lf 837764099630121004) (lf 8707908152260916215888) (lf 1302559)) (node (lf 11658900736126696767532) (lf 9297978755151535980574) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1810587) (lf 1135020364117508174) (lf 1810587) (lf 1810587)) (node (lf 16577847487) (lf 936830091722719252) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 1122313) (lf 3408183) (lf 747687702123823140) (lf 1122313)) (node (lf 10994736873683535806474) (lf 131955624009812) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 40136939708425) (lf 113257751363624) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 1062965521945559082) (lf 1892455) (lf 1892455))) (node (node (lf 26939175854089) (lf 3342697) (lf 6789203551122010554406) (lf 26939175854089)) (node (lf 1369129474381414416) (lf 864770301345923088) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 131405666967755) (lf 7600923349557583544374) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104127590573) (lf 7231862342004387381256) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12282175639) (lf 89620398538776) (lf 1098975073886765104) (lf 12282175639)) (node (lf 135802505322663) (lf 9297996766251510611992) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406036) (lf 927847084408291392) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 936836692953399310) (lf 2023543) (lf 2023543))) (node (node (lf 106113677910169) (lf 94568939716652) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575607) (lf 7822338308443889827870) (lf 12953575607) (lf 12953575607)) (node (lf 16980386013) (lf 950357387037261832) (lf 16980386013) (lf 16980386013)) (node (lf 3318163) (lf 1044925284241702948) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 801737501433020464) (lf 1138823)) (node (lf 1466531) (lf 131953878917178) (lf 1466531) (lf 1466531)) (node (lf 4362575929) (lf 864785690750451752) (lf 4362575929) (lf 4362575929)) (node (lf 843877) (lf 950350790772703252) (lf 843877) (lf 843877))) (node (node (lf 900803498022609028) (lf 3293509) (lf 8707655926492527198244) (lf 900803498022609028)) (node (lf 11068532865974057410596) (lf 684626316250775568) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 119311039013001) (lf 7379535393577343860780) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282196222757233557544) (lf 950373882933149752) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 14026940553) (lf 3252619) (lf 7674638261661448142890) (lf 14026940553)) (node (lf 12282388627) (lf 1008885489422041104) (lf 12282388627) (lf 12282388627)) (node (lf 12396576851988690042896) (lf 1135039059707527222) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1974511) (lf 7674638242969750470664) (lf 1974511) (lf 1974511))) (node (node (lf 101715631349897) (lf 927848736225869854) (lf 8560172056890246201400) (lf 101715631349897)) (node (lf 12416639129) (lf 1080980469002698776) (lf 12416639129) (lf 12416639129)) (node (lf 1777753) (lf 1080980472223924296) (lf 1777753) (lf 1777753)) (node (lf 16980599019) (lf 8707745986390446866446) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630814725) (lf 3195173) (lf 1071954578587369522) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 131954483134528) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1614019) (lf 864793387331960872) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 116011631378500) (lf 1990891) (lf 1990891))) (node (node (lf 1679499) (lf 3375445) (lf 882795691481989156) (lf 1679499)) (node (lf 11879637135) (lf 79172890591248) (lf 11879637135) (lf 11879637135)) (node (lf 13893197963) (lf 1080973873275011116) (lf 13893197963) (lf 13893197963)) (node (lf 15906726091) (lf 1099005866588143720) (lf 15906726091) (lf 15906726091))) (node (node (lf 7748434236364146507923) (lf 89619861667856) (lf 1071950177185005610) (lf 7748434236364146507923)) (node (lf 16443187349) (lf 918817891967893528) (lf 16443187349) (lf 16443187349)) (node (lf 132505178579089) (lf 1080976073237823546) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085498367919587536) (lf 936823494652952584) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10671579283) (lf 109964249595944) (lf 1071971067906097212) (lf 10671579283)) (node (lf 138001260109995) (lf 7084324430306089467934) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564270233) (lf 1008918474770874444) (lf 14564270233) (lf 14564270233)) (node (lf 114852565098911132447113276) (lf 8707610881700160389140) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2617434119) (lf 3326251) (lf 1044939577892864062) (lf 2617434119)) (node (lf 31339370061861) (lf 1008918479804039244) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412670170696942895236) (lf 954873077803057192) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 950367284655325222) (lf 7852564517) (lf 7852564517))) (node (node (lf 113809185431687) (lf 3440993) (lf 9003074047650059616292) (lf 113809185431687)) (node (lf 1071953479747289230) (lf 7527109330774125920272) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 14832738501) (lf 1080987067414741036) (lf 14832738501) (lf 14832738501)) (node (lf 132507057873101) (lf 855771899257929736) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10268876933) (lf 1008885487811190800) (lf 8707664940288851722288) (lf 10268876933)) (node (lf 105015777091763) (lf 9297933715856727310360) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728659) (lf 1080973874617188416) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 9003074032256896827400) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777367054) (lf 900814494413422636) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1564735) (lf 7379562407478526738462) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 131955623395412) (lf 2056395) (lf 2056395)) (node (lf 16510730430) (lf 8781532965983954173972) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 40134926016521) (lf 3277113) (lf 6494019616045590200356) (lf 40134926016521)) (node (lf 11611234443) (lf 131956429316192) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 1135023662652096552) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 828759094029910064) (lf 7449927719) (lf 7449927719))) (node (node (lf 1225005488064806920) (lf 3260781) (lf 828753594928267302) (lf 1225005488064806920)) (node (lf 11879686289) (lf 900799098364952592) (lf 11879686289) (lf 11879686289)) (node (lf 1071971074416656582) (lf 9298023804341949300790) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9298240007368016167084) (lf 6494001586253917896712) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12282224791) (lf 927848735823216664) (lf 8707746005082144538672) (lf 12282224791)) (node (lf 9076626847213796245654) (lf 7822284261949826400280) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729111) (lf 9298113881832055013440) (lf 729111) (lf 729111)) (node (lf 2023655) (lf 738668408241160206) (lf 2023655) (lf 2023655))) (node (node (lf 12953329817) (lf 837769597188259894) (lf 12953329817) (lf 12953329817)) (node (lf 12819325111) (lf 9298077834343338311710) (lf 12819325111) (lf 12819325111)) (node (lf 1810645) (lf 936823494854443016) (lf 1810645) (lf 1810645)) (node (lf 3383707) (lf 801732003874881574) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548869) (lf 3293449) (lf 1098969579281874982) (lf 548869)) (node (lf 106113677861009) (lf 131953610481718) (lf 106113677861009) (lf 106113677861009)) (node (lf 1564855) (lf 1080980469405351966) (lf 1564855) (lf 1564855)) (node (lf 778319) (lf 950340894765252622) (lf 778319) (lf 778319))) (node (node (lf 79791760605869319544422404) (lf 3211583) (lf 7231889378995314442276) (lf 79791760605869319544422404)) (node (lf 1417261) (lf 16107724920) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485861384) (lf 138554572242984) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 1062965522348212272) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731956873) (lf 3244399) (lf 1044926379994873894) (lf 9731956873)) (node (lf 106114751766673) (lf 9298077826646756917264) (lf 106114751766673) (lf 106114751766673)) (node (lf 1712209) (lf 8265069186607118663734) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 8560036922513145774088) (lf 1957999) (lf 1957999))) (node (node (lf 10330428896601853558792) (lf 131954482806808) (lf 1044932977064640562) (lf 10330428896601853558792)) (node (lf 66524816023607) (lf 7822320290746845429784) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777875) (lf 1135039060378615872) (lf 1777875) (lf 1777875)) (node (lf 66528440295481) (lf 792711603769704462) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1335435) (lf 3424537) (lf 936845490254381104) (lf 1335435)) (node (lf 10773348921001831055364) (lf 900825489529700416) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 106115691389089) (lf 1008900880973791272) (lf 106115691389089) (lf 106115691389089)) (node (lf 942187) (lf 116008409333780) (lf 942187) (lf 942187))) (node (node (lf 1269899) (lf 3457353) (lf 8560090981101837107236) (lf 1269899)) (node (lf 15906218155) (lf 7822131135164449013776) (lf 15906218155) (lf 15906218155)) (node (lf 8560226109437932765320) (lf 7379562415175108132908) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1080992019110461640) (lf 116012436029500) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 114909770817673) (lf 3539321) (lf 8707664936990316838954) (lf 114909770817673)) (node (lf 133603213631667) (lf 6346391613663047041048) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085573321) (lf 7822284280641524072506) (lf 123709085573321) (lf 123709085573321)) (node (lf 1958095) (lf 8560090965708674318344) (lf 1958095) (lf 1958095))) (node (node (lf 7969714099905612644488) (lf 131954482855966) (lf 1044939574134423612) (lf 7969714099905612644488)) (node (lf 34638710399019) (lf 9298167903037351002136) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510288969) (lf 1135039060915486792) (lf 6510288969) (lf 6510288969)) (node (lf 16846315707) (lf 87970862825492) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1220741) (lf 3162407) (lf 1044936279357980728) (lf 1220741)) (node (lf 1035927981061849222) (lf 918844288233209928) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115943860034904130) (lf 1135009369000722472) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1597603) (lf 950352990869733412) (lf 1597603) (lf 1597603))) (node (node (lf 13758734481) (lf 3359063) (lf 1098968476816998436) (lf 13758734481)) (node (lf 12819194023) (lf 8264916043329066860560) (lf 12819194023) (lf 12819194023)) (node (lf 12249052440094493458500) (lf 918828890037256236) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16846250155) (lf 7674485120582419595272) (lf 16846250155) (lf 16846250155))) (node (node (lf 10182981044251920580612) (lf 837748700024881168) (lf 8560172049193664806954) (lf 10182981044251920580612)) (node (lf 134152365310100) (lf 1134990677302902808) (lf 134152365310100) (lf 134152365310100)) (node (lf 8855446076609906966728) (lf 954865383637680186) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085497268139327664) (lf 7674701293364533772296) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10805797013) (lf 123158389325864) (lf 1071986461069115452) (lf 10805797013)) (node (lf 1126002723126591642) (lf 8264916051025648255006) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 680011) (lf 954876378753957966) (lf 680011) (lf 680011)) (node (lf 139105000128732) (lf 8707628896098669903892) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 13355786375) (lf 3326257) (lf 1071984265401319528) (lf 13355786375)) (node (lf 57727112224777) (lf 954876383787122766) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503794375) (lf 927853678659469352) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 950357389318963242) (lf 15638241445) (lf 15638241445))) (node (node (lf 13892706443) (lf 3228003) (lf 7010528451209908797478) (lf 13892706443)) (node (lf 35737416605737) (lf 9297996761853464100880) (lf 35737416605737) (lf 35737416605737)) (node (lf 44535523139655) (lf 1135001672419835948) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104396091621) (lf 1071944681372106760) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1237015) (lf 89619862323216) (lf 8781478938181588418608) (lf 1237015)) (node (lf 101717107859607) (lf 819738703118647320) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762089264516544363790356) (lf 8265060184905422045248) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13724936103172250566740) (lf 765699907113009166) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 855771900802187406) (lf 954870334929666092) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1432179870104240182) (lf 1080969474288910366) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 6510321741) (lf 1135030259722158176) (lf 6510321741) (lf 6510321741)) (node (lf 8120967233) (lf 792723705108496420) (lf 8120967233) (lf 8120967233))))) (node (node (node (node (lf 548883) (lf 3375377) (lf 93469226270762) (lf 548883)) (node (lf 303139) (lf 864793393975787578) (lf 303139) (lf 303139)) (node (lf 35738356260921) (lf 1008893186003435550) (lf 35738356260921) (lf 35738356260921)) (node (lf 12986944728738600517712) (lf 950360685974847502) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110511187370119) (lf 3375425) (lf 6567833613938326896676) (lf 110511187370119)) (node (lf 33538124898341) (lf 138551552344184) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912455614601) (lf 7379517379178834346028) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870068535266164902) (lf 950367285460631602) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 88520417992841) (lf 3482023) (lf 8560172046994641551398) (lf 88520417992841)) (node (lf 1466419) (lf 927820696129224720) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 1080980471015964726) (lf 53331750412361) (lf 53331750412361)) (node (lf 201218077835342) (lf 765686707470549000) (lf 201218077835342) (lf 201218077835342))) (node (node (lf 10330573028832560971784) (lf 774708756708950046) (lf 8560226096787239862322) (lf 10330573028832560971784)) (node (lf 35737953443865) (lf 7822338305145354944536) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728711) (lf 1080976074177347656) (lf 1728711) (lf 1728711)) (node (lf 8121032793) (lf 882783596854083598) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 1098975076840013872) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 927847087293972544) (lf 15369281669) (lf 15369281669)) (node (lf 106115624272048) (lf 864791188308672552) (lf 106115624272048) (lf 106115624272048)) (node (lf 1990885) (lf 116009483894820) (lf 1990885) (lf 1990885))) (node (node (lf 11476787339) (lf 3457357) (lf 7231952429390097743908) (lf 11476787339)) (node (lf 15906218149) (lf 774698303698042896) (lf 15906218149) (lf 15906218149)) (node (lf 1663051) (lf 8265006130714777223212) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 129756532932668) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 3416479) (lf 8707691958588081111082) (lf 1204243)) (node (lf 12416606357) (lf 711652312061558808) (lf 12416606357) (lf 12416606357)) (node (lf 123709085573265) (lf 9298023806540972556346) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192074449) (lf 7674674271766769500168) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7969822190145161560200) (lf 107213926793256) (lf 936856480001851452) (lf 7969822190145161560200)) (node (lf 34638576115755) (lf 774706000279437342) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973286937) (lf 1080977173957427276) (lf 5973286937) (lf 5973286937)) (node (lf 8389615677) (lf 6493992585651732906004) (lf 8389615677) (lf 8389615677)))) (node (node (node (lf 13221666949) (lf 3309863) (lf 104464342564924) (lf 13221666949)) (node (lf 57727112241189) (lf 1008916278633300040) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747322053) (lf 954868679756480552) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 90166329311268) (lf 7852597349) (lf 7852597349))) (node (node (lf 918828891648376964) (lf 3539287) (lf 8560172045895129923620) (lf 918828891648376964)) (node (lf 16040583339) (lf 7084369458605781860368) (lf 16040583339) (lf 16040583339)) (node (lf 130305886871749) (lf 1080977171809943596) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 738678308946083848) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10268876947) (lf 878307490117713936) (lf 8707800044979138199594) (lf 10268876947)) (node (lf 31339772796967) (lf 7379472332187444281368) (lf 31339772796967) (lf 31339772796967)) (node (lf 8855446076609906933904) (lf 9298167921729048674362) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16577896691) (lf 9002893888271801679880) (lf 16577896691) (lf 16577896691))) (node (node (lf 1810593) (lf 138551552344104) (lf 8707800059272789360708) (lf 1810593)) (node (lf 68723570860077) (lf 7084369466302363254814) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810643) (lf 9298167932724164952142) (lf 1810643) (lf 1810643)) (node (lf 16846348527) (lf 8781442893991406600212) (lf 16846348527) (lf 16846348527)))) (node (node (node (lf 11208417415) (lf 3277107) (lf 6494001601647080685604) (lf 11208417415)) (node (lf 57728185999369) (lf 113262784872526) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503777927) (lf 1135019264605519912) (lf 15503777927) (lf 15503777927)) (node (lf 16443547845) (lf 950367284923760682) (lf 16443547845) (lf 16443547845))) (node (node (lf 13892837519) (lf 3228009) (lf 792724797909237798) (lf 13892837519)) (node (lf 11215908654132547092496) (lf 7822284257551779889168) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 100948774286038799349235726) (lf 837769594302578742) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091565) (lf 6493992579054663139336) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10268893331) (lf 1134986279256612880) (lf 1044931877553012784) (lf 10268893331)) (node (lf 135802505322675) (lf 8264979098121896673304) (lf 135802505322675) (lf 135802505322675)) (node (lf 134704470204565) (lf 7822347334334842257472) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549845) (lf 87970460172302) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805829777) (lf 1008913530458210348) (lf 10805829777) (lf 10805829777)) (node (lf 106115691405471) (lf 1080973872335487006) (lf 106115691405471) (lf 106115691405471)) (node (lf 8389369933) (lf 950350789967396872) (lf 8389369933) (lf 8389369933)) (node (lf 3227907) (lf 855774099891798052) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204357) (lf 3522833) (lf 1044928582776586282) (lf 1204357)) (node (lf 1351843) (lf 927848738104918074) (lf 1351843) (lf 1351843)) (node (lf 4362592313) (lf 1134993975838441502) (lf 4362592313) (lf 4362592313)) (node (lf 123709823844512) (lf 1062965520066510862) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 900799099506311300) (lf 3195205) (lf 7231916400593078714404) (lf 900799099506311300)) (node (lf 59926672416805) (lf 7822104113566684741648) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668906181) (lf 1080963977670213676) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282196222757368004648) (lf 1098994319501459506) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 114909770817679) (lf 3228021) (lf 6789194546121779052586) (lf 114909770817679)) (node (lf 11289920813158002606098) (lf 954842293893496848) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 44535388905489) (lf 1008906380142968886) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192058063) (lf 8707628889501600137224) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 101715094462601) (lf 900809546275553310) (lf 1062950674377441336) (lf 101715094462601)) (node (lf 11511056563710617518104) (lf 927825094175735832) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1630359) (lf 1080977173688991816) (lf 1630359) (lf 1630359)) (node (lf 8389615675) (lf 1071934784022216718) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4630585349) (lf 3490079) (lf 936846589766008882) (lf 4630585349)) (node (lf 10847144912192706764834) (lf 1008911880586788928) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 106115221553312) (lf 131953609588776) (lf 106115221553312) (lf 106115221553312)) (node (lf 1990887) (lf 116010826072120) (lf 1990887) (lf 1990887))) (node (node (lf 1187979) (lf 3457359) (lf 8781478931584518651940) (lf 1187979)) (node (lf 11879669903) (lf 954842291477217296) (lf 11879669903) (lf 11879669903)) (node (lf 13893214411) (lf 7600959372857044434988) (lf 13893214411) (lf 13893214411)) (node (lf 7181262891) (lf 1098994320709419076) (lf 7181262891) (lf 7181262891))) (node (node (lf 12013707411) (lf 684626312694005776) (lf 936842186350624810) (lf 12013707411)) (node (lf 16443138197) (lf 837753097467265048) (lf 16443138197) (lf 16443138197)) (node (lf 114912724066449) (lf 9298059835337991585850) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507057856689) (lf 9002839845076273135624) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269907) (lf 107214866432040) (lf 1098986069003108412) (lf 1269907)) (node (lf 105015911211163) (lf 86869471985694) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368537) (lf 954875279242330188) (lf 14564368537) (lf 14564368537)) (node (lf 8389500989) (lf 8781388850795878055956) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 2617319431) (lf 3244331) (lf 129753110380604) (lf 2617319431)) (node (lf 31338833174537) (lf 1135017070347386952) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412670172896167502018) (lf 1135012667535654952) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 950357389050527782) (lf 7315693637) (lf 7315693637))) (node (node (lf 87420906365067) (lf 3318163) (lf 8707908128071660404772) (lf 87420906365067)) (node (lf 16040386703) (lf 9297978747454954586128) (lf 16040386703) (lf 16040386703)) (node (lf 14832771277) (lf 1080980470344876076) (lf 14832771277) (lf 14832771277)) (node (lf 110016824868412175078228012) (lf 801728703729385480) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10268876933) (lf 954852740864573456) (lf 801737494722134064) (lf 10268876933)) (node (lf 65425170161703) (lf 8264916047727113371672) (lf 65425170161703) (lf 65425170161703)) (node (lf 1745107) (lf 7527172407557188288576) (lf 1745107) (lf 1745107)) (node (lf 16577880243) (lf 9002947931467330224136) (lf 16577880243) (lf 16577880243))) (node (node (lf 10551960965571011592206) (lf 878304193461829676) (lf 9003074085033454960744) (lf 10551960965571011592206)) (node (lf 1423205656265465914) (lf 7084387480700872769566) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1728715) (lf 1080987070099095636) (lf 1728715) (lf 1728715)) (node (lf 16779231470) (lf 1044916484390223892) (lf 16779231470) (lf 16779231470)))) (node (node (node (lf 40133315338247) (lf 3424567) (lf 7674593222366639472676) (lf 40133315338247)) (node (lf 90068884532266470469812234) (lf 116561319755860) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57729796874309) (lf 1135020364117164072) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 1071972721200316458) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361898505) (lf 3178861) (lf 801731997163995174) (lf 44531361898505)) (node (lf 1369129474381381648) (lf 9298023783451228373008) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 114912858267791) (lf 8265006136212335362102) (lf 114912858267791) (lf 114912858267791)) (node (lf 130307497500845) (lf 7674584199774221926408) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671546515) (lf 878304192119652376) (lf 8560145030894435418160) (lf 10671546515)) (node (lf 7010591510958326464662) (lf 7379562404179991855128) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 9298086860234290741312) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147447) (lf 1044923084010487822) (lf 8121147447) (lf 8121147447))) (node (node (lf 123705863954585) (lf 107213927415852) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575583) (lf 8265060166213724373022) (lf 12953575583) (lf 12953575583)) (node (lf 1843421) (lf 950360685572194312) (lf 1843421) (lf 1843421)) (node (lf 3326211) (lf 1062939682751217700) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204359) (lf 3293461) (lf 828759099197292592) (lf 1204359)) (node (lf 1351717) (lf 131954483085370) (lf 1351717) (lf 1351717)) (node (lf 4362575921) (lf 900814488306286632) (lf 4362575921) (lf 4362575921)) (node (lf 876645) (lf 950352989795991572) (lf 876645) (lf 876645))) (node (node (lf 1138699) (lf 3342661) (lf 9002803831672416895012) (lf 1138699)) (node (lf 11879686315) (lf 9297843639466133225488) (lf 11879686315) (lf 11879686315)) (node (lf 128107132035209) (lf 8264979109117012951084) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789404873) (lf 1044951124375568440) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11879587985) (lf 3424633) (lf 8560081977201117233194) (lf 11879587985)) (node (lf 16308953267) (lf 9298167898639304491024) (lf 16308953267) (lf 16308953267)) (node (lf 114912858317001) (lf 1135007169977974838) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194319) (lf 8560081958509419560968) (lf 16175194319) (lf 16175194319))) (node (node (lf 119307817394313) (lf 954870333990141982) (lf 8707908139066776682552) (lf 119307817394313)) (node (lf 12953526425) (lf 954846691940007960) (lf 12953526425) (lf 12953526425)) (node (lf 6510288981) (lf 1080987069293789256) (lf 6510288981) (lf 6510288981)) (node (lf 16980598971) (lf 738678309751390228) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1122437) (lf 3227941) (lf 101165807665208) (lf 1122437)) (node (lf 12282290311) (lf 105564055994432) (lf 12282290311) (lf 12282290311)) (node (lf 1630403) (lf 900822184887795752) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 116012436684880) (lf 1925315) (lf 1925315))) (node (node (lf 1187973) (lf 3391829) (lf 936838887815741476) (lf 1187973)) (node (lf 16040468647) (lf 1134986279256391696) (lf 16040468647) (lf 16040468647)) (node (lf 8634004080183119200394) (lf 900814491527741484) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726059) (lf 1099008065611399276) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220629) (lf 774708755769425936) (lf 1098971775351881770) (lf 1220629)) (node (lf 16443023509) (lf 954846689523728408) (lf 16443023509) (lf 16443023509)) (node (lf 132506252353737) (lf 918836586618650682) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919587504) (lf 1044909887320457224) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10671579275) (lf 112163272884264) (lf 1098992666072973372) (lf 10671579275)) (node (lf 855786745484361882) (lf 7379472335485979164702) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1008925627771322520) (lf 9298167931624653324364) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 139105067245805) (lf 8781397857995132813332) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4765048839) (lf 3391789) (lf 1044942876427747396) (lf 4765048839)) (node (lf 26940786647049) (lf 131955087138892) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670172895966150788) (lf 1008916274136809512) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 1044951123167608870) (lf 6778560549) (lf 6778560549))) (node (node (lf 10671497359) (lf 3473761) (lf 9003083054849314373668) (lf 10671497359)) (node (lf 1071961176731369614) (lf 7822257235954015617040) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 15906480325) (lf 1008900882584829996) (lf 15906480325) (lf 15906480325)) (node (lf 132507057873069) (lf 882793497022201864) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14295441557) (lf 1008913528579162128) (lf 828759092486406192) (lf 14295441557)) (node (lf 101717107957927) (lf 7084369463003828371480) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 900825486644019264) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 666610814203101198) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86441664369572064459407374) (lf 900827139401121836) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356244535) (lf 7527136360068471586846) (lf 35738356244535) (lf 35738356244535)) (node (lf 1663131) (lf 1135039061720793172) (lf 1663131) (lf 1663131)) (node (lf 137455464202430) (lf 8781587009179482718228) (lf 137455464202430) (lf 137455464202430)))) (node (node (node (lf 40134926082057) (lf 3178813) (lf 6567806592340562624548) (lf 40134926082057)) (node (lf 15772000427) (lf 123158389522528) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 131956428505128) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 950360688256548912) (lf 6912794663) (lf 6912794663))) (node (node (lf 1225023080250851336) (lf 3309933) (lf 8560118003799113007142) (lf 1225023080250851336)) (node (lf 16174686381) (lf 9298059812248247402512) (lf 16174686381) (lf 16174686381)) (node (lf 936862535504150670) (lf 1080973873946099766) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8855504637150434525356) (lf 6567788562548890320904) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12282159239) (lf 954870333587488792) (lf 8560226095687728234544) (lf 12282159239)) (node (lf 9076653869361651826838) (lf 8265006119719660945432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680007) (lf 1080987068756918336) (lf 680007) (lf 680007)) (node (lf 2023607) (lf 7231862345302922264590) (lf 2023607) (lf 2023607))) (node (node (lf 15100813465) (lf 878304194132918326) (lf 15100813465) (lf 15100813465)) (node (lf 12819325111) (lf 1080977170870419486) (lf 12819325111) (lf 12819325111)) (node (lf 16980353229) (lf 950373879711924232) (lf 16980353229) (lf 16980353229)) (node (lf 3178761) (lf 828753601639153702) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p38381 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23be48e88ee838b07140e1802ea54b084c42388530472002413a52a388360bc2950cf5505b23b1a94fc3a91e794a7635a8f548fd7214c3f5929b90fe0f4a94cc7bb1ea51fa63f48010a52f0e8c1e98f3ca52b070c1e1528da4de016c7a3928d04714a4e3a98f56a52319b437e528f842208dc11c835300b63d1c1668ec6a51b19f41678f54a4df08441a88237046a19f402d8f5505a23b1a92bc78105ed49562af85631e921ff621e84db89be117a267c4390cb6158c22643d789b6133c2f140a3842e028c143925501460f5c78e866d1ea60a6479e40a39e7a49bc7ab80a30ffa00c40288f49009a3b343d99256a4d324a443452578ac6196c7979269251204c492b52698e96495e1968f24905b06343fdc7fb10591ff60518f2f1e7a49bc7ab83d7042e49a476692571ea61eec3e2832d1e4a08543a581310ffa1fac434831907523c4c94682a304614a36333822d0e8e3392944c76502964a063fa891a8ffb49bc7ab8f3d24ae3d4c3dd865524d23b3447b89130eca157c2b18f49087a19cc22f84c10ff9495e9348ecd01463cbc79e926f1eae085c3368231054a0cb47898f2504260ea43a581310632495c436891d10ad49a605183391e5d1f163e285d30f9901b6036859a922f10f422f47fda4de3d5c79e8f530f76195436c47f191361fb6485891881470f5c78e8f3d083649bc7ab804925020a8c1578f131ea6084c3dd80a31d9a0ccc79283a924ae49a41ea40a387ae3c7479e841b00924a04157926f1eae3d4c3dd822d0caa0a8c78986b3042638046fe87f10abe158c2b08f49087a117c26086d711ee23e43f587ed10a6218c92b827507560eb405180a10b9a23443fe880f01fe0bd23f8c3d71e3a3cf420d804925020abc9378f571ea61eec32a82a31e261acc10992890da623dc47d87eb0fe2214c40d891704ea1d9c001800d072a0522945c2d51e8d4a269378f571e7a3d4c3dd86550d660f5c9418f1ca50f1a0435252858fe222041ed52838da60bc493f88f8a5030f5c78e82170462199c3368f5104d61d1c614526fa4de0a8c935527f9256218a937c671042e4954789821307ae3c7479e926f24ae214c19d87eb1e5e21fc20d83d2a4df3c4c1d4926e8ff31fe4480527d9252211a93dc7f1109523a631487f911d149e63598272a4ef1bec93ac6bb24e71af42f15257850e495a3c0c84712522182122c649005e0914324802f0f0205fc1bf525784e61acc1578f52a4972124920c92b10a90f5e92b83d705763d1a1ebd25707ae49cc1d38f3c87af492c154923f1e92499c7ab92411e5e085c02482310cce19b47a88f530f1a3cf476685630cb63cbc20787bb0ece245c3f8888107ad49ce1598f12a4e304c4189526f866a3c92936c1bb078549ae338925ca4d3494c43f5257a4ae3d5c933c67124c30aa492ec21724a9495e78282a9042e497493092571ea1498679e87b305524904797878d0c9e096433d92610d2d499621e80510ce6116a931c43d00a219cc22e526185524904797878d0c9e0d447a3924b1d9a23b43f688f9122a1d9c3b0855f0ac6189c7a4843d00a219cc22f84c11e7a137c7a986d705260ad4789525d9e0a0aa49208f2f247e3d2432d925b1ea21e3433d825924ba497e42387eb11d61a5a92ecf2f04b219ec40fc211046d1fd63fa881ea4b70aa492cc21724af199c92ac0490461494e4948852a4a32124495886aa49f08540058053062e0d2c1235249842a09641a79248a49b047c770524b839a3b82924c4ad00160c5a923c2b31e0949162da92438bfa15d244cc91d1131490691f8f49248600c40268ecd065a0cec7928f571e7a0854098874b0ac6052c9208818a48748fc7a4821704620ce4196833b0c9619b47668f251eae3cf47a981310ac608543a587bb0eca244c920c7eb10d20c641d483a51e260ad47a3523f842e01443398230a47b23ec91dc91d107d48e632c8039045148de36480b5050948d63f888e70c511c162f885b30c291c06380862d0e0948ce109805b047148c60698d74a45f203c916c931105d48ae3378456a453161441989211195489e6098b2101a63742912d227244a2c0c2848b0ca44f2bec6c7850d1b2d2cd61c8838707262cd25afc38b072a2d7a912c5170a2236ba90ec7892439488e02b867b0471488621c803d089a112491084770ac63b32910cf5708ee3d3a90fcc87190a1d7c63c521d8f6237a290dc0b50bc548663a986630ee5485e32487170dfd485630887d70bba13f2356c6ad17dd248e4919213921e229a908c5b90a821852356cbb50d26304a355c6ad0c561aaa907c25504923be2906c521096e13fa905c1b503c54826108820f042641b2245c4970916166a3aac59b0bc61d543d18648a40f0f1c3d3c7a90f4e19220dfc1bf005d12b633d823a894f12b42c484a6a40b10f42b7866f08bd1b0636186c10bc5480e2de81aaa40306dc0dc802e8d3b24bc45f469b8d3a187434d51ff8962131a8fec4bd0a0947ee13d83c4a3f3119428151f78f4a1f6a8fac53323e717cc30951f19dfa3c6412c8f1e878306340d7c82f1262208a0d2c1af0b1a06921dfc3c10bc20efa8f7c6b30da547b633b86b50e1947ae06280c30dfd47a637091e78de619228f2c6e30dea19228f1c1c103c947861f191dca3bf06d40f251dd82da0762053c0a70156178a8edc213074e09ca8ecc20f0449) (ReplayFast.packedGroup 6 0x24a441f887f255a0f5401e82ad1e923d4c21e86650f764a4c324489d853e3c4c143805d1e5e028c77b824b113a0b04763928580b6083c94282390c3a188c11183b525b14a161078847109224a4495883b10aa088c30f92d8913b028c77b824b050e083c7a383511e7a2274494883b0757088c1d582210cb23d5c1d68f52a42b4a1441f4e018b12162c90a48839216220a3f5c29f1e260a1c02e8f2f01463bdc10786af055a3d4c79e86590fd63c141258223107624a442388531c023d1c95282c31ea94b660508274a54b19f495252d78cfa1c2a700c3511c011fae02e8f2f01463bdc79e82ad1ea61964357829f1e260a1c10792d70452000c15d8f47081e0e9c3f58276a5af0a1c41d892910a64b5c05082bd1d8d4b5e35780a31dee083c13a52ad850e017479780a31dee083c11482210ca6092c7a892ad1e094b562f88574846f083c1258236a4df028c77b82b3056a3c147a3824b24dd4b2630187c6a57324a441d8226a44317ec3e3489d908e214c700487581463bdc147820f10ea09c47aa80a1058a3b1a1edc623047901760518ef700ba3d4c1ed829b1e790f6e0518ef7259201747a980a31dee0cc47ab865d07b60e8c1078229107e2474440889d1e260ec479e8f470f76104c1ea489d907624a4429805d1ea6028c77b83db0746083c93c43b5a4a620ea02ec3db00ba06ec95c405d87b601740518ef7041e1aec1de879f076a3cf47898f47065e0cc41478ecd1eae00e432e82291076210c49488d710a6227443a8f550e5a0ab40518ef71eae197437e87010cd619842608f4924423d4295ccdff256e4ae2969c8d711394ae602e82ad25720f6c1d8805d25a30ae48fb52c7a4fa20ea95cc0a31dee3c4c95c92c3851e3cf295cd2b900623c4c1ed83a300ba0f1496192c7259f20ec494885301463bdc10782c3259b4a7413952c7a58e3d4433086ff259718d435252c381463bdc10787370e5a3d447aa92c70d6a20ec494885304e54ae695c809f1e260f6c1d1805d01463bdc1078f3d051e4b0c38087370e5a3d447aa86b504ee215c48e883f258e4b2601c832f1d994b1e05192ab1ded4b161078228a5874ae46ff8603014d4ae602e924d019d4ade26984e10bc54ad623384aaa55f093c7825299a4a609d2945c4d10bc50f6e02e821d01463bdc79e83db08bf0a3c14d8f131ea602a435f848a87b7028c77b83311eae19741978ecd00723cf402e821d041e08a441d8929108e214c1ed845f06560d2c1ae835f1e8e3c147008f130152122c36282b71eaa3b1c33e925580b608f2700c3a704e609c431180090479117e0518ef7041e197401c82291082242c40e821d025e04ec0a5802d002e00946ff855f0ac63d2422f8e011e25117e14f848b246e18b4363845f23b713742f14e018ac63d240518ef7041e197401c8229107e247447d8e010cd64b0a700c5631e92157c016801701463bdc32e845f24aa13047a987bb0daf1acc36b4dfd8d061922245c29f05090f6e02e832f1d9a3cf41988f570916028c77b820f0cba00e4114883f123a23ec1ed87891ea12466234802e89171d240518ef7041e197401c82291082242c48c848a87b718dc31783db0d49122e3d9876087b7028c77b865d0e621cdc94c405d843a028c77b820f1bfe3c7402e824904c23c147a8835f0d0e091c00e801f00de0f6c195832f066218bc31e87571d9a3d5c95a80390cba08a442186a911ae11c4245889d1e921ade21c856308950f6e78e80a31dee01741248f0506be08741308f510d0e091c0358ec70046083c1d18323065e0cc47668f3d1eae00e432e83db052a3c4c1148283107620fc3248929123a19844298881256e3d4a1edc20f051202841388857123a20fc114405d9e3a01741ed8f1d00ba028c77b82c71e8e3cf414a86b689b7007c19543db9e263cf40518ef705120f6c41d892910a6136c0508ec705ae0b4c7aa8f4710eb1ad48ed46b787b610442b0c83d24fe0bc226dc0a31dee0a541078275255e1ad41d3928b1ea9017678e805d125220ec79e83db81463bdc14a83ab06623d5a1d6c66901463bdc018803d00723d24766843d0ade136a1d5c20f0cba088a02ecf051e3a0e04187821d01463bdc107884710a60cbc1988ecd1e7a3d5c01c8295044220fc48e88fb25720f6c78992bb075a0e9c1d592c50f66028c77b820f00720884420890b123219747008dfd258e09d431186270d6e08dc11c87610eca01743bb856106b2173443a892f11a54b1e0518ef70cba083c00482390c4a19ec3b28f510ac619847a4804b24a94b160518ef70cba3c7414a92c39ea64b063dd91ee87b7028c77b820f1e3a3cf414a8039044220fc48e88fb0cba0f6c36286bf25334a6495f43db9e7a028c77b820f1e3a0a5401c8221107e247444088fb0cba02a414282a71ea61eec95f82cf1e8e10441ed52bf9ea63d5495ec6b10da54ae60518ef7041e3c7414a8ecd0072088441f891d11023c141d192bb25723c4a95dc853108e09cc1388623001208e295cc3a307623d1c20883d2a56f0e8c0518ef7041e49e478983b11e8e3cf420887bb07a94ad60518ef7050e0a241428f12a56720fc958c91d11020f4a957c20f051209c2956c6870432028c77b820f0452192c32c865d0cbe3d4c7ab8f490ea610f432486df0d494aae1078653045101c60388246a553013c90252a790ca)) (q (ReplayFast.packedGroup 6 0xc54928823c875b028c77b8853075a192c32f86590ca63d247a98f510e6e12b415086bf09be1bfa256c853075a001c7a380311e4a028c77b8f13075e240476382bd1e0a21d41a98857123a12b243ac0071e8e00c479283af10e912b6310820f09592406003890101463bdc42983ad0ca63d4432c8f5301a24b7c171490190a60eb430e80071e8e00c479280a31dee083c15c82bf058a3c4c7828ec7075e0d4c02d80a1047a492c13c4853800e3d1c0188f2501463bdc107862310963c141a988531eaa0ae41628f131d8e0ebc02d823d109224ac42a887590ea3cf2429c0311e4a001c7a3885310d70e9479e485381463bdc107884b1e0a188c0188f25000e3d1c1a986b51e260adc763805b047a2124495886b0c4e0c52425c2b3057e4a7478943ad800e3d1c0188f2501463bdc10783ad10960d4c1a68f051e5e0acc15f82bd1e263d5476383af0cee02847a8827910ae4b7c48e8f53107e0a44645484b8cea212c7aa82bf1e0a19ec7a886630e621a92425c625000e3d1c0188f2501463bdc107867d1e0a0acc15e8f131d8e0ebc050827910ae2474256c86d06290eb61d68f53109612b47aa484b800e3d1c0188f2501463bdc10782b9057e0b147898f051d8e212c1a9805b10ae49ec11e44ad875a3d4c0038f4700623c940518ef7041e12b4495885510963c4c15b82b31d8e3c1402d83530ac208f2425c20f075e0a4493c44ad920a1c2a1d6c3ad10a63d442568f3c8ac3212c48e89070e1512b60038f4700623c940518ef7041e15841478f13056e0acc7638f0500b60d4c12784ad258e089a429c3ad000e3d1c0188f2501463bdc10787371e7a0e942b0828f1e260adc1598ec71e0a016c1a9823d109624744448287249a491c186456180623c940518ef7000e3d1c1d2820f045220ec494884710a609cc6468f131e0a0adc1a992551d8d017611e800904f1001e0518ef700ba3c4c961800680bb01740518ef7056a0b1c78e82491e09001e02e80a31dee083c003891d10ae37fc78e82491e0a0b541699292800f01740188f2501463bdc107883f11ce158448082bb05863c147aa824b0d6a19f479780071eae322c9028f52800f083c3a580070451322e0518ef7041e4a32480c56110da20fc02e80a31dee083c78e824904c23c147a882d505a61a1c7aa8ec7113a2174446890119163d4c95f87b11eae198c947c7430d494a3619e92391d99322e0188f2501463bdc107928d1eae1d2c114800519154a360518ef7041e48161d682288ac321b40188f2501463bdc10786210ac23b340988c8ba53e0c622b0c0a31dee19747ab86591ea6197c7a4804f09be481202ec0a31dee083c02e8f0505760b1c16a82d31e3a3c4c7aa8ec70512227442b891d107e0eaa02ecf3d00ba3c4c0518ef7051e017478980a31dee0eac942883b1d8e24a416c92a51ea9001e003862880bb00c479280a31dee0ad41678f1d1eaa19f49478847125220ec44383aa8063028c77b820f00ba3cbc0188f1d04ba4a5c645883b1252211c9568f050ac23d1c9508f13059a4a3476352a18ac23d1c9568f05252e322c41d892900ba3cbc0518ef700623c7412e92a5250a4a8295cc047005d4ab62b08f47252e322c41d892910a6028c77b820f058e0b5416992931e254a5e0188f1d01463bdc443c2951e79158602e8f2f00623c7420a888701463bdc12e821d041e1584789927f1ea6196414b82f124de088a93fc6bf01520a9c142456180ba3cbc0188f1d082a028c77b825d05121584645526fa4fe20f2443c05d1e5e028c77b80311e3a0e8c4438f47082a3cf414a92b3191508de1a8867d046d322e02e8f2f01463bdc0188f1d04ba0eaa443c3a300ba3cbc0518ef700623c7412e820f07623c4c14483ab107624a442992cd00ba3cbc0518ef700623c7412e8f1305120eac41d8929041e0b5495d8f0488bf02cc2f14031843a322c018845f1e7900c601882b51e26221c1d5883b1252214c0188dff85864a740518ef7041e0b0496d4c8b910e00c40518ef707460ec47898f3d051e4b3c1d548878062017479780a31dee092c15d8f048fd719a43e34031910e322c0518ef71bfe06ec79e829b051e3d4c78983bd256e49343f5805d1e5e028c77b820f0152033c018804b1e92197c159926f1e0a211c12592b8a48f10341f34c8d856621d47894c8b9916103444383a3191a3cf495983aa991b0e8c02e8f2f01463bdc1258f0505663c4c9238853125221fc206929699171fac7a38c8b1919491e02e8f2f01463bdc107824b1e0a0af476380a104e1323602e8f2f1e7a103c6468c1d071632ca645c31b110d136e10e875706e6136c12348879e8e087479e845f110e3c4c956805d1e5e028c77b824b248d221e10e845f00ba3cbc20787eb01463bdc10783a71836092c78282bd1d8e028413888551256221c645834b07cd322e60d8c8b0716328a956c3ab107624a442392ac88bf028c22f8ef6a5bf1cdc96ec6610d0e1a9296dd2d91d8d4ab602e926f1e5d4a9635a92a4a5273d54763889d8d6a4b623f5c89d1e0a0af4763829f1e26028444e8f051e7a1fac15d92928757028c77b820f07554a4e14380a31dee083c7a383a704e2215c48e883f044619641568f528fd7017479780a31dee3cf444e8f050fd60a7c7898287043a083c1328f510d0e0aec7a3840f074e09c442b8853123a) (q (ReplayFast.packedGroup 6 0xeac03d8c1f0b7247724d6c0711359309e6139313263130a6181842e917f12dc2f1437986f230b42fb88bf0c2e18642198c290b161ccc3ee4379935a0fcc45f437786ee16641bc4c2d917e4c4c6134c258efe4bda610c5d30baa0f0a2bac76f0ae922fe98d8b33185616c49928baf02d230741c988bf1836240441789311046063498c931d0b72307c03d930f155d22fe9928baf26362ccc0b48c1d18560e4c98c931703764c742d98c25117e30b43af85ed260215a245fd319263a16cc61285b9183e161c0dd9325175e4c6c5998169183a30ac1c993170f3e074c2f1813f117e17ac61084cd0c3122fe61585b10316209449788bf0aa615a42b3875d088a1f2c95b8c20a63b4c7498c5325935a4c8e0be840923bd4c860ba839d263f05640d4530fa62e4c3c30c531da62e185a98dd319262e48aa98ccc1d18561f9c6135317983a30ac3f387e3184e17d46165315861610da989c9ad18561f8461693118f321dfc1fa87d8a61f151461452458aae4912986c553088a1592985c03f019d21ce4988872a45716ec30b4c8b8bfa322a390c72126113cae30181bb259e308e19e81d2935f06ec97e49ad9e5630ac4d789ad185a1f846138c290bee081430c86170a8a4c1429c85b30b762abc04d8c1f18423094599807b088a1d7c76f922b1dd126b67958603135a309c102861910d6162c3cc87c90fae1cac6144c1988c6231e49888c70b0926b67958603183230ac4d689af0b5230a43cc87c70f9219a437686db1842179c97c8baf2612308c3ec81b307e2306a984c7790efa192297cc1f125f14c1e3e387c90d7219a437f52f9a57e0fec2cc87d8a487155c9214f2ba5f230646158c1d070e1f9c6148c270bee080c0ff81f3155e2ccc1d08baf02d616c41f19305183e026c03d818d1e56208c498882f08064a8460d53058a7e4c0e2dc8612a60304fc0e952ff82b24bf630181d2a5f7243c45b52f9983230ac60e83870fce1f8c6148c27185a17dc43586190b7216ec2a28c1f01362ccc1d08aaf00f63b6297bc7990fb14b6e03d818ca4431dbc91051dd8c1230ac3f18c29185a17d496d4c238c1230ac3f08c2d18521e643eb87d90e360f7461191dd105e24c446c860f0a163b3461052f5873e0692979c39f086d4bc62a28618a5cb0fec3d292e50fb1478e20291e282af1e9c0ab43278ab6178a0abc3fd07860f141938156a5df038c01752ed8f361f1a975c5310a054ba62f985390c251f0e36d879d0f854b9e2d3851b0c1d4b962cc83ef87de478a96ac55725a920e64498838a5c720cc1ac8877924221da970c8dd104f248441352df8c064b3a96dc6130a0e151429c852d0a7e2abc6108c23183e12c4069846309dd4b3e3cf87c6a59b1c6c27e52c387f607942f087d8a57705ac1f292baa57f0fec8ef4f059e0a20ba95dc5ab0c0a06cc94681d8a5671e8c3d08648a563181428a860ea55b1e9420287dea54b155c2ba52a182da240294fc6610df94a76820841b204549460be92508ae3155c2b852978406185a949c6b90e520eb2946c1af031549560b48900a4a307bc8ef524d8816027638e87dc8137026c009809ca48f1e64902c5f50f8d3d5e15f837e9eab1c8439286489e9301ec2414f4786360efa792c6030f913c7638987150c913c1649888d891c307fc2fb81d28ad316942a98568912323844484ecd8bfe1bb43e44dff86620f0a646c15903a5322e0ad81d282af0a0c324407187fe01c20a7c157029e00ba496c46509552426497892c920318241f081b303b1239e2fb8616918322fc451c92f1145221e49088c08ad315a40c588bf125e2092442c3f10fb121d634087d690df238441b486b8bea185a42cc82f1262223a423c5ab0c1d089601e82248d1b16d42fe85728bf317e4227857287570e4c2d8818c869b021442389290ffd08a6346868b0b3501c63d2805d8efe1f62018c64f0f121a5a007c2190d1a01c2003c0a31dee003c78e8887001e3c740518ef700623d4413083ab107a24ac43180071e8e0bc42088f3c8063028c77b820f10d600c43258665045200f47a4403190d60d34797805d10b23b3443780311e4a028c77b820f110a0c6400282290cba21d2442c0311e4a1d2c43ac33d1ead21be0078f1d000e3d1c79e841100ba4ac4436485990d62164782868700ba00c479280a31dee083c01c8131247208a47a9861d0c3e188418c886f12161a9448487290e163d52435c0071e8e003c78e8f3d08220174959434d800e3d1c0078f1d1e7a104402e80311e4a028c77b834d04ba21aa415c8e1105521ae1d5883b125222141f3486988320bc242cc00f1e3a028c77b824900623c940038f4706a6017410783ab107624a44238869046a002c1894855a4d220ea429c8551256218c17a484b8cc21a9241fc6250e1512b630e861f0e150f6e33186a4875b198437f405d800e3d1c018886b1e49003e0038f4700623c9443580311e4a0eb47ab874b01463bdc32e820f095a3c4c02e8f05057e0af44258f551d8e028413c8857123a20fc43688e70632001400782290c520a4433b8f5325be3d4202ec4ad1e2600c479283ad1eae1d2c0518ef7000e3d1c1078353062a21bc485884d10b20f6c76382c51eaa1ad433e805c87b7028402d83db04f112b60188f25075a3d5c3a580a31dee001c7a3820f056e0acc15c8ec71e0a3d541a9805b0cfa) (ReplayFast.packedGroup 6 0x16cc90753ab8f3e1f229d4c5950a094e9e025845aa74b05a406981892747209c9bd53a1814a033a9cfc59903c94d8e29f9362890b118c069937b112212129cec5b90c2d4cf699e937aa737011404a539983761e7c9c6539780c202529cac0d3125d4e4e3d287d8a7231f643eb83dd0e0e0774278938fa5f620d29c6c7c90f8e178c33486bd0dfd4e2e26c80cea713110c9c3c69109514e162fa93390dda3b343e685dd09c6012c22e53838cde1f123adc77b063e1d6a9c0c0a7019d16162c2921309094dfe2fb9304a6fb154c25584a708c2110c3fb869d0ac9230631b8772890f121c4608564a6b305e49ac537b906622d44975379a6121f5a9bbc03f019e007404a53758b6a15d227dc6c109f612fa9b9c16b071a06329b8c46309dd4dbe0228458926319a437e417f82fe24c29b6c4450ace13149b5c8af11854da60b2877281b7120406d84c4a52f17dc94b536782ee00ba9b2c58d24154d8e2dc861aa6b30c7409e53578cde116a997c4b709f94c962fa8618a62f17dc30c42f9a3b249bc17c52e7896213ba970c5cb09dd4b660da92fca57f06ec0e952bd82ee04f294cc7990fb549fe2fa9302a4f3199422d52718be216cc309524f8fd2206291cc7990fad13b625884eca46f1e64975522386360dda90bc04f08b5483e2f8861698570e249704c1b808201142b94b5f80ce166a498c179005d24be303935692571ae490b49298a224c92490c219249d247e2948c2a923b0b9c60d49158c0a4b9a112c65f0449244632692bc8917086c245490f84224b62486c39116bd242e129920e842b0854938490384b6488a47cc21324f123d6107923883b718240ed4235842208d218bc215062d0c5610a83148633085418c4313842a0c4a11cc211047108f6108823c84eb084c13a4271842609c213bc21304ed09ce109827284f3084c13c444988721122225c4390895111e21c8446889b10e42264223841e088a277c60709dd15962a9856483bf18240ef41d78c12075a0eec60903b913ce30384f289db181c27644f18c0e13c2113c20f044d088610782208fdf24743f7481b923a206a401c91d100521ee48e887a8c5324ac31448e59256245244bc92b112d20f6495883c91af24ac47c48af921e22ba40ac90f1029232649088c891ab248448f474d925e1d32466c92f119922b649788ac90bf24bc42f48cf9262233a446c88d1219234e44688f4913f223444f480d91ae2032403c8d7100d222e485888a90fb242c43e481d921620723f4c9290fd123464948902901724a4405474d92221d32314c8e50c51173646a85cc919f23442e648cd91a617322c2c8cd0b09232e46785849193232c2c247f791921612008c7f700211fbe3f78010a3eb0a4c35982130f6e47bc94c88f6a3c319ec11dc21104753bde0b681d98c120762659c5ab0c1f18143074cb1836a07b40b881e4995b18248f04cab8f322cca654c20b25e1329e0f892be8d1b155c34644db8d16136a267c03b099d2276109889c88af10f422b445d887a11723adc55b0eb504f62ae813c8463085c11842478432091a2bbc5570aed15ce2ab8572897f110425f4459887a116222dc43d08b50a1610d8284983f028c77b432b843a0caa5dec21b24fd2d3610d9236958316e48fa48b1805e053c0b781a6914f0de45a689d90bee32cc6589305194e4d7c56088a70c2e18642c68507262e14b429c8c1f114232ac6548bbd1262181c23184b1241622c406884ee914f4d7c56085f7260a329c03f85b1072a07cc9ac8bbd1052307c4878613114e16242d98baf195a32ac9b08ca90a2e4cba9b0c4b725994d7e2fb820325e14d660f9935903194d7638e935b880e1f729acc16917794d5e0eb85cb09dd4b860b588478b5618140c692e1108d49462049250996b00fc0494caf824e026a4ecccaf1966276465a53538c6e1a92996c16b06b521d63be887493b71e6499649d999624d4c4ec89db0f32180c9aac7cd269a1f229a9c9d913b64d463cc87d70f32180c3e687c7269f1da478e4cb58fc232d22bac5fd0aae05942ba534d8db64c229a5c6830d511f36373876d0f994d2697e815302c24d1e05b802ea68b1e6476653438ac63a22451c46323fe120c06dc8a31159035e06b80db005d4d0625b85f30a42138a99fc60902d2076299ec827031922963ce879b0c91224649088a4906f20dc4488422a67701fc56153398bea4c1299bc799266b102c599486d923a21b2992c07d26494bae38d87d70b2a038497553338a6a1cf2998c6910f254cbe349807d088a121a996c40900b94cae60e88a08acf154c2b3532989621322993c6b926114c965d78103114a2484409531d8d2632f298dc46309094c6660e880e983f141c30493050a5a14e498b8ca7195632a445080d308c612c44988c1ea62f4c142968ca7175e32aa989c66d0f894c3e10b83428fe7004446b87f2a3bb1e7c8ee530182d2062a8f8c249203d47762018b32985b01e40c64c2b88ca4b32613c597034d224e08288179126205a60fc8b109dd307649888b098370bb4564418f80f201f45a74187831e15f40c345f98aae17e25d7c6930b5a01f4231851109092cce38e87da955f093478c49ad8eda1f2a45bd0f304de47c2417c52923f10de66138379040a309c1bc8c2b183a26b460d81f3040607fc5d78aaf166605a4480882f106a24c44878823116e)))) (q (q (ReplayFast.packedGroup 6 0x4a9433792b2897b12f401745f98b6a17e2a43c6bd097d52162da84aaa90704f40175481808e012c2b940d782ee035aa3fc71905b9035e06b81bf82ee07a40f3817b037d51f698487dca8f717f48ef8177036a16340bd81e70ae60294025802ea8f34acc390c7d90e421f6aa1ec51b28792d2e2948b4a910b1e9444254778d3251d64698844a8e7407481083a9201151c62ee84e2a8df07040f3546da58e08e29a3c0bf268d4b660f892d8a57b4fa422441bd837a4af20bbc17723bd51ae0da81d2a8d3080421951e78d72479aa33c5ff0df21f22a32c699010a518e40388f2a8c313e42a6545f8dde1f22a2ec27b077d516e3cf83c2a8b317743ed542782d6509a9b3c17b26cd513e2f9944ea8af4e7c30b858b0b1a4b0a9cfc5d50ba60fec9cf945587f61f6260cc6071831514e38e873e890322443c48480a81717cca0554518b72150430d45858c0e118c2c2544f8a761862a26c5b100f64dca43cc0ef03cd21be03a84a4905721bc43c41df9056077a265c5eb088a132aa25c0f51ef14a360b6928d1ded50ee231943aa893174c3ec544785120a5c14a913aa88b0a3c1489170a88704cc0c04b9b8b522e6aa20c169251a4cfaa1fc0e1025950f603d8846a87701ec9d24b9b8b4616c45cd5439893612342cd54378d0a1a0c2cd5433a86613faa1acb9f0b563762a19c2d909f950c645684c89857198c6155215a42a088aa16c6ed0dde033a0c5c16b0315159e2228566a84f05a45e95421888a4f92a0dc0a104e150662968618a81714e430c5409840a1862a03d24110c550160dd93fa88a7114c0b1868ca7e31db43e253ed8e0e1cfa9becf05282d4db62ff86ed09c54cee03c933aa69f06bc9d852918f32109ca0992f719ab1f1c3e486e10cd24c22666c015012932ee2d0936c993b0e3466f4c2d815e00ba615c6610f892f0635f92908023229c102801097771ce43094b4b8e3e1d12415d38f09e500464538011262220aa563c39b28412a861ca8c2c93db1c7c4f4c5230a0127660328cb4905707c49f687990cf220ac5aa8b5727e22d645938b4916963b349d88b51245a146446c94169057500430187990f9219a441589ef19ba27ac492d34d269e1f5a415c82b13ce2794a03482ba7da0fe430187990f921f6c41589250e5a10ba492c7990fb620ac38d8ecd0bca07c41c08379124a2f045e18aa10a1a2eea492c7990fb6180c3e4882b0e521cac76692f70eea16542c585e50c0a5004334875d040207c40b48925282e2764a0d941893b3128c9be8045122d249633c94010eba236446d88dd245a1a7446a94050aca1e4c221869309463272415c9f113e6500a33cd4010c061e643e4866903760fc48fb83c525ee1ae410d8591261212d622085e288e701d425340598ce21dca008c8a700221dfc45383f500b2027466e40598efe0fd402c809d19c901663bf83f5013a5092008c01116ae2d743f08b5a802307c40088bc7179a1f846154011a7da18240b4801100b233545638ce1192a32ec66f85530bda0e343bb807b0ebe063441188251056231c34e89250aca11cc3c94059802205a49f6805919b6276466c8cb9192617a425a405982d208042f29427281250ac02c8cc11936339c25ac51b00f60e344234059a85a146c3f08cbe802305a430493ed08e2502c4f489ed19ba33545638ce1192a337c2a985ed071a1ddc3af856902860504a158c9f03661e5c9d8883110661a7446688d5104e23242b284af0f26063402c891f0ca219e403c8ccd0d3212d44698010a817502c66d87e119b1502e1009427281250aca058ca519364ec491688d9282e14642898cc919a650be25b891ea81705a41bc807928160e541c48c98a81706343f08823245a502aa16d41711b248b43f0940aa8570fc4a14c71d23ed509e67294258fc2338aa11c07d0205508618183f3085d507e181941d87da10baa0dc51b0a2632f438d8cb6a8331c7456454178bca183aa0ac71b0fb9504e3cc8427260e1f6aa08c3f90e4e1f7264ecbbf191e4ec464e540fa5661f5aa06c3e5036623649168ef6a81730ac64c8ca303660f9499f5409959a1f849f7540787f2500aa02d31113ee27d464c940307ba0fc477b81b31945500ea0087990c061f2433492f7264e1f6aa00c79925914ffe03c8395108d4ff618d93fb8f4a0f0a9d7c0d3275e13c29fcc1b303ad30ae0f88bca977701e44238c2b02d207c45dd53f781a6075a9fac6010bc54fce44c8448a7e3080454853ef84022b2a550c20103e22a829f6d3ed16aa16ac66a53ed8b4a167c5ab4ac784022b1a9f5c07918554fa644f884493b3080456248a793b2229c2dd88e7114e07fc4ec53e78cd6116a9f1c7d70fb21c1c1ee93e309e54dae0699370899715949b584caa7cb17ac8ff936b0ac9233e3cb88cea7c722e441c81daa76f4edc0eb53e1a45a076a9efc66f08ad4f7641c8926a7b705cc04b53d98f4a1f7a9ebc59509554f5623284fca69b1b9c9a653d38b1616640d353d18dda14f43a353cf809611629e6c59903514f2e337845ca793118c27640dd81ba00ba9e3c1eb278b038c074802ea72b118c9ca53c39e0a183a9e0c673122d4efe28c860ea77b034c07f53bb8e0e1f7290cc34124320d229dcd2fb11bd4ede2c184eea76b142c27653b38cca012c48b53b187ca06cc77b48b182e622c29d7c5cb03ad4eb635c86fea41f) (ReplayFast.packedGroup 6 0x86410e826104aa41c21ebc1c7043608741df8217136a26dc84790a107ae0bec4ea49b5843608741df81c7136a0de47938eff05f6455a793c21d038e456418489c89dff086c10e83a705f644524dbcefd0032086410e8021049e26dc1328093073e43d277ec21b043a0efc10b8219214e43ec8c3918b224a0a3c1d389d5136a092417d915a9dd719ac9c14c219842098412a826d1dd530866108267049e3bf2610d15d1ddd27fe4ff913921820a248b749ff93fe0a2c14a908a93ff426c147911e8de717fc37987c893fb0de498e8ce2936f26dc133824f1dfd26de87d824d1e4d26ce7f48ffd049e40e24d8c349110304dc19543d7a1460e9c83f4271849e088a0e3d2f70efa4c440e38219048e008ca0141c784e21e643ed90850d72071c10d8679050a00a4a0141c78f321f6c97b877d210a443c13886b922f20f5c44081c7061e0efc38e89b1136e26cc6a849b787ae26dc4da940293671c9c38e86b90efa1de42ca858b0f321a4c6998a1f143a4c248f3876d0cd61f1c25484a30bea04742a649b1a20e41e414790ea9113042c09184fe87af1e643ed90850d72071c13892f70efa4c441d1888921d242b412383d6911318c4319940291031e643ed81c7244209c44ba82b911020afc1eb4881861e1e643ed8271210a48844ba82b9077e1cb465043d79102439c1d290e4838f1e6479292f70efa1e643ed910f0f321f6c35c83d706a609c418792f70efa1de49889179111210c421783430e5a0ae43b683bf0dfe26c41d783a5294e420c18081c6936327f44ff91e691134bdc13887990fb61ae48bc83d706a60c3c98888890e5a0ae41df89b1294e33b24d8c35313660ebc1d29083049e30da444c3d706a64bdc98888890cf226cc97b87990fb609c41eb86b922f20e944d889d7849e095484949b393fa27fc9a68cec93630f5c1a992f7262226c44d9934d186d22261388799244225d497b87db0d7245e4444909b22de0a3c88f8679177922261388799244225d421992f70fb61ae48bc83d706a60c3c20689d721820e9414583e7211622245de886d184208543e3833d1f65275e9888249052a0a244d889b322724a446108bbc87af09c497b877d0f321f6c1eb90850d72275c8659179221e469c8bb82952191443e394884aa1970f5c84289d70f321f6c35c827125ee1df439682b921965264a0950cb985619b486549d78f321f6c91082710f5610344ba82b913ae30ac336866b221e45024ebd2f70f321f6c35c830f077e09c43be87790e5a1bfc4eb884b294d275e4ea89d723cd504ea4e823121974504864828f234d42b610d86c529520a12842c7991e4925d62068433085e0e7c00843d78f323c941eb87990fb609c486586b925ee45e41bc8259049e42b42158fee87af0c3c3cc87db04e2432c35c82b9077e1cb497b83d722f242ec84283a912e94be6102886a92eb287c50e940287af432c18783bf0602071c808828f209d071e127821f0f321f6c39686b904e20c3c97b877d0ef216542c8858b08560d041a1876d0f821bfca4c90e9282607f409f86910f324c4497c81c7040a178c1eb84410952479c3568975136227344e289b5071a4aeaa09c199012543a601080232611432e3cc87db0e3a4bdc138842f081a1e64219839f21961f6c35c90e922f319b4a4c8230a1d310bc21992f70efa1de43cc87db21d245a43019412a2d327244e591e6a1971f243e285fb0676004484ad09522d2432c14c90baa2d30a5414b91a8a12b42548bc829b22d1472e3368230a1d3093c12a909484e31e6430187c9054e4c4497b87790efa1e6430187c9296a1bbc42587c729561bd437c876f0fb61ae4a4c8917050e1eac2068271239643ac87390e520da52bc87451cb861e0efc3e482870f56472ca5690852266194c1279214a95b0d4ca5b83a52106093c4d889b323c9472e18783bf2282529ca5c4271a6224bdc3bc877d0f32180c3e486ef10961f1ca5586f50df21dbc3ed86b92932245c2068270a21f472c864488187520ebc8804271861e0efca5a82870f5652b413894a7296e472c1a9910f1102441a8e5d1a72396220632f888084e3194c44094b1107620f4929926910c609c41d79101049e4a147c682c505e245a2138c2730c4e09c2a58c653258a088c01e824f220522061d483d52962220443f923b24a64b140018276a95b52d414387ab29760ea41ea94b3295952ee85d9075075e52e61a994b793fa27fc8f254b58432091c01191e4a967189c1d483d5110221fc436925304e30c640068270a963189c30f83a907aa220491d886d258a001418c54af874a0f54329803d110248ec96254ad90fe494c13954ab85560cec21754a980524c22a53d4a7075e0e9489c54a7a34e0ea48a054a5902e238aa51c1f503c94df62cf937ca9430c1ca34549f8a42184aa4ecc2b0d49457612d906ea1535274a4f915d051242a2a4fc28d0522423aa4ed127222a0a5c83f549b805600b498454998032006c984549789e252562e1860ea9271f6c3ee877d256503ae07580e5005d524638d85310e89523e1ee870723ed50c6a1888daa91b17f495f45c7906a4bec419860901a6118c46485c709dd51ee39391f6a5df04fca44529199564bdc3cc92910ef21df48f287c882c705dca3d91df036a079c0b1817b25dd522e2e985d50789522638e87dd0fb6162c3be85d30ae6)) (q (ReplayFast.packedGroup 6 0x16cc2ba5121a13a5114890514388061e940dd91faa24f449c8a1918d075246a2893d55522760e948935555875e0e9c8c45553a25e1e348aa5551887e15642cd40c181720304017554f857e0aec3ef554d87ae16dc9ab952c91631634458554b8642551aaa4c62d0c6a1aa2aa3c16f0279425e8b59097053645f2aa2c5870b2606a29e6c58b2799550e1218246aa3745ac8ba85631f913f467e891a30ac646b2613c589184d5426048951b2a11550625584a50cca245aa9fc061007e025aa9ec3d70bfa16dca96866f2902116aa9dc7992a731c743eb5537836e08741958643240154d6707859a8117154c2f588cc81130224000808a919f06cc467553386920d043a9832aa3fb039c8fe553182e6023c0d3552f83763232a96c15b24854bf6200946ea5734bf40a992b8aa4717f40dd856782ca074a0bdc5eb0acd04ce0bd8133005d26de1c589b6954316c455054ef8b62548aa59c6bf29dd090e10c8242825304a4a5950ad84ca42b2138c65304e151161449444a86b2e6ca1a53fd87fe4ff29b9c5b126e553962fb94e4a21f1a04887549f8be6527aa51c171294506460318190844b083c11243ef82e20fbaa93c5f72a4d538e2d994e2a9bf07fca6f545783f2515a25ec5030a0211b425e552b836a07b40e955298412483a1f7c1f507dd13ee3be877925663c743ed40b18bc602c427d552784064842a92c34906821d4c3b955238eee0e343c95521887a17f4a8fc1650ae54a7694e87e50fc2290294eca450fce2a3a208d29d081e104480f551d840205640d2811b086d546e31c86310d523084352551987f210caa8bc1bb07e24fea1ebc5fd07ad54562d985f10ae1544e220843f0a5e038427f5511887a10fc31c86310b72150435284a2aa1f091c485550d8b4216b453b51eb8c7e18c48f5550b8f8e54062f081d2a9fb17843e44c218a865402485cc2129fa242c83c825f1e0d542621e843f0b7a12a2a83c079108d14f629e936caa0b05b450243b7876e178aa81c3f3086553c62ac843f0efe53c2a76c60308821564a76536d887a11049b643d78b6e0f5aa18c7990882156430181b50bc5237e2f3850b096250c487a48af915e237aa80c43d087e02442de84a4a9ff110421f92cca9fb308478f909b049a43caa7dc1b326f953e64b580c514c553de3cc9220a9eb0fd421854f38bfa15caa78c1750b354df69be81d8a9df0a8437f54ed8f3e06ec2f154eb87f2071aa74ca2d088a28d2a73c2970522457c894848b8152122aa72c52f04061862a71c5f10ae553862019392a9bf17dc91554dd87da2ef2a6dcbbd05bd5366009801d019d1ff6025866b0ff9535e62a8c4f0ebe315aa6ac39f263d534e10e821b078d53463658648a11f016c84749038422240aa67c49909c55336963822690ab215418c54c3a9860f0aa65c11b13b153260328092a39701248e554b9a972089aa63c6b504e553163a58318a9870ad41e354c183664cfaa5fc667297b010c11854bb91a223aaa5cc807108552de35394b58c6a1bfaa59c73b061952c62748b0ca3cf09fc13e824323ce091aa57c065295b1a2412354ab893e025aa54c1590355090e31c8243005d529e3438246a943019403082dca9332f8c2228bdca8d348ec47a5443913a0ed496254178d0e504e0328246a8071acc13a53bd867610da9c1c6b10da947b627491eca63b0bec21752f9a58e4562948c87f0f660f628f3c0230c91463e02b9124a3170d4440f5179907a218c1795177814209d28b4c6b504e9457628c850d0a2e36528adc6770d311fde35887f6a2b3016c89247f78f6e1b4a3a6c74d0fed450602d8238a24b19f411c511581424292372c6e50c9143ee05280f0a1f3016c33d8238a1eb167ca0b50eb98a231342858c4aa1cf08e4865c6992193234c42850a380c203c2177c0a121460bba856c26104ce3c620c8c191288515be1a1856f068142a601a91d8a14f48f436a50a58d6a0bcc851d40704e9423e1798781047141fe231850f09dd41c62cc87d705aa1f627d9cfb31b1e143c6d74fb38a1614546cb47178e2e11ac27e4f2789321994022845c9dff07fc9b149d58a1a4ef2265c5a1099504d609a80ad005d26de3bb86930f2526ce02286650932116a0e3c7991e4a180c0e3497586560d1a0e3c1c70df307f41cf843087af056c2b941c78df21e643e383d728064bdc01681c70efa1de42ca858b262219e419592f919561f6c31f863100461bfca558247221e0bec21e801b004610cc100809309521544393922521f242948c7824f13951be637c83d72806006c31882310f323b341eb940308824bdc2c885e30f8e008c0e3877d262207242188247066252744d989ca9253034c49443d78f3225d41eb89b713a93bf62fd85ff122d275600c8027019e180c26f87c887af2754a50828725ee1df4184949d07ad27564ba821b042e00643198799056248843fe4975842e086431981c725ee1df42ca858b12ea26d44db83070866046409084a50d463bf461089c8936f26d432086330f32180c3e480c50dfd26d6185946892eb086c10b821d038e4bdc3be87990fb626d4887949d0f921cc42fd90a9056225d24dac2170032009c10c821d038e4bdc3be87790b221e643ed83d7050e033c3018ecd0f924adc0e489b322d10f5e0e38efd0436085c00c802707ae0b944da8379056250b44e449b5842e) (q (ReplayFast.packedGroup 6 0x35f42f384c10bc612bc08c8121017e55046b08515088a43d445784c682f708046be85e70982290c0fd8b85027e05840a99301104a209c34e88dd02f632cc6b085070a1655046bb810f0e3612f246fc531259915de69781b307ca59c49be447384021f9c2398577018a35a246dc4b9261115de23982012ce911ce26085770f3213043019673040207ec3f38a351af24b243e4875d0eda1b3423981bb0242030c46f938d0dfe35cc2c785d70d7213f2239c7e719f21ddc5c0838d02d235e42d496671a5620c441981b307ca1a7446a882711b64df4b108793031a35742838472946b08043cc86030fce28d491b87c92c021b3446f56758fce4d463cc86031d9a1f245168a2b26a115de3b781650aee1f12b39c2010fce1f84612935d1b0d59c628a850b1ac235dc97585dd123d236e2f385a90a2a183c46c88db245a1a74b128b7d2982349ab37c325027959b67a890d3049a4442b35d4370d4959a61d49016accf33e49d88d2a89f713ec3ec56658e0e57ea51ac799146a28cc9aa56638376534ab30c291201d597e01a8659044d59761c3839316c5547e062951eacb7220c47e5357911a2142952c57326ae4a92b2ccf052981070e0a881c2acaf05b41f181dcacab20f411352f18bea4bc2b1ac31b2c69594e129918e881f103c20a9020aca31044827564f88c61424241564d880647dab25c2df2c9301ac12356478cd619a42b856458c6a1bf2b21c6410df959060b483c103ad58fe030802eac7b05a40b68b68a41b11b4906554b96322bfc2228b068387070caa5563b87220e1c61d555789aa4f3a917d22f03b554be300952e8acf17f42b3491d923a555c55d46218632188496256398cbe4b12b1bc5f7257d58d61fe945cac67029c25f55dd888a57749e456319c021c6c29685d10ba613f42ca87d6a79314249e4562f9eaa57eab16c44f07ad58ae2c785e2ac530e4ca2053e188aa5452447d3e1111d589e1f18cecabbb5774b105625888a5882b11c4b12c1958862d185eb0ac9587e3cc9354ac3b490c984561ba436178ab0cc71d0e4e372a707ce9d1cfe03e4707561785460372b0ac28727010ffe3bf83ff27b1584e3b687690c91547e9af80c32a3d57e62dc95f8a4371e9490d9611878a1b2636484beac1f14348ff458181a612c42f7860903660f843cb81db0afe20c42c088ccac1b1434277536b8a2e12c49b5560b8b221f5aa14c40328514b562d992d4ac133acc74482991d7d246621f8918ac0f203c08156058886538ab01c5b3290256f2b00c7991ae628bc5189354abff1e644a5894f26aa2bca9aec77f26b957f605d817ea45f48bc0804e018e3614b4a0c8e010c2515fe304857eabf71dfc3eb457f8962034c286938f03ae15fc4668830abf3149c30955f7915a110c262533d88c64cf2afac6610d4557ce38e82dc811712c404555f1900e02129aac60326a94d469a69350abdf059492155ed869219a4a925355a6aa54eaaf5c76d0ed23d52af4c3a12431490e3b89242abcf50e435455e58a5647e2af1c79928bd57862038caaabbf4b4c22555dda5f6230aaedc229048d576631886390d49575e31886390d455756ad182fb27420b8aa8ec39f2a39574e1818436aba318cc31d86a4ab9f16f404b55cd87f2027254bcb3f00fa2a5a9e0c0512781572e8ce936f1e61572639587d69dd73bac22b55c7840a10daae2c875293937fe0dd86030f3e3cac2138dff259d4d2600e81b926914b2e31692caab33127c355543f8a5650fa4d8c9b1068515de2fe8577248a56649d355c38c66190437f55c181da01caadfd1c9230a0a5486e55bd8b664b549ab94e2ab77072c2f155b98d7e0a12adbd19722ca0a5485a556b8b1616341be4c3387e255ac30b4b6196c20e541c68c32a4f3124c93c55b5865e0f1aad9c1bb2b631e941e255af861210da5b0cb3f07162d82ad6c0d309dd56ae0308092ab4f569c82455a98c5a18f43b955a79f56061477255a5847e0dfaad1c29f01b9565eacb9590ab4305a49fb436d86de0db42cd555d8bfa0cecaae559f8efe1f72acecb4d0152178cacdc7a305095666334866b0aed565e317863d0df556561e78b6e919f1824467559387e226d206ec0a9019d036606c80dcaabb4914aae55918cd21dca5a5c71b1695563e9a78c82ab1b11b4282534fa69e2a82ac5c7990f91562638f80e10a01561e13d82daab0b1d7c26540fd902a03f2ac1c0af05c15606076802ea6f317f42bb4b4b923e2d2c2ee84bb0d424de2abfc3f123ed53ee1f294faaafb17442ef81d2aaf72b9c5508c46aaf3080498a55778dbe19229acc1b726b1554eaa99150aaeb0c0c21955738e361e649aa87d6aae31b3c264447388861a442394133836a477c0f380a5026555be01f84a4aadb4dd43fe84a6aad7162c9c952f583fa056497a55698b7a00fc216837f0236559e03280969127238c28c8892aacb05642db953d191654c490055638a0214142328550a4371e9490d83c4aac32aec03d8c60aabf0e34980555da4ca15daaadc2170681556628a8afaaa5b16dca96492d8b72149c496551f8bee547aaabc91d05d60de2314c62912094e3e25880d303ae4e3c27755558bee1e643e492c90dc61bd43b493091eaa1f5aa8fc403273216449c943ab87c205a4a6081af075547ee3678d52a31b17dc2d9951e984b101c6125041a08240fc1d3900c8aeb) (ReplayFast.packedGroup 6 0x44fc1469174a0ff146c5794d498dda14d42714d4188c2211a689c21d2ab5149607085251a1b12dc2804d05903a226a680c55d0ab60caa67ec2eb192d2da62898d0893d312dc4f449ed896e27b2073c0e72b0128d612082e09403225c476482b82a64d6222ad3af0b0613ca0bdc4b70a3e4f52028c7e702f6180c22a882b147a28ec3cc805125be1f24334872388061c82193c4b70e460c9a028c17b08aa1f9c415879900a22bcc2d48d2b036628046b485e70a3222bc3078d7311b248b4b33877f1469280622a80510fce20ac579817b16d235cc2898a0096d31e6451d8a3d0c061f2437986e1261228d639387d694031e6451d8a3d0c0616a40698cd5098d236e41a922d25f62364a4a84ee91970cc421744f18a461c7c3a1445582f61e6422a81bb29da534c9aa445582f61e643f3882b08aa283c508935488ab20ac278845502f61f9c2d493510bce146430788d9245a4ec4a9d86030efe280c500957319e920aea75817a89e305eca75817b0fce20ac46544c78fae1f6438383dd098e076c2e285cb0c1e4ee427848cb9422283cb0f482b88aa16a40d9882b115f144c2f3860f11b248b460e88ae905759d40bd445582f653ac0bd80510fce57fa0bdc0510fce1f842d4817b1b0e2c8c0fe8bab02d211546a9957f0e0e12ac3938dd28c1b179c9df44558fc205ec3f38d8703fa2eac0288b23036611546e9860d1066209c0b4882a8c1b4ec4a608d1d07ba1832415caa1190d1836393959e8b8712dc28f872727a911560b487e10b52144c06981d7106a48b497d88d921ea183c6ef85c30bce41fc6e184e71b4d0c9e32487a7064d05ee0bd942b08a912ae28980d30956131c46c81d70a2b1714307447386b220ac0ee445582f601c402887e70fc216a430581d515ee083494e8cfd02da11546b685e70a32183c46c84ab1aee1c6cb2644558f4a06ec30084551aee12dcb15884688ab18040388cfd02da290c3d281bb0a26034c25588d908e6183c6be85c30aae0f5c9c885e308aa236a255c0d3245a30740ee948f275d05ee02887e102f607f425585e70b52145430645c18efe0fd43ee45158bce06cc28a85190c1e23649168c1d27621704457c4b10f0b034c9db45158bce25b44b887850a2a142c57f84af16211e1630788d9245a4d749d88ad68c1b2b9c5ba851902d24ffc62345c18b8205a4b1e8b990efe0fd4a0a45c183ae076406883dd26ba343438d809d0fb616542ee8504895f1c6c5a5891f08525162255d35d095605ec0fe80510fc258f4257817b03fa01443f088250b8234345888d4517324ec40b288330bf2209ca268d9a8b831f84028817b03fa2094306963d0b52170406987850eea139c4578d0119e2171c9fc48af81a622bc5ba8d3700f6118c9d19372915f16a49d885c7115e4ec44198827071a2a8495d813f0bf231923c2c7e100a205ec0fe963d104a18342e080d30b52139c4658d0116d233c403d81b303ae59043c285c69197034c273817b03fa1f842d488cb16ea0e3469b807b2679232e06985a9276220d491692fb11b2525c2bbc7070aed22be2738b8c8b8316a43048ae715ae4ec43bb8165245a20e42fc88d915fe183c23185c11195183630688ae904b211c2ca8824915f16a45888d451732146c0d98d9b0bf234341f2838d027e4a32306c5130a1e2bfc273c1650bf112ae9ae84aa898f20d491692fb11b2525a255c17b03fa01443f0963d095612be5838d41172a34149d88833104e2a8463744ab8fc205ec0fe963d00a212ac56b8b691a26179425793ff187512be289851b1a1a50bc68044ab8fc205ec0fe963d00a2131c3ca88af0b2a211c25587770fc216a430684e7095d22be0bd81fd00a21f844578825095712ac1c68a3515ce35242f29507188d28d60d993b107ca4df44198b19104e2a8463e48af8f2a1ddc3f085a90c1a139c41284af895e2e62412c71b0aef0fe43ee44e78c12144c5738b1903664ec42a988311066232427388cc898f1f840bd81fd2c7a0144a9c8595108e131c255cb7507ca12aa263c595108e01443f084c70aee2092423c4b70a464b32412cd4529f637222bbc38d0b5215dc58c8d4901a606ccb20807918f915de87a88d911ba48b441393b12af5131e2ca80510fc2141c2639361095d131e28380510fc2144c287896d15fe25c42ca85910b1618040e485e30972134498486a1094512be5888d45276220cc4138aa118ed12ae5ba8a9f17422e640d9851326f905ee02887e70fc216a430581d515ee0834697817b1ada14642f3860f11b248b49d884aa82f71f843f3817b09574d7467e44738bca43d448a85131ac250bc6bb417b83661f843f38a43253a16a4304816d0eee4ec41f28833245a056446c817b1afa16dca9685f924861dac6b08f1d122a146c2e085c7119235dc2308523265d05ee304855326fa2324283851308c24d846bb40518fce1f84100847300a203146b64051ace61f840fd847304021f9c67e8d8714862e1494e80510aae17f40bd81bb0f4a53842f187790b16059492193091e3a048408f86bd0e8505ee2f38d2f276248b446c9671196501462f384c1040259cc3f387e108e633f43bb81fb170a0e34b1e8d87253a16a43048d7d0aa615dc0dd87a529c2162c2c8859502f612bc2e888df1aee142c87a884711b201d446384631ac2150caa084a509560144af444af8402))))) (q (q (q (ReplayFast.packedGroup 6 0x3ec4a4d90bca5af20ec42188d125a611248da913522061ad496b56838072526e2b1844c8fa3046c01f8683297e04a4186875708061f44b41949b012e1aa400f866312e9526e3ab86a129360cac1a39685260255ec9b69687ac5a1dcab42d5732c5a3b343b956838b221b2c2e884b927011d5e3a78757068d5a061b49416acff56ac0308cb101e1533e08d803f01520a7c15c80dd0c020ad4b3f8285169a552424f94ceacff18040dd967f033606740e9567f8136127c24c945909c559f60d184a1013559ee0988148acf3126c35556778e960c5a32ec65d0072089ab3ac0a1113a0354406885aace7194c11356718496089ab33c85110ba09d611c800904e959562f081eaac5f57ac9234f2b84023cacabc418b870a062ab15c6650d514b6e2d792daac3b16f448c802f011e1292b0dc5e70a3232ca43cc3f710f153562cb858929a958061fd81c6abff13042af8445279e3b7aaf4c20924554f6e0d493db03495596a9e84532ac952360ad81fd29191b5e14886d6ab071cdc35552818262158c3a5814925021d92226c1491a0a1132ac0c131028955ee014801b019d55ce0138019019d556e33793a6aa7f12ec282553798fe54c664287e1190d53ee68d924f8fc234528f3d1e7249d534e20281c1272647dc2cc82d103d504d60d681a900c2010409a5497a79a0deaa4ac203241d04ce0e68132a91f1944481944d8892225c4245423833a024a9fcc65f2ca94f0e7f68289201d4efe3d2961aa777560c142518b84a2462a71fce3f0bc54ebe0da84b4a73306d49d081e2a72b17dc309535ba12242cc12a9072a49f3f9c7f5826b1fe948c60da81e6a3cf479c130825d208d479e8148265203d41fe30193aa828f493c0a34785983a48b43c24d478cc21aa20eec8d903b9342e2fb82050c2d2e7e0f991de966711f42244a6d852623e24dbd07f1afd016602c8344925f06cc1f081da8afb03b49fc45158efe1c9c9ad44f3a56658ba0eec1dd03b615f428a445585da508a0ebc0d3245a30749dc83dd0fba1c1c22a405d80a2075c02e851309e51716984953a80bb075c028805d09e74d146e8405d83ae1e642e281b3125e0144069805d2772076c46c844f21ea13ccb1693451bb913ce9a28da480bb07f402883dd07ca0f8402e8cfa83af24bc0fe805103ae144c27941d7925e07f402881d709e735d43f28dd483af17140d9892f03fa014406981d72772076c46c844f21ea523c3f2944c83af171449781fd00a20f846c485e903ae43d448a948e83af0f841f28cfb0efe0f7406988d9245a30740eb8583277613ca2e2c92f03be01446a1851301a626dc53693b911b243d46a3962d1a6a245422785c503b529b61ee8cab1aa126de0ef81fd00a234b43f28d5483af06cc0eb8901246124be0aa8051172e144c0ef8b730c160754079820d125e1e8c4db83f9013a2ea24dbc1b300a2262c4c4858b0efe4c245b3816d07ca4df4af78b9e925f0554028860b03aa03cc10688a31751055630581d501e6060c10694eb02a9238e0dd953691b716b44db48a387f22cca412c1072a7d171e2de95308b8708648f344e78c064e62257c5110b8d121e2889394864f168424341898a12228a0aac1890b8606241938051095e055427385131ba1139e91688d91966139c9df415580a20c9c257922d11b220cc41381890b5605a40ea860b01e6083429a81550c1e144c5378a6d07f22ccc38e8303013a1e8c3a186e9261105562d585e9277e2a340aa44af836605a407981d511c5062619385ab02d2075430580f3041a014446d8825095e24bc419922d104e236465985e9277e2a346d4807b031204fc1fc87270fb61f743d19350925f12dc0d981692982075c1ee80d12929236e0d9816901e6075446d88e383ae238c91348dba45a236446d8d991baa17a448a48dba45a23642d5851311b632cc2f48da891c706cc9d881d701a64d7468544af8a363692193c5ab03aa182c079820d03be01446aa85e9064e12bc6a188e30a264f0a257ca23144212bc6a848e38b5605a46a180d30a26077430783dd11b230749d787070fba1dfc67793eb18890c9e0b481d50c1603cc10681df00a234d4193851b122a24bc4718d43102e12dc07f80d107f252563938c3fa7521f72003c09b000d113e2d388da82ab113c22985f90b6a02f409f8155123221bc0c448db8a36034c46d457b89721b2a255c079187d0c9e69a807b16e5077e02884ab03f615ec0ef93451641077e0dd857b0f3e534c3008051268a53b437987c90dc24c243eb870703be0c9c6e8548f9af658b46af457b80a212ac0fe94291bd21f946c241df8fb20f740698513098e15f42bd93910b96077aa26cde12c5a36a246dc46311b5505628993b8925f144c06985a7122a118c46c88db183a24ba9ecc40327b1317623591fc956f2adc03d8c5ca7ff2af403d8c62895703140dd860100a2182c0ea820d0f4a2214abf85910e0e178c25b871d16422ea40b485ab095637429fcc4b72b194efe2f485e51bc1063603c838903194ee660e922d01a64b860ee81db0b064b829dbc16903b928d6332874082af0ff451a8156a71b16f4a7853618f32180c9aa87c9004e0064a1653018d424c029acc0492c2d4d462c595212c394cf656793b115b14c0634f8648896b156425a528d85d6040202cc0590681490e2898d58a0ff41fc6ae513fa392) (ReplayFast.packedGroup 6 0xe048ef8167036a58745b2950710f22da206bc167140e282406b936715a603945b49506aca307c40b141f9836a281c50483f703f159162c69442ac4f22c40d6561dac3a346c3f094eb1a395876a6f8d14abbf1f9c67c55c98cce59aaae2c21d04320dda599c651166555c60e087a5080a0f1213ac67d0d6a09d2487d27d24a648cc311890ea4bf497c83b825b2cd9497e10f82672cd945160f6920a9f37497c11c4ec79d8e11f47cd4f13a28a11f478950cd88fa4332ab4d00920420a3c7f346fb8cc21bea911c40b01de1f7c2ee85e10a0a165c0f5442d9b0a1f846c343eb86360fac91183bf056610b222fcb4d0d7e117c1424b1583fa2c52a9ec3e307c233ba1e4c21d04360f22a7eca8b29471f8c543491d923a229c62982e915e551162058cb0a81317bcab853f187c2589a041c89f1012020a056c0ad036a03c2990c4d5092a4b0ea9e8458a51318acb224ea98432086c16e418b8b5e062a66ac07b07552c6608f810b03c52c5e58b9447288a446258bd09321860a348414b1582ea0e7c99092f50b1655a21e0c0790b4a0f04a604b1382b2499c1a04af98f222be2584c26304ae41d2580c7992b892be63c591c495df0fd43bf859b0bb21f62193c445064d2b7e37393f0958b07dc7ed4aa7834206542cd4925833624924accc41188a1f9c61e492580820444ad547878b5a1444448882726361e1c96d47cd8f3217d492387c90f9a2492058c7990c0606d40f9886b0b0e162c2c687d70162482a484c5f7040618520fcc1f90bee4b0a2bbc57725122bbc1f6928915de24242198303162924269448aef12122c5c9448aef038e1f8458c4577a9462c4c9448aef0aee0fe44abc2fb29a124261028b128aef528c589928915de15dc68547bd87ee55d22bbd28915de528c5898577163217d4a0489090f7a2c02484c57719aa2c623ded4a3162616e42c5895712b215dc58c85f509821ef45848799248e48e43e487690eda24aa3dec4c109ca152c3cc95c90f9115de56294a316262b7c9448aef0f2e0f3c58b8b1528ae2a9c30481b3040a17dc68593632816506430c858b15f22c0458486cf0bde12c42bb88b3121223343de8ead0f121cd47544577a5122bbc2bb93c8a94753f458a539f87f607c40da939f2587074c099c161026504d61fd81f502e2528c0f492c30b1604d2a7ec95912ae587c58c87e1162d53461028432a99f4d343969238a513533c9448b14a99f533c58c5327a48e17d43cf87c90cd24bdc99391f6a99f1f8c58b54438bee533a204c4092885533e0f98616a93707cc435544382fa2e7a97cc79f03764be29c2c1b5256d4be695b907ea5af180ca7e4cd599aa1c7458a4cd58f32255c4ac860319aa48e2947d30924714a264ac89572c3d474e29c93848fe71fcc42d4c1b8dd21922208c5f1183656f2207d6510822103c81f517785e2219493d9158a2970fb414248558c3e189c42a92c4a1bf15642ad85d70bb253423f8c65b0fe12a5e54b8ab7956e01fc03c8af8952f2a5c5c350118cca11727f0c6b322ed3f7e261847908913f7692988f89fb716ec30d4fb58cb200e47da88f49f9f0a1c37f47f18ac61adc3f887669f97158c35b87f10ec51476274851c9f8b1ceca1c86aa9f6f1d2c098928886cf16341b38fb69f7f1ec43b043af9f7a413c1d283af201d188642b923b10da18827dec3a5075240427ddc6b304ed3ede007824700de166a7dac8430ac6577a7d8c7b10ac6377a7d6d23d2589051616082c302893e7e94e8f9d94722a0c3f18a7e9eff1264b154f63a5f2089a7b0c4c1019d20866ad85111ae11f4600e8015012d1b5e24f8742828b5a04341814510961cdc16e840317790d9681082492001051e00e8015012505161b2858b028e0fe41d0819b033a1b5c0a2849f1ec21a8430d8c2b2a6d05160a383650dae0fe424c83a1028e1b5c24f968105ba02a410d803f1ec218b4318961d080604bc1428287028e051436bc03f06ca1a0c35486ab0c5e199c33184030e8604741a38097003e0caa0a2c19d03065a040a38471093e3d8432586670cc61b5c3e8814500763e7a0a2c1451f6a3ec47ce8fb6828b051441087f9113e112c2b190df21ba1fdc86347d1807a4b144208845103a1fe40a287d104923f247e687f71f9d1f467dc8fbd0fee3efa36bc6670fa23fc401c86d69ec31a0c94747d18c96199c7f892c5108220740a286d79f9609247dd414786ca5a043418425299e0e840c1819b033a1f4414382a905fe48243ab86ab0d4a11c424f84990c96198c2018347065604bc36b8f631ec23f4c0a391b5217a3e3ca219134828f10e42619137237e3e448828fd50ac6028402d81469ec33eb47bf92c5107621044229253103a1fe40a28f6109861fdc7ef4f619ec23f1444e8fdc9eff3dfc7cec4c31fe53d8e0c18ff71fb64b1441d884124a620740a28fc71fc222747b146d7a5ae1b5c7ce90d121ba3ed42b1803b08993e768a58f9d1fb700e401e8fda9f3b4b1441d884324a64b4c2248f9d113a474a8a5cfc722925a0c8aa46d79f5a526c9628843108a4b4c3fc84490dae1fdc8a546d78f6e1b5aa4dcfad1f6e3dfe8438f7f01425a227dbc44925a623fc3fb90df29363eda7d6c0032d0a5a2401d91f51f595a268fa9086ad0b000c01c803d23ea3f1296bd2d71fa75a1401c803d1fa55a167d8803b21794b5e96b92c5218e)) (q (ReplayFast.packedGroup 6 0x3344a1793ef0f325224453923313ea27dc9aa8ce2a913109c0e3542fac5e229c0fe8b5b0fc22d5a9f7cb5d29f607f445353eb8a324faa668d4890306223c1d0842706f20e040e396931932339c67185e927de05ac9f5943d0a32144c65f8cc7285e3342b49d489111e060c1d08427038e1f8402881f1179952260c1888f07421034008842b084e53440b289eb19ba27bca44488f984a5a4a211c88f08455a4eb49839b114d590603c81b32c815a4e9ae9688ad234d7cb44568f99a61f8c668568d8a7249c2b45cbcb0fc62f32b44cce50fc6338ab3dc203262d59de453928bac5e4a2ca7d562f8fca1f8c66f54fb99c21f9c67353898bce183a945d23313ea27dcb0f8ce2a493141c3a152338fce33744c8c9ef13d6587a4c7c98f1322587a43cd2470ed21d743cc85f50f9258bc9aa923916b221e4650858b0b2a1df492a83ab252e47a4418883300ea2b24662869d11aa01ecb1094ef271232f2865d4431799432633087290df924c635c872d1261406e35c872d0dfd1a9e24986a6a027135493c4fcb8cca4e9a7cdc67b04b2016c7cd4761830a00cc04340058ec2001414994fb0d9a0a1cab4923f20a13efe2cd83692bb5341633d8d048ec719dc3b14fa38cf6096c682c699219248ca48dc04b25164e02041c055006e195c23c8fdf01ee020a489c213014201543f4444d8ac6195c09892810d9e1132472c8d10e191fb644a926929891d9612d87648ecf00fc08d80a5104a0b14b35817b019d1d9633d847d0cae1d8e86589028ec31b34a7d956900920014149828d2042195c143925924ce415482d87611f4e00ec3b2903f065a40cc3a5876308e21e247e547638f121d2c01d85630cae1d9c3b1847d12363b6c3fa811b2cf6060c04d4765a0b6158c3c6876708e211f476d811b0ec91d9e01d86570d6e3f2c969862511e61a523b2d05b0f1a025c04d80652a5a400412c8c7a8ec30a4c146902124ce416c143925920aa0ce4199903f20661d84238847d1db6046c0ac809a8ec31e34149828d2042195c3b0869b0d2a096433b9001057e41623b0c74b0f1a195c47688e51f7d0016a7d82871fca1d9c2388d0520260014806900f053240243b283391f450016a7d8fe50ece11c468290130cae5a1480d8287201e012492c82990f7608c480b90090c561e343b28fa30666402c3a587611226246c93e926925a649247fc87ed0892001401b96771da60d2ca0947eda9f63f943b384711a0a404c32b968520360a1c92c90170f1a403c3dd8049053240243b28fa30666402c3a587610fda23c426084c3202a1a6c091826f019e3b4c0ac81468ecb496480b803b0ec95a16143926a8d6f00ec35b4d05a9f63f9444dc287247d1d9ea7d8fe5050e1d9c92c90168ecf341476994fb1fca0a1c91f90130d9a11f43b3833f20360ce4807900d0f7609bc3e28c648ecf341476994fb1fca0a1c91f901308fa00dcb428fa30ecb48fc809865724ce406c2b186b711361fb480787bb0ece1d943c6874b201a0cb48054d059a0a5a168048299201d3416a7d8fe5050e010ca5e86710ce6406c809811b0fa2026c067818302b213047d184cf899e00ec2b18d04acc31cc4b30568380c6065c049566b858259fab30c14505c5439e127867b00b6439ab28cf27093254b404d5625892a58769618094abbf11c426a93a6a98b04c4a6255699fca3fdc1498feca48b012c22d9245122d5296a5294fb85365982a52d019051e415a1d6c7370759526ea6f8550a7f34fe447654598f124fc633d8f9aa78723b441e9672a70b4e14826879120d14e163c58789208d4b8631e8702a4e7417c908d2112ad20a2c9e14d059a0a0532927c4710129484682f90091fca0a5480751e58e021bfc301879d014d417e7758fdb850e472a775ceeb1fb6406414590569fb70a64146900e9dd740248158293204134762b1803b1f6d346e0ff8fda9a1322cc41892e09a0716d404d4cfd807e025267cc07b0a2203fa676c8750d5120de1f08387106e4ec221ac3f90869325e30195e288ab529422a4c3f9d021eec7444c3787c60f94695475b8f361d6a5e8c08d268d2d963938ad3a8b230fa081c2ed020528262d6875f2841281e39387da81af346c06b8cf910f2537c7754879986e162c43c8d1d140e2f44a4d8d08940f035c67c8b651a062b4c61b8d1b07261de43be88791a3a1e642c88603140e282496487c92c26479468a8c9719fa33b49f883cb10b3108c42c92549a2b180c0dd927320fd340e61b858b10f234746818d15040621aa775c7e71a29343e03d92db0842040a61bcc371a133454681cd1b01ae577a67fc6030f3202c49c287c8986f21e468e8a0714121e64b1787d68d871b0c25f4b6982d20e3c1e0487981ae33e43f18d1a81af53ac68e80d729f507e61fc843081af07e456982010bee484468d8cff01ae3474a2794951a063bac6878445186e1aac349905e81af07e456982010bee484467f8d1b01ae2f4461980e519da343ca2794e50aa617b43af8d031a12589425888cf117907e61fc81f9038e34720fcd61d16ca03cc68d924f0bee081430c8617273a10cc2c3858b0b1a33fc03d8c371f8a026c0b3c6931dc50396102920e81af07c41fb91df246207e468a961d16ca281c50496510862343c1c085e5186e035c07280bf15a503965048a0707ee59440f88431186e07e468a8d0f0bca) (q (ReplayFast.packedGroup 6 0x1ec2d68169090a1e44243418f8bd62c9a027c4af119217249fb4011809e229c43c96890e3a013c453887900225a24b18968f13c24c140c786190c26162c2dd89e30906208c22b8cbf0a2201ec0f9968b01a6121c0eb84212c0d120e0088879009e5a444534457802221e402788a72d12278498287e31982063c30985bb13c60e4c30c96312d1e121c0f98bcc831f004443c804f114e5a244f093052c625a3c28385450a72208c4e9818f0c22115c3f18cc11282278c1c984872195115e00889d1009e229c43c80112d1258c4b479305197e118c2d7807b08ae110c2228cd90ae604fc9d294432d15115e03d85af009e229c43c80112d1258c4b4784630906228460e936b03e65a2a0c7c04f114e21e400896892c625a3c29c89d309621514411850713c24c14907922b0c2e162c2c6859d27b2278c0c78ce719b232fc651844508c601ec2c084832d1622849058c1d01a258320c7c011241e274c02788a710f2063c3f1839308ad278e02788a710f22d6c3f18b5c93c317dc008445788ae336c2228cc093a7013c4538879198e1f8c6644823809e229c43c8acb0fc62b32243c0d30a22118c0b493a325b50de60b493b1035e4b6a027c011009e063c10295d2809f338c4e9801128ae2f240278ac913c232f41bc8b5902d24b6c411922d183a121c66794110b16342a4f0c01113bf16e46854379997a00444e9818f041257a4a9485f319ae33142228456809f0044105944f28a2483c6628cbd19ae11141bc8b590d56063c008820b289e5144907804f13a627f48ce404f809e4dbc0d243798022082ca288cbd241e335ca278cc5088a274c0c783790d5627f403f95ca88af410c9ef84570cca4e124e9c011040a277c00889e10b762d6c4e9818f13c632641c4837893c716342c583f51eae567a4f0cd0b0021277e4ef818f13c253d406b49e18022277c1c694df16b1277e18189d293bb162c3eb49d3802208140c7843693a3537c5ad498f8be657a24a0d4df002121e65aa8799002217d443c929726be080c2c5944f260e48e243cc01110f224fea21858719fd21e643c8acb1796250449f8cbe9283004499c8ce2927f0044a6f8b5b02d224fc65192551066209c96d8385184a326249fc01113ee27d44c748798022537c43c893f128227c44f98b5915922f2403d83ab1942263e2019326928321e400885f51c0227844f1961e927f00442fa893f2672380465b493f802232f4afc8cce90f300444a0898f127e274465e8ac115923314258801129be2d640b489f313e21e6428693910b221dfc27394f710f2335a4e8c0112672277c4ee961e927f034c49f498f97924ce45df4941928224fc069898f179125064e8893f9592250449f961e93a316b461289d101ae2f243bb89d32cad274661285ad131e1444231801129be1e644e8883525f64dac27785cb27c6162c3ba92e9095e05a45a849d1acae27424e9c16d095d2646010802701e23aa2227c5d30d9506b60fe81ac83bb034c227941503b91816100843683cb3c6478082491de10046008928b16a9058e91e8224826b142c9be40119322058c0f2801129f6229a008cce5081a157c09a801113a62794566935d193618143bb8ce693cb10342af81350022063c98a4135a6ba326c4fc89fb031e04d45e68ce70eee18145488acc8c0b1814a148ca48c0b05b42cf85530c0a0f940d993b126fa20cc28985191192334c6a08cc882c707944f28ce703ca27944c887e7114e336c4fc89fb13ce058c5e649e793ca07944c88ce50fce229c0c780512ba527964c8818f0f3250043b78cd913ce27943f388a719ae58045e2860300a21f24a6784368903120445a4b33806e2cca4c8c99119b92d56a7588a696a71c4c365499183ca2644670437f87ea0dfa5a7d0ff04c243b25a4cb091e052a46103931493d71804271443582b2344a0f2c9eb0fca229c0f28183031e2a44181942f086927ae0f2818f19ba58bc453830303fa10d20f2c1e526ba33749ae942483cb063c0f287e50fc2229c1fc8c2919c5079666e8b57192a07945e38c9d13d5079638e840b249a1f6c2cc962f0bc207940f888a693d750a464f8b57192a27bc4f5818f03660f9466f962f0b62229c1fc8303086a00449779440964f11140c44ac39fc609848014ab784be3f8a027c04f08b106360b5818c82c707c41fb8162831f063ca758ab693a71ef45e6418f831e59da4e8c9d313a2587a55bccd107f22adcaba8ce4956f063c1fc8cd12aea2a4667187e119b9223e0f481e70b321784a2a45858a524f520c7c88f031e1034a6f83a0831f33444478379114e537c2fb8d0b273a18640c7967913fa1614a27809b16b24cec7714585a41e335c2fb939d197a27f430c94df279e0de45ac8cc500fe48ca0c7c5f70c32141c685859d0b1a162c9ce94df241e0de4a058ca92832026c55b818f1692324c6478c91267657fa0c7c3790b0a336465c8bc50eee063a2c2c09b06f2154c54887770b0a2d3c0c78b268b0b1ddc1bc816b267616145a98ac3196e2a840eb882296a71ddc1bc818f8d26063a2c2cbbf17861a4c2c24ab7836a4e6402381d295232d6c65f8cc700fe57fa0c7c09b06f205b40c78b55156e332c6f68584831f330c5488b53031e1212661c55300fe1614aff8cc2a46711147a5811d013533466689233040a229a919ccd1111e10340ff83a099a3) (ReplayFast.packedGroup 6 0x5f409a85b529d626aa2dac4570fc2268c102940b0b6a266a2f2c7e1134516d63d5893b12e610f400d86430c62008c2f28a69133202544cf8773088a01ec3af8f4e88af4d7c4d194eb08471f844d5438782fa04d40fbc1f10f79076e89b911d052a42220c3d457026905f64d38135194e16641fd81f10fba115c219413583ee108c09a81db030e25541c385b501e621bc0ea83e112f24e340be497981a624bc41c81b307c2181c21e843f0b72253c0ff89870efe16c41d581692c5201d409f84a529c6141c2998a7514be154c2f584b10b9a1e549c8494f8bee4e722dac1f7084616d40ed438783ee108c09a81db030e255443785b5087a10fc069892f1066235406b8a7d0eee0e1c3f185b929be2a2c4c387990b620eac96480750eba4cc4254486f83ee108c0ed89a714de29f22dac9652a2229f2211c187026a1f9c211813503b6061c43785fb130616d421e85430efe49444d183ab00ea3e7425392390c061e6439487c88b6b076c43785fb0846061c4a783e10b6a268a4a7c1db10de17ec211817d0b6b276c7ce417d83b605f42da8a73030e260c4af89a316d2271a0bec1871306257c09a839312aa00a4011877f02fa55444d1820d01e20f840698f6d06c63dc2437c423271a076a211c13503b6061c4aa81f708463bfc6108a05138e257c1769445134620dc7ce83cb0c06578c4f744238bf628144c1965d0846257c2a1843d087e1f8c5419431134654ec1d5858b10dd108e1ef87e3150650c464b89a313de06cc06983cb05d6108a2fdd5270bcb10f400d843f004616e429f8a30896b01d49c341f7826a1f9c0c34135830e17ec4aa81db14fe17944c581f714ee10f4220929d1122180c3cc94311a9212d44d48a6303620f840b481348bcb07dc53b8a7f0bca167c2de8a87184225ac289860f11b248b494e94f12862282c9d889a8915f034c91745fb83b617dc2fd41f783ee29fc2f885fba60a2a1a0fbc1f7087a0f5a0fbc60b087a11044c585ab253a22442fd8d4914c627aca1888d9135248b492a41db83ee076c0c38891950e1f9c53e453d870a4b6a0fbc1db14a6061c0ed81f729fa17dc3cc91eb0f9107de0fb8485881659145cf41f7a9be25544c389a724aa20cc41a8827102a259428889c083b7061c4aa801b0052008c0ed81f726be2934078848513fa325c0674485a9be14f4534950d0036008ca6f8095087a22444b589a90f86144403d816901a614e4763848491230e4c3f1801b0046537c04a843d12e229e450b8487135607cca058edf088a29923e1c46314c625ac4d48509149514f64c587e3131912be377801083ef076c0fb935f12a107de52a81db030e25543f18a5713fa02c464b8a471332004428683e10366034c175922e83bb05949bc41db830e076c0fb87e728623e720edc18712aa076c29e8955030e181c32186470c7218c43f38f9d14a2268c2d6846303665784a9d8a050b161dd40b68cad106623242a98a730ede1f0a0edc1dd0fce3e7452889a30f3216b4231851107c206cc06981db27c61dd43bf9505095d077653f89a914aa144c1f081dc8a7b29fc4d4896b14aa4a742d381b30a7a298c4f588d9245a57846568a0a83ef29c453f418792aa10f400d86390c62008c52089b91406253c4578a671452025c35485110d2601f45d78f511e9622a444887fb11ba28f40c38a39148a24520c3c43d0a7253a490794e303ee04fc4bc8395030d299e4578a0314ce28f2537c5b92885299e537843d003610fc01185b90a7e2b14518c093094922be4ca81b31406253c520895514ce28e42d4929d147a22bc5184a67948226e4501894f12aa034c5338a2d8b620e54b204a03940628e49af8a3c9407255451e8a41152226545648a29253a118c2d4853d0f3228b44f588d9245a30749d893b52cca280a564ca91132a26e452095090a8625e40288395253a14f4516850b208a57841d04a91a66e4a72538d431253929bea18929d147129162f49431148929aea71833f2a2929a62d9952094cf537c4bc4a4da886162c9264a4b836605a49c74a31a68a28b250bc98d00f6295a4fdd04f1f7a40d2466c3f9263915e62f384b10a26181c0d980d31a1222bc2bc88cc919f1424467457f82d215fa467c5ef0aa611142d088cf115622f426285658f6215924fbc9550052008c079851301a6077402e80f121ea3dd4526853514e927ae2859388938305a40698d0e933b10f422089ea92fb17dc0dd84b492ab2704518895513f629a24aac5f713ee25f44e08a3114de1f8c5388a6b29da50c49af9305142e26744aa8cd5149527f629c936c93ef27dc4e08a3113f71f9c53749f98b6e15ca411c20510452706a758a7114de1f8453494eb14e229bc21e918d14ce1d7c32186310ee617dc102801b0c72008ca6f897d273a292c4e086a901321a4c03f8f5a93ef537c53449f5a94a55a20bec17d2aa11c462ec859a8e1f1ac432c86d3247a42a2311c70f0c461c423e1c5fb0f8615c421e864893e71bacabb49f18bea184a4f3c88d10b9279693a929e93c7193c23e86b693c3135496149d39da63b5c1d48eda89df118c22284b12c9e4cac27749d186764c4c11848e9842219f447449419de6094c83a48a18496458a43cc5e3099a4e023adc7690eb5208e2fb8c328b9311147a4417182e24512241c0ef25f9115e16282c324610fae1cd83ea83af)))) (q (q (ReplayFast.packedGroup 6 0x11c43c693cb1cf12996532855714cd002e2ab800b14cf197c32c8e6f0ffa39d2005c00b109220f4532d6710072295670f823b839a38c2005ce6d06a2092c2ab800b24d220ec52a91e1047639cc30e9671007a00d47378a579e4e37c252ac24b0aae000402b96712ce637c432f8e731e4e39ba005ce6d06a2092c40f8e6d06a2092c3128a551cce0c5c005823494ab39b41a8824b043a08d402d80571c1237c4523c03f0ab21574052963e948b152c9128e70948328e472982931c8d28e614d828f1ce928c671381851bf128a671081851be528962c385e29447093450b451d81ee130c28e4a178cfa45649ab870c942b146c6c74a118b424c32506cc0f0fca305a505cd5b1abe01445ee4a059b521f946d047d58b2a1f5427e4a038fc636924fec7e3182527de2228de091f335ac6b387e11ad922ee11288a123650ee611a924b11f10ede1dc83b68a3b26fc23c8899117614724f7c77b1bf927ae23e8f5293b711f422547f180761fc21b3c59906cd1c8e3d28722939f00dca4748dd807a23724e5c65b1a391f0e2d787c293871e8c5a949c18bce4faa447c3fb111d10462d98410937f195c7ef49bd824a508a4bdc02912f526ae1468fe093530a945e0499f8d7243224cdc39f08691ade32d86b6933307f4a6a4995aa2600b2364c2af239502d605a86c8932753fc01641579d52055a122d5c5048926362e8921a92ff0c04aea497d8536539a4bdc027269125de2f58cba92e317d4a2f45f18be2580a48ac1652ab9115622a891492ab194c01c8951a8ee08824a4c185010d24ee30085fd122d237632f92bd044922de02587fd09be52149f348a18cb24762437d0b30f1242e2307d0b304b641ca2fdc25304a207922f2c5e50bf6426412a90d28bf7093c124917e8bcb4444878826120ed16d62da85e5116e09ac1348f068bcb16d478090ed04da43fa2dac5b50bca094c12a8f308bcb16d478c825b22c516d6128825904ae3c7a2d4c5b50b524d6c1288259213516d62da8b4f04ba099487945b5a0e641bc13590788b53092412788a088af142c58643eb8cb242a21c3c62f26a5082e8f18599255908263939222830f102c39380ef15a505f61c38a82826b0fb41808432805b183c0168457005a082c0c3813500a2548c0c38135005a08242f282090c86061c3188773041604d402881d512aa00a401180f107d616d40be43eb841621bc01181d5005203c41048187026a01442d4802d12aa10f41f585fb13d62374413893b12e229e44c68a0d01a6557c2b18f729277061c3f08135826a00b4a158a7c90df547443745e5ab261792437c86f005a0824318948d03fa006c0148159073e033ca9282a9086d21be01681fd2a5d1f0e288943a8c1f183c1048f9d026b04d4016460f84124a72211c01b00523d82104d4ed005b082c0c3802d12aa0824508842314361f8c50f8a2526724d7c3074423805a082450887e7030d08260c3802d0412286c3f094eb14490826211935f084608241058187005a2554307d4df142a252428881d712ed108e0168a1e8417061c01687c30846286c10585f7275e21bc50887990c1d21be105802d08461f0ca2b8a1a8f87082c3e1882383e24b923e1c7c3084653b47ce47c3841659141058405173d183e3f18a248847108c10545738ae20cfc2b945fb8fc22992211c1870fce108c94e93371479108e0c387e1005a108cb008a248847061cb00957f0e3a1792105c1870416268c01689930846268c33c87e71329082e0168993041653b44d5420b841626543f18186841700b44118992841316e421e801b087e008c9b1853f094a082c10480928bd309ac1328eee898f0a1c06e44578f4a11042ac81bb27e9061e0168a2328522a1a09ac7a512f9040e03c8102805b04d4a75802d026a17ec0c381f71351061e2fd802d030e29fc09a8955087a06cc2f4898b07ae131c22b8a7714160f940b6937c8bd300b4547818714fe17a44aa85ab0f86282c9d8922d11b2183c4f5851329f11f0e9ae85fa830f537c016898b030e17ee0168a86830f04d410285f7005a25540c3935f260a502c3e18a54898f144c287896b184229521c3c75f14e505f63f08970805b04d44aa86430c7218c40be802d10de24ec1c385f70bf60814534940b26be18643b985072af60c24ad7843307021aa426383dd12fe26644bd8951078305a41e0499988c61a4c4cc898d14ca292c4b849998ebe41a24bfc57712fe17360698a2c898f26f44e189bf1412273a1c3c93b098e2a0c3cb802d130621bc0be81b303aa04d44aa8607070e4cfc41c899914ba12c42f7857f0b9a257c10083f91c75266609a83a30c7e00a401180cd018a0a1407883030e3a25e61fc82de898f04d4a75897902fa01442d4802d03aa255431f86470fc2263450683e5071a4ec495d922d027e23644f58a650c0203140e989710bc2034c4fb851326a2131a4bcd35d10dd25ce9ee94ee90df21bc49d85e514f921be09a86430c6217dc1028a69273a575c437893b0ee641a45298693139524eea75813490df17dc1028619273a1d7443787c509b247ac2a5486f94ea1d7c54545e58fc22a2a016c13508ae0e8c0168643065607f41cf8159068a2c4c97945b581a63de222bc3f516290e1e1f2935d140905f61c385b502fa04d422b87bd1356537c2f247bd992e180c00d8559268a1e649c045b5870e) (q (ReplayFast.packedGroup 6 0x12a46f88557151e2a5a093c0991c3e164c2c38381035602646f881850016391c2ec85570b2248fc7378563167e095c56540998016391c10b8a47024e39a40058e470bb617642e783d3067e39e404c94bd297e18ac33683331ce639ac3e58e751cce0f1c3c687bb19123554008825907960e9472a8d891cda01941f9824687a7002c72382a91c3e38240938e690016391c2ed85d70aae163c2c994bd297e48fc3388e731cde39e42b1878d18f6096472a82bf29961414aa282bb1b8e04640f5857701a63022093c00b1c8e0cec73c83391c3e0264a5e923f0cda0cb47378e751cd6399c08bc7bb1395026600582a91c8d002e52a8e310132382401c83d31ce6002c5328e55049e19ec02d946d164d002e0058e69022e067404c8e0900720f4c7398e6504c200fc08c8b27107649f487c94c91ca902660938e31001639a408b819d00c20f4c04c4127801639a408b81271cf2018401c8557008a4f2c2388a7107a639cc3298e6504c22c9c4228a6711a62d5472a41278d4e28e4143803907a639cc32992c510864b4c08b89491cde1adc23b8e71024e38c24a4c117147215642ae8a671caa086403280c08d4f28e4143803907a639cc32992c5107649f43538e6f148a252472a4a6787a639cc33d824f022e011442288d3107649f42ab91411c12299c22e84710fed299e3198a4692930f4c739867b049e25248a08e089293045c0228948948b045c022800b1cd2019453c80928fef194c127867b0d311a9e51c828700720f4c7398653258a210c9698841103a045c2b186b708e21a9a1e9c23b07a6387a353c09b030605321e9c6a7022e002c73483d31ce2127c53c809a87a71a9c1e981170aae3c9c7378a39043e175c2ad858f0a0e1fdc73282b1148a382427f80f90aee158c73c910f0ee639dc37794b0948b045c01f86a71293002c7348a792b551fde51c8287022e155c7938e6f007a197c96288450ff2210c969813f0d4e002c73487f700c2176c2e7803f137a074a3fbc5071cde0a1c2eb858f0b9e13fc1568e7509c6130c224938308e239dc3988a448d4f252408b43d3822e25241e9450f88e2026a1e9c1170aae3c9c73786610cc639d473c800b1cd228e41438e31033a073404d8e1f08e23ed208bcac9022e0f4c7388df10d4e382407b80550b1e175c27f87f7006a2c9c55a8ab91086143caf841179472045c17e8e648d4f37c408b8e65057a3954126803516250f4e08b8e651be200d41e982bd1caa093458943d3822e39940058e69152237c4704805507a6045c732873b0fee00d451c828714ce2b247188b271086201c3538e6f159a11c40668550959b00d42ed85d70b1e164c04388dd03061304106854d03d60b0c28246a78e76175c2c784930cca1a9c2a786810a09299e08b8a671cc92b266f88117159a39921e9cdf11ce60f4c7398df1006a099c593884511a6194c5a78e73159203cc6f8803504ce2c9c4218807022e39943fb800b1cd2176c2c98b151c1201540438e31030610ac10682c303d52c5608b8e651ce637c401a826716272c9c41d927d16292b266f8803504ce2c9c4218807022e399456483d31be12b26042805500ae382415e8e54822f37c401a8a39050e097c593883d10c6045c73880fb05e5045e6f8803504be2c9c41e8863022e382407a8ac8822f37c45a983d31ce62c4c39784710fee13e408b854e962737c458980f516a238225a9cdf104be00d45938843100e0b6470487f7021a2d5c7398b5316a21cbca304b519be22d4473b4b5394720a1c5a94b5784be00d45938843100e0b64704884511a620ec93e865322b639dc16b89031ca92d5616b8b4fa2b639da3fbcdf10fee2d3a08bc1171c612d4e26084d511ba39ba5a7cb4f1cc92d4601a825f164e20f4431883b24fa28e4143965310d239541698e6c969f00d412f8b27107a218c51c82871cd6107c1784b13806a097c593883d10c62b2651c828705e51fde6f88b13006a2d3c7398267164e21143fc8ac91cea196451c82870b9e161c30987331cee1fdc7354b4f8b9e161c39d861296272c4c6f84b2794720a1c1104b15858a0af473b918f1ca92c4e51c85d90b9e2b341568e6b1cea1f243db8c86959b17642c8824d1597553c72a4ac58cca12921e9c55707a529c64de8e30939f11f44e74a3994e2002c7348a910bb228e45388591158a1cb43eb4ac594e22a3c5624ac98b9e161c5dd4ac5861a29c2548c42b1c6128e60088a391cd52a3e08f8e3094f306747184a719cca39ac14a8010801739ac0058e65052a0974538883d10c639949518e6a94ef03cc07a80f91be239c401f8065295529c60058e6504ba39ac14a8221044629c432c8e7494e3155c01e87fd1cdd299e0958e308017002c72a8a658bb21644aa74099807e163c2c380990126047425143d388e211f423f8e6f2aae39c216cc05501ea021211ac47d18c5002e2ab8a6700160b641608a65046a0d3c733855b069615741958e6b0746210444183d29293046471842d994ca08d41a78e670ab60d2c2ae832b1cd60e8c420888305b20f4e732841b052a0f4a16cc24b14ca2524737803d1c123d8c73b82c3001508d6532883b24fa002c125881f046a19f402d8e7705b23822537c66326d1252642288d31086201c1258557009629bc7398f27202237c4238803500ae252452a4a6f8aae012c33d86990d2e) (ReplayFast.packedGroup 6 0x22dc2534cd184c2194c07987f711d649f487c8f83020e3c3c01a8cd69863187c1858c91002227fc439826105120a543298b170dce4f4407993a7226a00f4618874518b6327c66b87f71e1e23ac083927d21f23e0a62dc2d5038d30c6090900e90e7187c1858c91193a00444ff8653162e1b9c36693d101e633446698ccf006a336428385450a8614c43958121274e10dc219838107ba21cc23e8cd7099121ce8b5828f2235132662f8c5b1676316461884b10bce05ac26488ab10e60d6c3ba923899b30c2c648861f0022334c667803513fe33443298b170dce4f44079874519b2335c64f82d513693366238847f08fa4e9c8bd4cd780ae19eca324cd399220c2c4ff8cd1162e1b9c9e88119023a041c219874505aa327c8048653051e3e1c6618d0508e211dc9d3916a99a30c2c1278267193e333c08c811d08660b543a24ccf9e360a3c785464f8c9e1e245484c9b8882326a665c79b0655187e92c861e99931a1cb244cbf8e3e0b6a30fccbf2af1187630e861f0e19331e0ed828b2131330e89b828922d932fe1858c91002232fc3948cc71992330a663ccbf0e5232441858cc9197e1ca40088ccb061632446634ccb86163244147829520123326084842705bd331e7f3828b1fc9330e7f6900f05124082660c43f088213f40164cbf99220c2c65ec011162f2c5c65e8cbf05160a648464cbfa13a0a4c83e4cbd962e511c14d912099770c8494a4cb9815232de5de959b0f9132a638c869f0e89324606186031e5608046548c910f9132b6054828499530c2ca6e8432994f02a48a54a118bd62842389c7130e85329601e8ca38cbe3d8a650d06d20de0a2c83a4c9f993e439414490ee993f0a5414790e0993710fc64d802c8e3f1c7c0168f1c993b080464e408b8c0e022a64ec30b2a05326e29884fe9933001482441bfa78a06fa64ac005203121ae2fa8a2510d5324ea1b86a88b5308a4a1b85a8992302a4acd4c8f8b2616441bd4977896225da460c62b1181318e13d801096af199c3524b158e4a1df49ec49fb803e005c09c8b1491c70d04a9981d3003e238a1d7c9fb075e2d5c1d3900a988b55845a14c41838e54da59fc62b0c6a51f259ecb3d088a2cfa617c5dd0fa61412614cc2904c609a484d4c29a2c6097c8594c2198821f846224bcd8ba61f5a5e5d53d17a60f7c5ec4bc785da2c8259acbbf166a2f1a5e4d1310f1244b25e3c38f07062d9a5e2d613114a4b225e1d515242e4b525e0cbc101f203ec7604bc19daa03dc7b44bbf977e2ce459a8b44977f2efc617838d18a92efe1c28b3518712eee329826723b12ece31594b4975f00b4a3c4b9b851a03d44d5940705e5167ea1a8b9b0b3e16945d24b5d8f421e8c7aa947c96b7415c3d8905a96b33d143d88f40958b2b143554b57875e40ca5aac21904360b6a5a9c7a10f463c74a3e4b518fc22eca533ca671e052d3e1338fec964f591c2b8873e962b06a4ae781a48ae3199433185709627170468c4acd8b2a1f72565c017012d2b2632686b10d2e52ec3854a9180b64fc2533ca67220d2a3e2e9861694f310648c84a7785622c5c0084a718fce3552533c26720e92996393854a94af10049e34a558cb23eb436a4a45833a026a4a4c9491d7528e67158ebf0ac63ad24a4cebf0f1a3a8247ec2a50021229e3d886d2910739341308eaa90f71eec75e427f84fe004242ac25521f1207e33e881e8db31ad48b4867710ba223438546a78bb2582a310c22d0021156642b886d29890f5642a862104ed0e5e1158010847709ac17841f58f7637e204cc0432845002e11d8a4503ea39ac04c8e650bb2173c1cb8e7505320f54734841b114e1f2404c8e650016391c10b85590aba315c135825104d239cc72a8df100ca291c0608e0914ee2bda1eace1f072e39d404c8e651cd60a640058e47065a399c19d8e790022002c3538e46872f002c3648e4683eb002c72386c91c3e002c7238a39066a39e420689491cd2295453283971cde158c73580991cca085c2ec85d70ab615642ab858f0b26173c2c38e750f960a645d08011035655140fa8207045a291c60585771c12034c6e48ddf1e3a14121cbc00b1c8e0cd473c8e6b013239942ad85570aba4f043fe84c11cea0a6432a86d911f623f443d888307aa0e8c195834b072e09ac1348a571ce5299673c8e69013239940058e47042e17642ab85cf030a37c47188a47023238245328e6f24c61ff479384950f9639cc738878d01f22c92532ce31030a37c408c81831cf2002c7238049013239942ec85570b9e158c53287cb012631f403282511ca9299604c8e650016391c10b81851be2291c7048e310232155c2b1857701f239c40c182af09b252fc9bb8e7308e21e343f84a559cf21ecc7354a459cd6002c72386c90f6e39d251cc00b1c8e17642e786c90f92387c4a4855b0aae01624a4c00b1c8e0cb419d8e671cf202647328e6b0016391c3648e7505321eec00886a78aae272c73780cd27810f4e3d989ca846b09441a78c2e824f164c2c394a88133002c72382a90016391c93380991cf2049c0058e47009a39e46f8858f0b0e48fc19c82311cde39a43338e7309521e341378234824f002c723812724b239ca093ce1f0016391c0938e69247e39bc2b180991be200cc2ab858f0b0e1a4423e84a919720f4c0c186c91cea0cb42268e6687a7163c2c380990d22))) (q (ReplayFast.packedGroup 6 0xdc20c88652506200c3d882d9218e11c433186a8a23b00d47c688bb108a20f43fc88631f7a45ac88e865f0cc6229a88ed16b22e6089441d88d10c46139401687209f1b3e3c7c38f8d223708949378868914f45c48b991750d62229a87acf9521ea44463d88f98a1ff0a1c53b82c921de41d488483eb107a218c43490f9859a440287acf970e1e3e52879d15f030a40840e68fc8a1e320f44318fbca1cf0b2453b50e1807e046cb4150cb8cbe00f4126805708f2513489250c982360c343b3842505c542e647588ed24fa225c11c800108914276338871e82270184089509b80ca410a846c2d5175d41f6329867b0fee23ac476927d107a08e483cc00123b141de8b4800323b141be32e93e913c5413e01b865105b2518c8ad5045908a234c8ad4fbfad06025c247849d1f7d410e01f811d295540d626188dc9ef73dec50ac51914294066301907f1971115e22b8b02a02719ec34c88d32ccd403e10b806b19923f86415802e9fbf594c9ab8e649f7b03d417942ab8cda0aaca5e4fad849e243e487883b0449044e08980969f3b010c03080969ef755645814c598cd64e9a33fcc650d9e316202fc67f00be08e266ec40b0e3a33727bcc287019d3dce01f95aa99c71c6c6714f71850e0c3256dc5f52b152ac656d807f15613d8654a8b7700fa2ce27adc62f0c7a1bf27abd49917bd3d560028faa9ea7349c696875f1a5d3d4600290569e9f18bc9704f4997561b3c5c84f2b9b0e1b3c6b44f1d8d9e132a783cf07156601fc5744f0780f601e46244eff9bca50a46a74ec781a65862760c7e318213aa635a8e7980ae39de33e8e758ac208e2739c5e10fad113601d844c9ce31e348b74e6f8ae21a92736c7e31bc91206aee8481279139ae355916e9cd3197c1134b3d967a138a733c07b00fa2cda22ac51b08a9278602589e09ccb19f43864dfd807637f24c6c5df131912f666084bc966b103459a451d806e14724edc65113b50dfe3bf837e86cf164c1b34bbb806a2eea4dfc037137d395602590129c8f5a04b304e3b81764792718c1112cd5387e23895fe9c1300e49fc476384b61d8a700c045264137f632d9280931b175c4c64a4b8a1a292a6f8c65321cd345603a925e8f531ea468a4a098a1228225b4c3e116d137b63f18a9e9b9313a450b4dc78fc62c8a6dcc7792a7136de20587209b6b1dc49f044f189e20b044f64db38fca37126d5c7070e853686a6787391325362e93980109acb102c38e80df19b92d7621f844116751c865ae872099ff22944b84a57805a14c466043c984f633fa0e0c1c108020f2452b4d49a4ea1bf2277c6f1002108ae2d0850909dd05760ae822b06813506a9f854a9a7714849974d1d81da4832687c38301ad34262318509183a4b9a37bc71b105d1b9637b86e48de717fc3cc86f30f921f1c37095eb251d33feb25958684131f9458e41e9978e32120dfc40b02ef07a40bb802d037d07a6205820901de16640f44ce79f4e41442b1905a99cb41447d386b720b5338e61787d699c348e4371930899bf102c1704cdd8fba1f6c2cc965499b304842524cd39ff640a412d8ed499a3133426b85e2997b334481f42b1856232f2668c4212041331e393802d1ea9330e03880d6994301f45c64c9fa9c2162c8f948a9849242fa416c82d11511dee25d86ca86f71dec1bd4c9d8a625622503c3f9140d1d1e37586a10e8d324641a881501fd316e0d7937298630e6ca7a4c1baac615325fac5d10bba1f1a5c7d54905092d4e8cb8297215513ee5a984fa967b1b7460d4b3b8a0a00b252dc4b70e4e4ea49ec4a21a9a655c23c3cdb70f0e28845fa8b3d18612966181945294432cec6b28a5b14b24e7a3c3c7871b661f846dc49ff8bee07cc30c47878f0e2fd44ff94571ac927fe62d8b8e8f0f28843c3857726be36d23c3cdb50f0e58c46d5478793fe35943c389df1b151e1e06981690c1216bc03d851108c64dec6db8787009d075e28881d698b702c45fa89ff186353ac6b24b3b967a2fd459d8db301622e3e6dc87e31b6d2cf64ff8db316771f9c6db49ff9b6e36d44ff8a21a9be2e3a4ffd429072605a469d87e324aa36e441988270f321f9c6d993391b1654e496d858b252e15da4ddcb3d1675240e05a83b690e70814a0544c9842e0864253890b127a26ec28d89c486171f9c51042078616132410392f28dcf327c124824d199d187e2ea83c683b7076c30f828f1985187e66390be8993030c264804915be08c2264c4c910e608041858fe6899321cc30f830b192200444ff840d01e6334c2648119023a041c21987451ef60b54650825519a11326669830b1922187c00889ff10e610340798eed1206187c1858c91002227fc66988731dda09b49e88b170dce30c46508c5b0d9a327418585070a8a150c298872b024210dc219838107ba1322669c30b1922187c00889ff10e61034079828b19a63bcc4818ca119b2336e0908fec99b30c2c62dcc5b0e89240e13692571205334e18589ff081a03cc08c811d020e10cc3a28f7d05aa32844eb8cd1a4ae43e2618c471274e30c414590bd08ee11f485f811d1de530c6843847708fa076c08e8eec90e73244185861f00222c5c37389ff27a221cc14a8289186211c49d3913508ee11f40ed811d1e1d30c664e861f002221cc1448295061632444ff8b171862150c3a28cd1193e003c16a84330232) (q (ReplayFast.packedGroup 6 0xfaa23dc43f167511d631691f705090fae163821b0e410fa68b886b114ee0b2473c90ee86af196485383ea85ef0b6426a84c105ee0fa40088357245611d486090bd0e1e3df223ac2972282470438791b287d31354260828711e6470c86291b508fa237217bc2d909aa13044df801124560d5c1f490c31efa1ac407a82f70ac241d217bd0c309aa42f432b84c121861ac40088a7704360b1c84a841905ee218443188d111ae188c36884e50f6200b486386630e410fa600884d5006a0a5c8a091b30cbe0fa47b1910887d3135400882972366197c07a8011006a29dc1639095083245ea1abc0112456141c53b835721860f9e16486b11cf241d21abc011245629dc01a82971d623ab48d9865f05924424b298fdf1092225c224847508f6594c426888b01a2004405482cd1cf2425435784b308320a149b883a3116a0fa41f3816d06ae23224dfc0cd05b123ce1438a7711e6430c85e86b10cae1b5447b87f924fa219cb298fbd20ea0b247be48f3850e29dc01a88bb1076211441e927d0ff2218cb298fbd22420be4384c2c922110be632c938285b329dc16c82f900221c2466d916d212645c48b9916f08fe00d432c915b11da23cc44b8807137e45ac02580dd01e6335c042911d00aa0b247c34cdba456336c86190c1217e1ac4326867708fe456c475927d11a2594c88e82c91efa13a43864cdb806a0a5c8dd91c108fe194c66d470994ee1c24849917322fe45c432c803522de0374025916b08fa336e9e1915a8e13004453b922b0e1243047048f7d0e1e42f40258cdb01b9116e238845a9c13430c860864d021a037402590bd08fa456c475927d2ca60b2488e4709802229dc14b91c10e123e5438791b30096472c06e470f88fa413a384c653052e043406e804700963f648d9847d1c12456a17cc2d914ee0a1c38782f90e12471c8de90c507d603ec8bc4709850e48c438491e5050e43d48dd91c108fe194c8228bbaa1eb0a1c32c83eb108a234c1649107220a11fc8ad42f985b20a1c387873f14ee0be40618abb01ea43d48e38f97218a0fac166883d2356218c43450f5aca61c24424927d107a21841668869234e2eec85d470fa12645c48b9916f0cb21c3c1f587b1108a45d4469915b08e211f4aad916a85f30a1c16c873f05f21c248e18f97218a2eec02a80f5006a210c82c880702420214238847d019207342a891b52b7a4f3a384c70921863e548e08fbd24de2eea384c6b10e1243047be86771f7a328e430884f91a21c2a384c65907d6211441e88d310c63ef47c990f522b611c423e955b1f1d0be653b8ca3050e0b6438482f92382194c33b8bbb108a234c8ad803108e211f48e4955b23651c268f28a7685f30a1c53b83eb107a218c43490e721f10b6617c921b05b20be4384801100ae48acb29884f100e485c8dd90c301f600d4042923d88e211e47e591b28e13015c143923d22da424c8b89173006a0fac35886590cfa20ec421884511a24b4c40387f9137e4e0c8b58fcb08e202142868708a47b015c91891c7237a431407d803507d6210c9698807137e02148da84711f9548c6b29884924fa20f443082f301f642fc1f591ba85f30b6403a8a7705f245b4849917122e643bc3439231050e0b247c39233922e14748b55231806a45b41f5884325a6201c4df916b1f9611c41648f8700aa03dc04242f985b229dc17c8011223a0b2487f874300ea29dc80c8abb190e04b4101820118fe1f946294917998202a4332804b1f96245c89880dd23f2155c09680b523390be616c874305f243fc0618abaa4471d0c55d50ff81f603d47c842f994ee0be4651c2c922150be616c874314ee0a1c06182c920ea442488280350cb21c3c07d82f90fc62c8216cc2d924360b6472a90ff2446328a915d1c7052e4312911ce5521fe29dc054810d2446037480c8013123a00446358fdf190e139436780f103e2415a911ca77021a037402380132af602a410d8fdf09ca02b416686a109f5486e8b89173242f1ac473c519d839e07242f1513184361e9cacd4ca3a2623e548e390c3236600d4651513180220a5c8984fdf80223f7c8e3965310a222343114fdf852e43143588fde815b152407880ad0bee07cc0e950ff850e467487f92171f2e43147de803524de22ea90bd653109249f441e886107d63ef47be519da38e430cb298035258e22ea87fd0ff2263431435885618cfa1584b2950ff850e29dc01a88bb107620f493e88632ca621a416691aa85b329dc16c90ff002244c48b88c6b0d9e40646435131a1fe004488e82d914ee31ac8ce901921861b3c643511da26241d287fc2d9050e43fc88e82870d0e485c849917122e61c3c3d883db22e9485e343828701862aec07a8f7d07b643d2906c1cd1ebd47ae0c29580a3cb0b2483a51e1914a3c9216cca7705b2479483a868719b647828f2c2d9002229dc8988687233a45fc8f0c0dd00264d74123519d802229dc164914100aa00d407a8297238e0b1c84a841905ee2194430880311a20214311847109ca46748e5c12120ad467655994d10a9145fe0909020a2f70bdc4329163a476089a8a2cfd9039a415a8a0cf87052e3e52898d0ef052e442216cc28721fe0b6488e51219f1e3e5c7ca865f27054476877907522123e0487883ea85b30a1c72a8a7704361a1c163911d2126430c85e90c51efa42ec7de86b10cae) (ReplayFast.packedGroup 6 0x229c01c92a91f91017e16c80011e3600fc8b891730d62424c08e816300be3e1c108873f22de0bdc03290ef142e41f427282f988e2152a17bc6592c4a0fa48b58471208a0892108ce55213645ac66d90ee82c7196426084d50daa058c8b5405f85b2000478d8061023a00fc8b8917321261964358962522d6089442287f911a6229c36987ab00be12cc238849f22b645ba02fc00105b23c6c01f811d00c229dcb12916b0872424c8b8865922e61ac439f82c9093e198c877939711d255343a4877280030b6453b805f19821d0c000821105f248ac17b8e4d217e12b46868f7d01f213a40628b0c85ef0be49158a7705b2017c3a180010422330414b8eaf237612b417b80c507d512b6143803f06af086c030860124020b341aad1f72b390be62b0800085ef46ec07c8f948423219c2b0400185b229dc00082871222219c08c8fed052e415a000c05f0e860b6453b80110002430c77980c3007e431435890bf109e3df407c84e91b922c0c5869075098647e4032961d2179000602f874304220bdc00091bd1f2e1e0408c90588003017c108801101860bdc3a68001237644247ca867d01f2423a000c6b1095a0be44d98fdf06ae228400080390f1e0bcc432886124f62344892870d09d23e0217cc6b105f20d548818dc91f1d12b632c91051f2219f402d8357044a22848d78039136612b23a6c2f70e8629dc3a691bb1f2a1e0607c8aba8e9b1d344d9821b0152330401f8781058e3824450803915761e3e07c920d1edd1e0603291b90cee0d5c45080391faa053c049474d807e019455d8097012647e40b882c718e62ed40698f8c85ef00fc3a18a77020e0bdc8e391bd0592442c3c791b51366470c3a68107007e1e023c7c4c3206a2c0c238851b272e537c6dd42f7807e29dc66081070e86439c17b89b30f1e4704884907d08e21e023c7c6590d6226cc7ef8061020e02a410d83571142000401c84ad059a1e3c07884e50e1a241c468927b10c2449443491008f1f03bc09992251f723f5c3a6c47120f912b68dc91051faa4fc49548789237d0bde17b91b3044a20f4431886908230b348d442f7859a0bda1aac2250986222c882421180be0b6479e8f411e86084476280f909d20bcc43288612476202c450800100060352108c2d91e823d0c10890e71e05088e23b90348423196433e83570445017e208884d0822135c26682d914ee12b414387f721863bcc01f811d00be084484d90c1209e19dc85587911591084672680a905c20edcacd919d1fd9017e53b90c309aa42f432b84390d62393c72584c1059a0b2484a90751192084433e870b2182241c4828ac924f648d446b878f0f061e2440f805f0da20d4c1aa87ad0e991fde14384d7099a135453b80a904360a5c7578f41236600fc08e803d0cbe1fdc23d88dd00ca480443c87a52b3523768a08f6322391fde53b829709aa46cc26082c9223a23248e087f708e220923fbc65f007a112450087f69193018482144ad8ac2104217cc2f911ee23ec93e923b044a228488180012249104616c8a77095a471c862922b1e8600fc08e88c91f2e237439f91c31522442c42a8849107a1042548c0652c4a46d4112883d10c621a416391aa91bb395424f91b5044a20f443182f10842416446e919891930b642568f43023a29dc01f922b218a0b248858a91096611c424f8495238646d446487f695230b642568f4300c226fe821873e895b0b642568121023a3b6a256c2d914ee12b4488c01101ba00fc433cef3052e3d02256c2d9050e032425690c31de61ac44338f7d137e43043268ead2156413c83a915922ee2a4442487e311ae2442827c0651ceb024c651c19d1fd926fe84d849f20ea285c27285491177537c04d4867895a430c358828714ee213e16490750cfa0b3485d8ca310d1193e4468866895b0a1c16c8a77095a213c39f8e75137e3e5488491c122b2193c6f8884920ae4724238883d039a556c7e988ba937f3f7c1ab8411844a228401c8b3b137e12549e78551082207349074fdf8cee19f48834e7594ee0a1c42780c91cea3d048e080650ca63ab48cb80931d63067482b4ead8cee1e442108697254e0bc273ac0c9050e0b1c7048225114200e44df8b3b00ca5892704c83d06ae218c33b8869234d2cee76588f3839a3b6a427ce55109e23cc59d8f952366336e8ac92c704492cee33e8e5506ae089445089bf9fa6073482848f39e06440c24f8225107a218c178842121fa400446ec19d195d213e72a909b1e76089441e886310d20b1c79c44ad850e29dc42790e722120b348d4886910ca218491d927b11a244942569078909f29dc16c80c9050e1ac416482cd05ee110c427867d06ae22840008e74919351d4112488b8cfa0d5a427d1031e0612543c0d2c3272d12ce03083e9a936025217bc2f70cfa0d5c11288a123460004434878122490d5e358884f10750bde881911b22010b6616c82f70e8612cc06284c1212645c48b986b106ae0fa48b9916d1f0e03dc1f544b385b212cc426d22b0ac3033400844b385b2031417b84b3217e03ec91144b385b2031417b82d90e8603340088297237603ec53b83eb05920b3488490952ca6106492b43eba2823434a5842f785ee45cc849917107d23e1c32c803507d63d8c87743eb85b2133417b917307d211ec260909322e245cc3588357050e29dc05482c708ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x846176841905b22c8a0f4c049014a037439f82d3042e28f4116872081bb01aca53839b01b904f609e80dd02c7058c79f82692329058e136826b1e510376343900f01ba28f4176896481bb00b422086670b0a1aa202fc0010092585c0b1873f04220b7c02f833b0f8a321c5ad842718a61f8c0f4405f80be03743c88c848423084419d82d30f8a321c16c841918a610cc1028c4085b346b43d891a8842304f4629841908420b4c8c841638092496405d816319821d0c8078abb21fe3b1407c80a282c7496414380490cce585c10b868721be39540b1833906760cb43e282111992529c16f802305b20d5c17b86a486af06ec90342f7881a0e84354817129be20bc4ac82f5157a28346368c890b0231d217ac7e30fce320a16cc2f110ca218444c925305b20bd421386a908e2339217acab318ae03d48888f9484231a1c1b383692bcd058e92c80bb0092585c10880dd05a629e40b14211a4b202ec0248667042e1a1c21081630d4a108405d8687119a084216ccf0f1e8226ac76242119372315410886a90936589c9ae8bbe84231aa429f8c5100a233745d8416385a6403c21789b8827b0b4c21740dd9e523e2c8cb8b9b2251017e89c8f3f23822e6c7c9400194ee0004108909301ba058c02f813d21de275c125916f22be59f416c91f322da1d0c8b980cd00220bd47c38d0d07d613a46e5836500ba337c5ff42f5807e02a441282cd02f659fa16cc49f01360674810405f81ba084402f413d81ba058c09e8a7682c70374108805f04220b648b680dd02c60a1c8b891730d62424c00082f521de275c8b789b322d600f42618a5485eb037401f8a7701520b6466082111d02424c000821b00ca0bdc0498097005e48048b785bd029e551c0b782652bb60d7c8af42d981ba0844849800105b243bc4eb824b22de457c821806109590b6610880dd1d02424c00082f7062e45bc132915e81bb037406280010422424c16c828701ba29dc78d824d21de099c8b782c70d0e0b2417a84cd08f63a040549021233a11d489842d98ac20376108917314ee424c0008f1b049a43bc133916f0d0e0b247c3917105b20a1c06e9021024248cc8b640dd8d0e0b1c06e42d98022030c1088a772126000412690ef04ce45bc131915f058e0b2417a82d920410bd67c391730e8645b407b84e915a62c3216cc1cd1f921a1c8b88e5522d60b6435583db08e23ed48ba42d9a2e2196474081c9039a073c7e482d9114e51a447d42d98d0e0d9c164821b0cc61aa424d848d105e00b405a875484230004108828705d20b6417a8357223a275c1248251218242ac1f48e4d14ee59f480c84b30e8647cc28ecb1b16461f8459044b3815218042669043093e018417083b7171d0d5e000821105b20bd453b80c5027b019401f80a90436024c04b85bd02f600b40179201029e15740b7813d063a576a17ac075050e29dc48881191fda09241ab82f522390d5e130829723810b6616c821114ee0004018886704be0b1c1438e4d0c023fb40e4835485b308449158a77000200c4111886704be0b1c343828705923df486180dd1fda048485f851d122e42f206ec28701ba004cacf82468423004406680110002084416c90c306ae41d44eb8251218242ac4d990bd0c9e3df42568743096642fa327c03f020e018473a43578022084416c90c51c9a00fc0008a7700ca0bdc39f90c104d642ac18b90bf05923df427480f906ae0fa608c8fec85b3000453b826104ba092416c83e91f02441c87e91091366440c2568743220a12ce07c84c301862c0a256c11d2086127c033809b29be066c0ce85492afa14121f4ca7700020b6412e8261007e019417b873f23863e4c4419195062e46e427480f901860d5e04b91f916190c5e032803f023a3efa17bca7705eb505c163959e85b3092412e803f020e018404982c921fa06741b2421180020844862825f1e850846000803104461a1c53b82c904221d0c16c90c3217e3bcc7be851d217a199435242d98592097c7628f3d01f213a41638f390832188c32782f48447088c779826d2181088e130825f1e7d0846000803114ee084411182d921863bcc7be86b104da03d48608e550d0e0b1c85e90bb0cae106417a886311ae1b4c3d883db218d0b66000803114ee098412f8f411e7e0b1c72a8f3b007a1a1c32c959f05b2529a111c211000200c453b821b0e7e395411190c31de642f47be86b10cae03d416390bb08320bd4430886311a2235c31186d309ca1ec401690c70cc613ea111c73f1caa00040188a7704be09747a08f3b1e5200f432c868704460b6601192c50d6237e410d883b108a23443fc86230da613943d880b51e8a3b6c8ce86632565088e35894a706960d7c79188f31d9604c447a883b24d2234441f83168423000487380319282097c1248f0280030b6400091731e3600c4143816304221d0c8b682231f0e34342748c7284470844660828702c600fc740835714ed08461438163007e45c48b990930cb23a0453b821b09aa133426b916b007a084423d88dd00ca0b1c90083548423424c01e91710cb21ac453b82c921de19f43859163120d058e01f8a7701ba017e08c90208063000416c8f1b0022017c3a1916d019a45c4849803122de26cc8b584c318d500c68b891730cb219dc111916b02c623b4018915b22ea11c4aad4163a2e2196441e88d71142) (ReplayFast.packedGroup 6 0x45c424986d520fe037428246d5a43a55fc8ba833b0a091a0e19d915e8a0b457c3028437085e1e4459081fd03e20f746e08de31aa214645d48c130bce59646594493a10a02b605688c91bc61f946f441e987d6017c8b88e810002199c0f494df0bee1aacaec86a513be16e434386132b9243bcacc8f1b042e012492c84930176457c0bf8257177d07a602f83eb0002199c352868322e2141419c81e9067649148b54505a2be1d34282468d82fe0df2282c6d5210a213c68784ac8927395428243eb80021cfc43380010e7e1d0c02f917107d6124c346479d867645d2346d2650a0b45ac0f4c33903d23f221f5c73f00020fac466925889ef0cd48ab43eb8e7e000443380010e7e1d0c02f917107d60ce47e480dd09ee4d7c29f94df24ca026c8b594e306763c6c54b856322e913de33383391d02085c7cf84fb092633b427b85d30bc204840e9449386723f24249916b03d3195c01d833b065a45d40f4915689ef1aa49a58ced0a921a142e985e119c613dc0e943eb8e7e199c3a1915f07d64d7c29f94df0d52026c3438f1b21de095c8b990ef0092585c754911887d7457c39f86670e8645c48b986b1042e14143d586030f92496472a879b0f3a0a1c06182a322d60fac2a491190cae1aa427291ef0cea239447b45058e7e199c3a191711f3e1a3435485050d0e43bc08e8f1b04ae08fe11f8c51047e315c3f08c548d1b199c10b869f09264acc3eb95fb0ef2222c8ba833f0d1a1dca445c78b0f62362464483831a3d141639f8667042e13ec3a191730d524d2c2a486850d0e141467190ef22323e7478d82571d5121a669d8589293d017e000805f10d2229c062888b0c0222841028d0b0b160ce473981d291430124066801113a201b628e82e92a6d01a6078806900d9222e44588a111bb080ca2748a78e9a21a4453805e91931f9c736488b818a03344458010914f0314450c0cd1239222e842851d05d602b2434c05f00021cfc433c0cd24b1218e0618010909f101cacf484d8b12162c41fc68f281d202e57987f79b8e2c823c7c0632d06024c0c984368dab48e405644f789ee2a9c23a436387420d8c649458588422aca282c4fb059a338a173c5890a0902663eb8595059a141202fc00100be1b5404c811d02321cfc02480c3262e004411886710f8a546417340998daa017c000873f210a0124b0b858501321e06a6f89df0135026628e874d07f210cc62087dd0fb6026417487a30c4243a23a6c3f9085d16163aa94df0b091b5602f8001297e030c02f8001297e0a8c024842d0e861b5496b87c50c063c9419f86ab0bb2074c25095c90326018c04946d58e9a1b523aad4a101251d366608667042e1a9431a83f928f91b5635584a1272a1616a9b851d05da02b2216d4a12085017e000805f085a1cfc0248217018602dc0088231247e18b431886710f8a1d3448a87550daa0804219914b227e487c2c28f0f051a3d0236ac7c50186004417382030da91d5639f87c50e9a030c00880b70eaa0804219914b1ea11d563e280c3002202dc17394df027a0e82173d53705ce02b23a6c1630c0a12b236ad0551db6415c82887652001125e21b8cbd1e5636148e08791232d10b602f800101864962056c42d1afd017e02f8001015a125c2c28f3f04aa3c0a2c2c26d04a6441a24bc00100be02b40249617042e199c92c80bb0b0a10f493293c124f2125c2ab87432b921a949b388750bba4f5416e806980d203c22c2c5851e063cec1288f2906760ce4196864f96b23d1476589cb1e45161612982692212440c87e80370cae0cec19c832d221a3ee487b81e98ac61ec47db40ad8092585c05682dc81bb0cec3e240ad81ba02b439f833b0f8a321c5ad953118fe08140f444b38e9e1f5a056c0dd00920294b0b866706760ce448a9245015a12cc3e28b5b19ce31f2259c42705b502b63e280ad095b321c0f4cc530fc63212056c7c5095a1d0c05681e8895b3b2c5ac8f451e7612362b18c7c815b08fc296853f29be02b454b806907d2339c3088c9288f701ec632447583c2083211fc2f519021f9464441e9989607a462b40dd80920344b0b823f0e7e31ac55d80dd18a610dc21781f1040a07f41ee847a847f029423a823e88f72ed463f8b43276e3c14b0d44758092029446680ce87d714a4016930087d33acc75285631c4d0da6178886510c249ec17bd25304e908fe0249617019e03746298c4b0e8639540f48c9718ad07a662a87e118a214b429f918d189a31245048c4e81bb1084794919921fa3aa4894405f80be0004024961701ba07a419d87c5047e1cfc1b4897905ed0da61768b230fc62f1a17bcaf31b0e2d6413680f51f2508fe000804900be07a419d80dd2c2e199c19c9245122a0cb411f897905ed0d5e07a8eda85ef1f1417b82ed083215dc7e883610742537c104c209164a1f9c58f42098fc6082217bc7c505be0d841d0818329be0b6407a8b3b1e762d647a28dfd1e450b6657b8af50fc22bc211fcf951f1e3d7c7cc8f8904231ec44e541e982c61a1c33386a50092585c06e82df042e2d74343866723c21d0c10b804916ba496405d96170cce1a1c86f813d294e01bc72a86a9093650e420192b326121de426d86cb0ba215cc02c81cd207e09a476d413d847e3f8206ec049042e0294067813d06760b4c3e280dd0e7e08440f4822d0736592431a863928f9)) (q (ReplayFast.packedGroup 6 0x470412d910895931ec436791c5139e44324e8d54b00f232821c3cf411e7e3cec1c38f448ec7282450b89d10ec611f47a049d18eca27447794a91a38e430c8658f4094f3125c8d94a7794ee29e24ccc093012e16f44cc84a294f346c423f8f3a94ef11dc23c8f3e94cf48fc19c832d042126e650489b90479000638e8000941328248e04a558236026a500cfed2002093c82a49f79de63d044e8c2911e1d08f611e8910937b499c3e2497d83fa532a48bc48d23750006842800091f723ec8608ef304de42aa47dc8fb04c6099479f48fba32a099c79443dba15625f48cb4311a26642ec14891a8847b096412790aa80030004181823d00920004154925b0e7a048c06780a5004a5364abd95a30002496c39e812305520044024821714463374427942924ce48fc11888f32a5a18bc0ac832b00b208fc10889bd1ea1084648a864f0622096c8e091c51fae08448c34311a21244347dc821121ed09e64fb8a66847b00041ed873d024623ec17f8303002255ecab994d9109e50a44e889411446482450b891700b600fcb1280cf012e009404f84711402125c504864d087219ec6f890c521061ac43858907120a49ec91a9241047a1d2413c831106564282511c84f05762cfc12349d180220af43b38917847e245c4e88a1780da4422504d0c1052244e2500d1c1218637c488449f7922e2746127825b1de51d8e8e391c121863d0488486530ec526e62158f5092b3074c9e68bcc911f07c444749419f2a3df41488f82922f430479f824d220d24568d88f3b04b6440a488d10720ea099487e48fb800223d614f80a9114f0ad445348e588ce11ac2a448a7a8521416acd87da87b70c141ed91c72186141489d86b50e7646ec75782ff29b2229c88488e51f2a13a46e48a2304963d048cb803f012e124425090e11c8e166a472c7671e82093473c48a7a6ba529a282c3db2b4600fc1818f410e7646ec15b8f95095b03dc10443db86061414256873b19820bfc0089573091a1a9c3eb87db0412162c2ca87790582140c1ed9301138617442ef9381123655ba282c4ad056a1f6a256c73b095a1a8434f850519824aca282c2ff2ae512b618187a50f46122c39d85dd04120bfc008848d07b613f4280859505821f7224bd0bd052244d2246d137052242fa1edd15d095a146c2888dac80db41d414890e48003037456d88e501ba01b40009171091a45bc45385f71d0229dc36280a907b6237428243db94ee1b14849848d22de0b2c87788fb07b60b442388df11f0d12362fb8e81092e1a0424686670d46253c56095f9005a4acc360c1c90d820b62246c5f71d0245c424b8a7721261b14054872711f60b2c167802d21de1c84331866522ea54548b587b1091a141606680cb050a06ec64f87a510f112362fb848d22da184c2dc9224891b152c4a7849f039a3c6c7e4824d09190e1e3c487b1070e27dc6e243dba9be45c43268a7721260b2c16883eb279e43bc7c3916b13ae19ec02d8df1007a08e423e88491e3620f49bb828723b10e1e3c487b11b510376036800111ca124c1c383db0f8a41fc338804911ea0374118916f019a14121edc387092645c424b872507f21c9c5d786670ce245bc90e9174870f124c8b88a7721260b2c16790ef085e10cc10081cf039a3f241c38725188209341278f1b22de59f47bf83db1cde45ac7d89174870f124c53b82cf059643bc8498c41049e0e1c8b7454f849a3c6a2a3c547018a153a433c1310fdd202e07b8f868b9b37546ba87e51b9912b66c68d910fc2364a24bc217043629da036d08500d90e1e340949c84f709ec1248255218109ee83a8261220d08b610b909c80db0004472822d018a01b456094df0e4e179406680cb0022202c1758a3b1b0a35cc5c08d5d03ae2f9c0f981be80db03340368010845b2394000827b042e012447a83870bee08b4101929729ca030c98b85890b1616340168011023a043424b833903a6178490087d905aa01ca116c27b070e1794a6f8217095a247440582ed147a36145c08727228635cc695822d1b6e17321c3c0ad070e1e3e1009518870f02b4a9b82170a3a0ba400887270e4a0fe41168bae84f729dc362838729be179447d827a8bcb0814a8c427b94ee12b448e880b05da03246c28b8105960b3c393827b006235cc695809300c62e7c2e6c5cd17cd0e1e53b80a90d8a0e1c0618285059e1c9ca7087a5131a16448ce843301590e1e53b80ad10ce54dc28e82e9002203241fc82cb05a21c9c13d8433006215340e681fd0f1e024c00f83870bca03e47c082491ef90e1e34086ab070e0f6cb3e849115de25d247dc0a9252e030c2c594e1050923d6333928691e708347a848e9a6ce482a0f5d36703d5239638e800085b3073c472420984120b62472d6332339232682a82552001228644c86b684f729dc168827b0022244407a91411ef9219e167842e8f3b43fc79e80f91d890d5e1ab8f6e87d7483c0f4c1cd0be1017e1de8759065500060f4879d07d6017c0008867158245c44538e6a8f3b07a41f5805f00021e74433c7c50ce2012406682308f3b45c424985c101ae54dc450886722de48743ce48a1a2be10dc1c5838903fa2ea236ac043299107a61f5805f22e200040f4916f0daa537c45380dd22be571c3c888a11909229ea6f921d22ea229c10293bc914f12b434188a18f2236141c78ba88dab) (q (ReplayFast.packedGroup 6 0xc42a79092870f3fb4800824b207d04ae09585cc86ff09e4092c12514010376108842b140101b6278932f0b2a0272000c0dd00da496c10b8387017a031406580cd0c0200041bf923f04620c3415f82bb057a18c456986f9027a1f743ed94cb001e162c2ee84a90a8e138a1bfc0dd070e02f4066800106fe0c44249437f81ba00041c380cd018a01b4282849324b6004406582c3058a499c91f823118821f1437c862f0a3a0f6c03c8f51039a072421583450ec632d400f806306fe56c4195450581ba00041c380cd018a01b4249860105ca499c91f87c503ba54dc28e85c107f2035c17186f90fb603442cf85dd09c6141c08088130973209c0c683db975206665d587e1174501b603680dd056601b406e82bf210a00040cc85c101ae55fc1c380c500da033400880dd05760af4a9b87db15a6250444787a3244e27d41c5842b07b50d565188e9880db066406e8387017a033418880dd000206640368387019a004484289b92a6d01b60cc80dd070e02f4066806d06230ae415a957f0a0901b61c380cd0022285c06e800103321aacaec95d1210a0314a9b851d07f20c4439083552b321284248806d00c627d4577842b01ae0d4436843878002037440480dd09720e1c15f82bd16ba0aa410b94d914450e1e25c804901ba0aa40008387024615442a680cf08ca1c9c8fe438781ba12e4000838710130c042494387a4ce0aa491f804903ba08c432587c524b64d64a6c80cf061a266405284a725ea0e1a25cc0dd1012048c000854d09720afc15d82bd15a520260cc84b90002037417d82bf05660af41808011122e25044048b1b08ae47e47bd480981ee27dc4be89f48da344a48cb8291215519fe1fc8c4086ab15f41aa464f86aa10ac2e6417382e63cf22e6d0011db609347f6457d885627d225cd0850332000406e857d0246153417d83f9140e1c9ca9b85d30bba178460d897f0ece12e22bec001210a066406e82fb07f20c0400895732af65364a9b87210a3a18b424b8a1700da2824108824f08563fb224bc2b9015255fc142406d85f60044180891700da0b144a080f7092e27da036c3f905f61f74036858b0b2a1d9c56244b9808e0d54256c42b03a5125e4fa803f03fa024a036c06d05c50d561aa8b4921f90d561aa824d161242aa1aacef304963ca211ed10b218a09347a1419f8336074a0ccc001092505165448a7b0fca28ea000c0dd06060002041c1fd191901b621489f480031c7400080dd00da14d44ce873d0d420514041821905761c820a2c21b056a1c82041c001019a0374062806d0a6a1cf492d86a1133a05ec00880bd0196180450b908526ba020c4dd8e3119ba23cc4fa962d033a066490c4083847e2c241aa824d058242ac7f6872107420734010952b01e101b6000806d0e7a148c01684d5019a004405e80c50196130406e81450306020c10c82bb05660af46589567033e499c11887c5027a0564315862f048e08fc104801f28521f7419593d3092e193c79d419f9282282453c89f7006e015423e8b33112a227c4688809010e099c86290c30d6219dc3854083828a000406680dd018a01b400880bd0196020c04b801f210a067c933823102b218b4317942926ba0a141958345033a3d42108c911047a465412590c0833f000406680dd002202f411f88a71412285c11e824f1945020e0a28001019a0374062806d0e7a135429180bd01961804041819f24ce08c40ac862f2a5608fc1048a67042250a49ae81a50656007c0788763092f01f4246ca0b053b28143f387e31b45067e13c823e828b000406680dd018a01b439e8523005a004405e80cb028a086415d82b3057a23cc0da81ea828b0004062809b019a0374036873d09aa141c00880bd01960b94041823f122a09e410f92670462299c316820928524d7414288f319ba0344080881110be0a740a2807900fa2b245c641459e52222c7a24083802240643e292670cfd01b600080dd0e76496c0668011018a01b44dd819f028a020c15e82b3122e12b44a040838002037439d819f028a031403689bb24b6020c332848d06ab08fc104817301ee0e42041c00101ba26ec39d925b0c02138c2ee808305821f6a041c60109c6177c2eb8183019a037400884c101060ad41aa43919efa09347c04173a17e09348824083942e245c53c894101062a420a2c99d017a032c3008c2b1d9a177427190110b6e0514b15817302de18ec017419f8722000430080dd0e76033406280bd033e138c332848d85824d2c3ee43918002033406e80c5002202f466e88a711e5067e00885dd097250a4142933511e501b600080c50196025c04d8825004201942be817300da404433296510aae15ac64941458aae324a036c001019a0374062873b133a496c00880bd0c02130427185d70bba12e4792823f28521f5c3ed8285028a25040368a17232e092c861406d892e4824036848d033e4314148913c833f195c21c86b10cfa13a43868907120a226491a88d70e921b443d889d113ea067c0ce8199286e3f4c32484490cc6146c2e6919b072235c24e8cb0b0fca2bb24ddc0dd24b600040668011017a229c4fb47639e063d0479f8f3b1d8a3ca432b87911f3519fe3b18a78870f004404d83870cfe46c48818915236e015ca2c467f93a226ec33f91c1227644247ca847d1f4519fe564867f00f6552a4e8c9d11592) (ReplayFast.packedGroup 6 0xfc65a95670b7a0444056871d19ba4d743a295db062e41c40c881930bc22562088c6f500021b2406382190dce1714111874b0221171611f874b0255044606380010c9e19b4a5e81110b891b9e3b380010e3a50a4373476786fe031ca75876707f210bc42f84329017220c74047eb8cda0abc38147d58b162c9a3b3c37f000214742a783f909b22d942a6474b8e3a2d7408a47258d7a1aec8ce92728deb0dfc063821900021c9439b87290e6a2d743a586f50a9e213ca0b474b80021c9439487370cc2031c40589788e4b000496e80c68df7115c58d46f5822a08221bfc37f060a0c0434bc0c7057e0aec13d437f8dea1a5c64d80010d92031c10c837f0e8a04740908223022a546411f437f8dea1a5c64d80c70432000434386610e6a4d7435392b3282e1f5c096837f26111bd638e86968dcf0fe4a6d469780021b2400083650c9f031ca75879920e2193c353884f247204ac580858b04460194aed464f8f3253ac06382d502221f64615812b0efe52bc11143878c6a1c0a1bfc6bd23390a8678782891de509e601b89da82231a2410c87272119031e088871d018d08f6376838681bb143428c8d70818f000406e80c7047a1a5c13c423d822208f43738000818f08f4a9b8001018e09e4364837e84f308f41509536818f044400080c7047b037400086c9160204ac11e8279055a193a373c6b90df603344cf4365818a0d92063c6b90df6031c4cf44979f66367c6dd85091b95124e30181b70bc50376000811129d60fe439387250926125c17d899f01ba19fa24bc00102220fe439387250dea124e10b866d175d0a968dc8f3d08fa46ba150c4930479084657c912880cf019c25141118002044435f8211092e55fc37382a505420fe43ee877d0deb3104425823c8dcf0fe49dd449782220a8413d82cd0542000408880ad16ba086c91c81250ef21df48f486f4854300043738001022202a4a1495b88423000408886bf05420c34336849704210c3615b8b5d04360ad4a49421182220c341828210861b0ad413d421180020444150821b061a3684108823e8deb2ef435f86ff0de319a496f46ef803a3332108c111056e0842373c2a702211a6e1db82e08c9f046c186462981524c2a2e6c2af014a4e2a2e2c0ad042e0494292c8911479124e3648000872313f43ea846b281d0e1e301938082230004364811086cb030c38042f5a61220fa13dd2990159067e2ee87ea82e72bcc59087e7163504569a692388223045408883f905b505160bd80f0822b051408a867f022105161818110822b0454018819f022a00c411e81112942410c0a241158002045408882ad0c9e43243b382e308520e1a08ac115006205cc0cfc11906ca3fb20b9c111022a00c411e80010e6a051601f82dd05b60fdca5080a5104a56ac0788491286617442ef81fd033e10da08ac00102221cdc06e4111822a04ac088811505ba02940008031047a00fca5090431982041c41295ab094205cc0a28a47005e05bca1b884a82e72c0411e41158222000416e817304f6295c070810d047e1d1433086ed0db61bbc00881db21d604542e2427b82e608fc00086ed0dde55ecab9961e82e7044416e8001006208f439a827b020e05ca13dd16d1152441211ec27b21de275c8b74173822205cc01882dd00c232d400086f1104a0294375823d05b648242838745198226cc20583d7041203c42728b4b043a19143b982f505da43bc849911922e645ac8ab91750cfa1ad431184390cbe1d2c31442f591f2146451b4031892600c4877417382220b7416d801102e602940308825007e033c0bd840b01e108f637686ef002202940b98107261505ce24986e720e9049637a8ce0822b27143f389cc822305cc09581250d36045408885cc82e704941608173195608fa0b9c2ff00021cdc3b38278824b000417a812b024a3e047088f7d0722092c1278ec51f163e4cac1884b094250dc4278197074104ae6298c7f0fce3212092c82f06fe20bc17e812505ea0004292811b047a223c274812b02e5223e6e58b010fca374a417c2f50d3504a64f3870c824b0bd40948279024a1a6e34b800082530bd4000812901e61a5e156830c82530bd45798129023608f2094c00105ea2bcc17e8525111e05cc094812a82e7046c0b945258cc21494af294b685eb000439b8739060a1a6c7c08f831f2e3df47c88f930cfa1ad4329824f105e23cc44f89c50e16368448382f511de1a5a44fc7e70a26188ca5d8696905f314444f8ab28d370c1400087390e6e084446b88f30d36442c8e190c5237a016c3298df127e2146c28b82f50dda31a234dc69b220a44dc02d88a68d3713a434d8c7113da20bc634851718bd1a6e27487e70a36188c48388ef24f61a6c8ac910691e724f455c87e51b422afa46bcc511566227c882913700b646f4453c6b51ced227e28c8513189627a4626421180021cdc1088279060a28040ce8cdd0419223e2748d7285e30bc443288612476494c83b488b87f21f6a0b1c16322de457c1378f1a90bf06744ec42238446424c78d826722dd1e768b5847d22dd153e3ce854f1e35204624f80432acd202e1648b5d04320b1c27d48099db62d3c82a476393ce47b22bdcf95051a3e0a2a8c7d70af64c222a7c80b22d90d5e1ab90208a8f1e64a3342ef81ea0bba031c06316bd1416b3e9683286d13c691c823e8927)))) (q (q (ReplayFast.packedGroup 6 0xbee1cd839f060e03340288abd18da2d1461c940d2c3507665a88bb682cf030c1c08167078207f410281d9182e2c945d68de702d205544eb8dc483b30f040b3914303b22ab40fe8b31040a304403f80cd17fa270441f41d9840a07f40288d4f163e2e9c51683271d8e2c4a0b3c07f02ce0f0410280010f6e1ecc3dc842703fa0e04066845305f60fec5978aab17f60e6c0ec43fb85f612e41fd42fba2860e0453f839b1a2e173417d44b986120e0425c816913ae541ca1e8a6314c2141c6c8874709f512e64c58989073613ec25c8b6687f7259c4b584fb07361bac1fd8ad488a7033410280010f6e1ecc21383090fc2114c4d18bf7134213ec375871d0b9a29643a18c050d42141c2658bec88a7109c10281b308a61ab451681af01a2034c76383e515a6170468346ad884e08140fe898313020e6c27d8b6309731bac1fd445392b6257c27d839b0dd62b441fdca5907ca198c8e643c180fe0c1e184951883b3509c4eb41af82d22a840d781d8831b056c22989ec82cf01fc184914307020e7c1cd9519040a109c00087b302ce2dbc6a68ae119d627442d88777031a1bac3fd8a59124e4cc20b3c16703332dcc0288b2882cf1f845ec8ae502d205544eb8d3e80ff01fc0f883fb02cd01fe1cd80c301ae01fc07281991826450c1cf819917520c1c6f193b10b5654c425c8b20860f25046a641998186035c03f80e5060e3034183819902d6450c58d8c7f269e352a193c16b163e563c6a7430783320334a9887e113b22c8a0ccc39f033101fe061807f060e0e7c193914307022b5468b8b671a2233bc61c8bd307820f744ab432780fe0e7c1938c128b3f17846114327a2860e045908c85175235444fe8ddc85f72c745d28dd9190235344fe8c0e80ff030c06b8307073e01fc60a8aa9180e30345da8b2d00f21d7c10285f70c32253c28386ad17de0c9c0668bf882cf0bec219407f8702450c1cf83070b3e01fc5918ddf1aa627f4643407f873e0c1c2cf9143070201fc1028d4b163631fc4fe8dd680ff0e7c18380cd00fe31fc63c8c6b129e1e046228e1f18c101fe1cf83070b3e01fc6eb85770bee185c30c894f0f0201e4b3c81671b3901fe1cf83070b3e450c1c0875f140217dc30c894f0f02141c03f80791dd23b6cacb89da80ff2c0c57d869300fe0c9a500cd4b13fa2c6a2cfcbab173a1d7c5d18a9b168608142fb8619129e03342838b8917221a4c03e8326860f0e7c8a18a010b3e0c1c3c7459f8c16167ca98894101ae147425c93b1182512e630584b9106528061cf91430702030c30595310fc2250406b83db0a3a30546ef89fd87ca0f024f6c5c7240127a63db8f5c93a3286450d84fa8d2f1a5c4e88ecf04da3fd24f3cfa104aa3ea24edc7b71dc9013e069804e88f711ec55f49d99382370a4ebc5e70a32541a4e8c69704c2097c77149cd835626ee00f8aca9373144c6b949b3843a4c3a4a0cd510fc2354a1a1c21d0c66085c3228773068514a629484a68d170e841a2437b863e0dea105c20b0d1655c2193c5eb064d12062848480913f143444f464f850e193a3eac0452c4919fe1ce89408b9b0c0c3ea438f871a19fa1c4c38f07110c4614f8310821b04342e644938aba124a387c26d0e1d2676326915a8bf70b942fd4999820e3dca4bfc4df18b1238e95f88e282af2d740ab497d84b6335a264c507099125e605e8e3a8bf708cc2fd40ef81de00b49e249598a26358a4a0c17502a20c74a4b493d8d121d1248acfcd22fa158c8c249118ac64092447c88f0a2a00b2486c2eb106d12de97585dd193901b638e88fb096e148c1c886e900d92416135825120051f5638e83f916aa1c7445183f9013a1c842e987d491f71c6c5668846862302a418848f39a4a4ec467a482f905e358246bc5811ba121661f08858905f2bdc4178b84890311142d084630901233e201947a918f2c143f18b069153342445544c58962118c28488c711561312416c38f00fe20b2453c03323d5063e2d0818e913f034c9dc880f2519224660e95ac905b16bc416964e8c1312c446745838b064b6a2d6c60902da1ddc91493b0809f118c2d6860902da1ddc027937a911f101c39048838e4e21a242fc7e31aa1212e4fe8c14907f4d745ea482f9b1235dc0eb8bea901717145d548098d9e2fe2377c6ef004633f2377ccfd0dde004c010806111d11d9e2f781b30afd1d2e0d98d208deb2e041c680d68713060c486838919f51b9e0c28ed48d2f3b5481482671fcd1a2e168946e8cff1ddc996464f96060bac66246159bda2a722e2c7e3175113c676a902508fa40a21c3c90d177d0dfe2fb81f326ca185213dc27b00f201f45c5427b95fa01fc54e4111a7fe2d12063c4710d5100060638111057a0004063811105ae01ac10c82d306fe041c5238f73104a16f413d935d013a1664aed437f85a60dfc217810f10bd0006063811105ae213c00086c9018e04441c382d700d65924a53868b044613c21c3c0c702220b4c217839b0222031c16982192c9218ac31c872086ff0b4c21942a594ee0a92156c0bb24020734a4141938c560e1a0c8c1bb078904460638111057e2d7415d837f0432000415681911446524c37494d88323044434b80c702220afc5ae821903220194511419182220c0c37a80010d9219fc47d842b1011044637a837f018e086400086e70d921714111880b00ca) (q (ReplayFast.packedGroup 6 0x4217fc2ff00210bf617e801089070a1c38043ef850e1c0a142c287050905de3758010826b0a1c37e40b981720042061c44520a2141c0e9813f0186048c4bb80110532409206cc0d9097903f697c84e6800f001c06b8a311bca1d1c03f801100e2230a003c13516361d1c53d8a5307da03f40f883ef0906478c0bb863f174616342cb803f009615341938c7f094a001a07ec74714a60fb409a8b1b181a05b437c8ba318fe01e43a3807f00220ba46f18aa12afe20a476380fc94a728c46f2874700fe0044461c8c31a9504d63a382011462379403f801100020f3c09a8d4a94a304cc96c4a3d8f3e0fb40c84a31a9d61d1a465c8cb259d28b69dd82da804707f40114747946228b43a3801114f642144b3812494635004516cde51afe28b43a380112286352a516c3cd0001288e680832b0c7a1d6416c47479afe1d1c6f283d100011d1e5118d7f0e8e352a511d2df20fe19a453d8722943f4b7c83f8669275a1a9c2734a1b87fa569250bc00b142e0a2c1448e4c942f3a041478e48942b2dcc1e78bac940f379c1e78d4c940b01fc6c54521837606dc2904a01808e072c95b938093fb1a1c5ab427b80fe49ac13d419983322dba4f9ca93166e01f45b6427b8d921f12088c27b02211e368cb878d238127be4f989ef230527ce145829922a100a601489f3052644fc738915e93e7448c88b878d223d27be149911e819f04740a380ce85ef49f417b49ed83a256ea4efd1bb217e0a5c8b649d9830a098ca5c808688a7114c82b8fed052e40820c6c6c50c91006e00d818c83b3006c0ec40e78036039a075c01b01d513ce00d84f280db006c03642ad80360ab24ebc01b14450bd600d82f48723006c1c84115803604522a8c01b0aa104f600d813c909b006c42649d18036524a4e3c01b22611a3600d868c91d3006c47441eb803607aa4e2c01b1b6d270600d8b3c935b006c67f41c180360702372c01b0dc91bce00d86f2824b006c09249a780362f124d1c01b278d13ee00d84fa8e43006c39049a1803627ba4cac01b13e5036600d80d89327006cb09498b80362f424c4c01b26cd1c8e00d87228f9b006c3e64987803655924c1c01b2601260600d934692d7006c9b04967803657aa4b2c01b2c3d257e00d8b4a8267006c09948b1803622c2060c01b0181256e00d92b892af006caaa417f803605fa0e2c01b038924ae00d934c914b006c452414f8036053a493c01b2611237e00d92b2919b006c495424580360912462c01b24011e9e00d87a68c93006c324402f803600ba461c3cf0001211e6f486931b4d20fe14595528053460c0149164901318ccb2147fb8ff6435c14791508ff70a6c149908a8f7b1bec21946ff85163bb237dc07f194d1a8e0c98d468c8f431c86e8299213d190e00d84fb0c5618b438e93bb050a0074123463f817a032c31846399d064d0c710463180364d9c8ef45c9ab2a2e9a2d1c8091829160e4a08d4a88af47ec69e4327864e1bec28685131b750c9e6e584570a3236ba173cd0b040a0b9c1934525837635421bfc10b02460dfa220c79f2cc502ee05d8010887f034c64895a0887b17dc0f9946a8847450c008417d8ba651c2016c01b043630b2011c39f00fe180c97f92f502b2178401f88e304621b244d6401b8846008c00d802d29ee2a2a016c02d29ee006a016c02d088210fc0be8f9e804700b4220843f0f56008c3f084231f3e29f40bec07f02f9108e534801a80472a1c3d5802300fe00b4220843f02fb237c423957a8047006c5348f9e803705f400d94a30036008c545401b8846006a0bec17d0036108c52f843d0035108eb18802c82fb006c0168441087e05f429692cc82fb28f400d899500fe108a00dc02300363e7a014c78d2309006e03f8011004600b400d8441087e00a40be8525151620fc46f80ce8a4b01fc016801b088210fc01487e1150e237c42380ce82fb008c0168441087e29fc5398a8302fa29f448f88471326294452e85071e3914861cd832a887b00b43218647087e18c46638d3a8047008c01692370f79008e0118a5f087a53ac292443da9da287c01680c512ca2a1c2908ac129be10f44ff8a53130e28f466a89a6887b00b4a72801b005201fc10293170a42033a011c4c10c7e00b453e8a750bea57e452984450c6218e43518a870b4600b421e801b00465394a6f8965012a261c28b807b1e961e243c896211186231490987fb0b06172231fc63f0c62182c292807f0dfe421241fc02d087e211a3a3c3cb00011ab620f80008d43100ca02440583e61014105421185320a34108460d82b654aa2e6d113049a3d622e0c54b13e112e668a966d255e307a229c453052a0a6c81544539fce0a647fb43fba03e09b476c43c196a6457a0fbc1f71ef62c6a1c5c16d1dee0e2c97143278bea4c949ce854a86135a348e94307a5da26c20fbca1503ed001e0c18079000d0bee0aa8dc483ef367c28b8dba83b30324afe4143828605043f7418d831a322a03fc07f1199059e41282e0819b09647fd407fa9d603340fb807e819b030c0ec816722860e046448abf188e2ee41cf839b168e58f461d85b1276220cc916882711b24b6c63289df190618340668c6e83b3059c03f83090bca07641cf839b0612450c1c08c210f2e06cc17d8c35138a271c5a08ab902da4ec40008833104e4b6c62f8b4b18e2033463487b90afd) (ReplayFast.packedGroup 6 0xcfc0238b91086253743df86030cd23f3c10387392c2a4c945ab8000972319a403f83ef2b521aec35e855700fe120c8ce95d2971f0f3c56c45e984de17a25c5c3ef0bfa49d25c4c1cd06912dc606580bd005d1d6e7218e2f053638e2122c75b04892dbe7ac8f3f05263c5209dc13b06552d9e71e8e1b0ac639125b2c507064e47e40fb4b63a02a414c1478ff296bf0564af64b5d92e2178a29cc5930b1e157429c4b5b8b1216340394917922e2d6c149829b21112d6e8a7828f21a92d6677682931df52d5e0058b53851e38ba5a8c66d009a08c25a7c3e9052628e25a6d12d232a0a3c36490b28c37186c30c858b289129964a78a65262d2d2e4fa807e951f1f743ed858b151d2d26099843c9413120c35e8bf50cd23f3a3fdc7fb14111e0e685858b2b99036e06d878309892d0e4049590967f1afc33683ee967b17d451289f095f32be48ca878923352cee15a8430966b009400b8f7896670a4c8364b2d9da60a3c7674b29a756298a58fc71f0e7d2c760e98047098d0a1e6318286963710740004b1794ee32d2027c511009d0bc615f82f0908f211c643412b988204aa072c03701c92c4e01e9638937308644dc418d84360632306c5fd0c190436024810c92ef25dc03f4607843a1d4c32444c58c0e1312585c8dd1b851b060e786c0847b08f425749d784aa404a156c0c905590bc610c89d685130a2417843918722274209ec219027922a62868445031e03d445491fe961319b4333873c960750dc95a461f8ba6187a580c633042e19041f78b1694371f8c5884389999e3bba1c3c387166a0e245df49c180162306460828b05263a1a460ce81051a3aba1c4c38917050c2697485bb061121ce3228773068d14e6039802e86134ba418485b30b72498c29c86c902fa162ca9c428787fa571450d8287077d0c2697485b90b66162c43985f30a720c2438e942926ba1f5c1d085dd0f4226c41a180cb11824f2c4e0493d8d0e24f2577c47708fe3c441478ef495a732245a38bb903ae31da568cf3305263c32566cf071ec11b463688acd21020a6c8974acd851e0a4c85a4acb959620bc1e58bdb15ce35545ba8d4503ae34da565c3d1079e34946968bd715b234840eb8b6a95930e841fe8f46958b29047248abd9ca60a647264a4194820a5414d8e8694833abc14b8e80852329040058eaf0522393255cc6eb23392a864e3891a936f398473187bb1cb521ee2ec85d7136e21ec75549e996b21ecc4f44a9b9782409c7ba80f51dc10c5618a918095273b0c07c8f18952305840a9802e951720ac1d04a8786360e82313cef1052a3c62189c627150e0c4c7774a87852e0a6477946279e423bec14a8f40862b0a6c84c431385363c6a13bced11daa0924767400da4a649a41898315001a189c13b49b9814a01ac017434d80ae0d34b2949b79d76178a0c6c68103191b0e6968d2900a22f5a27ac4f50d8526163318c9292fb1f946cd490d8a62521a411c25d1e3d1ea661487a904ce42421aec35f06ba0b6a1edc3db05bd202e340868705b51ea61368c288c7f1ea431f89b68f53001c28c8af28c7f001c2e2817b1ad117164dc8af28b3f249c9ec454785d62aa21edc36105b90c9693a866b07dd0a1e192802e84171a3c32440e58ca211f44be40b181ca2eac058807f0b89039614380b181ca2cb410587990c060f6c05887c909b227fa1edc00701ca2cb410596010f51082e0728b2d0816039459683db041607cc000420b8a8e2e041ed80e5165a2614991820b0c7e035c5b884831e920f7c8d4454787b60394596945700010f6e0728b2d07b6151c5d583cf07a22dc44118b808a8f0f6c0728b2d2c022e041e58a2116e10f6e03f8b8110160a1e03f8b8101ca2cb42a380b1000e1f9c5d440e587b6001c48680e501ae081461840e597520f6c003890d00fe0a1c5d585f701ca08146858b9d1866162c3af8b71079e0f941fc84310fb2167c8d6490d850e2eac2e2c5c517010f6e30583db050f1e6430182870eda1f1a143c985050e24340038967248d2436a7587a997521f9c5c04287a9d62ea45c08799130a57ec84292390d4e035c092858b124e1ea45b883cb0fce001c94b890d153503f614380fc945b0a1c5164a1f850e287a500c28714012a0e1438cb694ff0a1c65640cf850e033a321c2870c8520261438f4e8d470a1c40441d9850e1a8a008c1d9002129f6a2e801080ff01fc0084193850e064a53dc287274129e61439288855b0ab40084a77850e536211ec287047918a6143862894eb0a1c92e45478a8e0042539c287252529a61438f5a938f0a1c4e3415d82ba00421e4c3c9002126b64d680108dcb1b940084a67850e3522092c1250021298e1438cb894c30a1c5d9445f850e117a52fc287253d2476143891c94bb0a1cadc49e5850e27924cac995002121e61438878875b0a1c1d64a59850e4eb24cfc287133d295e143901a94a70a1ca5e4931850e24c248dc287123528c664b801092ef0a1c8a54971850e566a4abc2872ae52336b1a8010918725c40084829850e570a3a3c2872b39030606080108e07255c0084701850e52fa37ec28724b1170e2e180108df30a1c9bb44e7850e139a375c28716991b8e14388cc8dbf1b8c00842af855e0042151c2a300210aa61548010854f0a9c00840c98192004214fc29f002109f613e801084630a1c11844bd8dbe))) (q (ReplayFast.packedGroup 6 0x14a425680a5137200bc346805307720e1c72c8e8b04a60ea462143b9851637d47018df71bde0ea4128834f077112b615585870b1e12a4252800b0516085c33882af0a520e5c05d89fd0a7111262ed85cf03a50aae155853708921c7c0908e4488930aac29b863900163a24759828b055e3afc310807f1d6e10e4716803b0092085c2c785930b0e112425484a51c0a14a4256832d24063a8c134818508362ce2256c00b1d66176c2ec855d078e3a5c1d48131095a38644dc8e6304a6310a256c213014226ac02a87f288930aac29b8eb70c72002c7448eb305160abc75f86571c5a00ec2388217148e38644d5885724a62264430844b0892130c75c849f1d7a12b436a85bf1d4606745b345bf84d64a8a155c639001601240e084710bb6163c2e7858724b60aa425484a30556033c0e988e1033a000414986048a6f18e400584710a6e3a0c3218e210d6e4b4c47f865b1d020abc9608e868a6f18e40058049042e17642c785cf0b0e14dc752828b055e18843e58eb50caa1eec8f788f724a626ac7098a47094a15742c78587148e26e42548dfb1cba14a437f453788e216fc71383e90d6e225492985370e3e048471c471f842e15742c78587094a128c38080c08a6f085c2ab858f0b0e15dc29b84a51d4e291c07c8e108a6f155c2bb86390a6e190e36489c08a6f002c10b85570b1e161c03f82af0c423abc29b89ab0a52384452384a88b7f196c31c800b0092085c2ec85cf05160abc31085bf0f9628e42b187bb0d66190c38f8a471c0e26ac42e87f90da51c7e2ae858f0b0e12a42528deb0a522c8c07a8e071372387437fc253190d190e2ae858f0b0e0304252812116cd18e60e082170bb615742c785cf0b0e4d640e9898b19b116fe10b855b0aae157403f82af054618842df80c10aee14dc31c849f163d18e62eb855b0b1e161c25189c31305030604680c08b7f01fc2ab858f0b0e12a425285290a6e218c2bb453798f20bb46bc45298e5e1a7c86f44ad9d6e3afc32b8ebf1c321acc2ed85cf135621743fc86d3136e21ec12a8d048383158437e852909b201242df85610a6614d429b8471042e176c2ec85570aba163c2c985cf0b0e12a425689c10152074c017808f14ea18b43388a7f2c120704106897707860cb418d86430c720fa47408e991d562d841358c7a8c873a1c75089491d7609ac64246398aae0a6461f86391c423a0c73f8b610fe112b62ed85cf24ce3dc400084ad0c0a0a4c188800a8c0b3ad475f89491c561ecc3f845bf8672158419f85290a6614d429b85d90b9e16fc3e581cd0c0a190c21b80ac8c872cec7b846058ac214a4299800b00020a4c72145bf89b214a62eb85cf0d92138a1b7cb531c710b9e10d807f26ba190a16cc86f0f161e4486c423d846201fa0ecc6690691005e00b81d8840f3be41478f14802f0b9c00b81c7884a071a0ecc01700fe0c0c2414017802e073421994dd140906061c482950c09005e00b94dd177a06ec0c086031196516a0c0c017177a01fca15848280570d7ca094017805619a400b803f0d9201fc50b81810c061efcb0a8201020e047410381d3264a076c4148a0914b206dc280898b092d060603f82e70d92285c0158669002e00fc404848307de2c0435e86bb0d7246741cf9591019e17f42b39615036e1d144c581d8805700ac0e795188057005c17386c900fe00ac1b7880903a614841a3402b807e01fc0fe8201028e3de200bc07f002e007c012802b036e2cd4100895b0301005ea75801700fe060624183f91369005e03f86c9142e005c33481810e4a0fba0c0c0170cd201fc4ab8a7705ce1b2450b839f0736180c3df92d90ede1da405381810ffa179450281c9084e467493a886b290e14a44d3401780fe29dc173839b0d92005c1a3823d0c0637fc66587c6847b0d1c1cf839b00fe064c4048247065608f41029636847b01fc11e890b14e655fa11ecb47168a1f845a0401780fe1bfc1008b3505ce109c0e78017047a20241cd95b312e908f696f87c70f360e6c4ba40178dfe07240e7807f142e49d4100895714ee0814173842703e2060c33483ef1f9e1efc11e891b05b2005c1cd87690ede264c0c085299016285c29485bf045232fa37fc07f0dc71b2490846058dfe3bba1b7c6032a150b9e03f860506de120c30182e7136629843e388a50cda180c96f83f3060d18161738431039a1b241a4436f8d920b9c1a481cd2ba50db63c5915285cf01fc3348b910c061efc17384370c0a10bcae381c929ba21ac1b6836f12ae156c38f436f86da01fc3348b910f7e0b9c302843712ae1b043b486e286db2e4403f86690c061efc17386052b8e10dc0e4842f29ba21ac36d895713262e44173842f29ba01fc21b81c90c0a255c33486030f7e571c43588892c2a012400b86db05b207340fe846b283e18dc91083412a660dbc1b5836d0d1e260c2df48898d92285a435ca591f9e28244358a7b0092285c2f1486b9412306c5b2800124ea002c1458e8485cf2e44334807f14ae0b9c214929885cf19a403f82e706063f3a173cb910c0621ac0e985df0bb610c4a6e866900fe295c3df86db06025854160804905ce306c5b28b6290d72e4421894dd0cd201fc52b87bf0c06011c0e5833f25522d5c35e86db24ea21ac512858f0002002c1478b9b0236048c44484a5092e39425cdca7b16ca306c7284b5780fe) (q (ReplayFast.packedGroup 6 0x1b1435c82b0846b2ac473384aa83eb0ad45de873e811710340d681f506960f7c1c2808b164a0f341d09190811706b411a9255106206cc3f1896d068a15dc591871d2c620c243ed8b11160e1e5404543458b6657bc3904235845a293421e8961026507d60fa8ad70fc62b52116caad0fc62aaa0fad35d0fed06b60fa8a95035a18520faca9d035a2a7c3f080b10f062a620e0c309016106b649a89650161049e030802e818316842a985ef1832131445e85648047049c0d680c103824c4401141c18382049a060c127018207064b787e112d103060fa8943024e030449b85ab0aaa10ec0e0894d0cf2251c2d6896883eb049c0fa81ad835a25320fac3f52b3e1c744b140c1818225340e0c127035b1f9c4b440c1927225a4093893307ee2944060412792d2049c4a681ad0fc625ba0d6c95d12661f344b1412792ba1e0c4b140c18fc225ba041c5930b0e07040938083035a049c2ec80c10852161c68580010106085c2ed804903ea0d541e241f5824e020c2ab822d040201fc00681f500160a4c3648a971c05020e093800d14aa176c2e78082824f155c00692630bb2175c2c885cf068a0124154812702361f447b88f7909c61ccc3eb41278382049c06082a924b6012410b81cd046a0d3c149800b06ab0acc05482b70a710d3e06081cd24b60d1411681c10aae00349318eb51d423aec7018e2b08fa06145c34235845a07042ab800d24c63a946fc83551d5611f45c340c185520d14224833f0666030411a81f500090d163369260845b1b2411683330aae0034931822d066a0fa42ec83450b220aa4149800b057207d41d887de868b08b42ab800d24c60ccc19a8a38845b030415481f5001608b419f8235052612b211ac1c124b617642e787cb03ea002c74a89491d5e3afc1d487b31aa908b60e09267068907d61548049042e0acc054848b056e18b452985388383155c006926300921b24154926704620ce4196862d018229fc0058b4f0bb216440e082c10fb1070600685cf0bb60aa419c81d3023e291402482310c5a0cb40608a7f0016496c364855724c6070475a8e2b1d2a3aec70b8e030262033a0e0c2a9009208c4316832d018229fc005833924ce496c2ab800d24c60a4c1f48eb31d1a389c7558e1102623a9422680cf030629546fc40cf887200ec13c8913112903062ed85d929850036006804d9136155c2b093c0801b176c2ec80c106720cfc19980cf00fe08b411a804d077207047408e7b187e0a8c00583c7075234bc62383d90706003443f41c181820ce419f8333019e08d402683b90d9a188410b85db0ab6173c0e0834f04d609a4128887b136e1a1c32481f506fa09fc86f41f583ea38121bed41705aa323a1a7c235019e01fc0608333067e176c2ec8557069e0a8c00583c729ae30f475983a91d2d0d3e0608339067e0ccc0678235009a14a41dc41c18382030419c833f0666033c11a804d077201fc151800b069e14a462b434f80fe09ac13485291ada0d3c1be8e8f1d2637d4261849f1d210d3e752834f1bf2130c24f8ea68a53106c256c1cd1c710ee674c8ea31d161eec1be82a300150df61d483d91fba21fa11ac0cf01820cfc2ec85cf055e1f2a026c0c106660ce42c88593009a323c1be8235058e002a11ac0c106720ccc026834b045a033c19f83b9046a0abc75043b99d123a0473d83a9001a4a4211ac0c1066601340678235055e3aba1a7ceb30aae0d3c7554235869608d41578e94869f09aca6b423588360ea4006929a809b08b4067807f01820ccc19f83390bb617642ab804d00160f1c1578eaf1d7e3a1c7508e9508360ea47a9404d845a033c310807f01820ccc19c804d11fa3abc7438ea11d2a106c1a782351cc10d3e2ad855d0b850aae0ac8386845b0aa4067c1c10b1e161c11680cf13824d6438f811d0dfa12a2067c0c1009a07042c7858724b612a42518159019d08b65a880c1855619c453a80c1045a01fc155833b0b260ee490180c1066a176c2ec863924ce002c1e38e7f1c4239ec6f98a2907522dac59b8383069e229a1dcc3b9055e0aac3388a5287730aac3388a53077218e400543b9855603041168043066a085c2ae821324ce291c7108e831cf63a1c7058131007610e41d480a11f76215c3f780530a6d0d3e0068818845b0aa474040c185560cec19a8471042e176c2ec855d05ca0ee431c800b078e291c36488c101820d3c24f822d1c4e3a947088eaf1d4e00ec32b89ab09864fcc42b422d80160b94460807f06760cd40e0822d07523a3c74a8e0d1d223a2c26180f908362baa116c00b05ca230403f85d90bb60cd41e3833b038208b420d8e9b1d3a383c75084c315b908b610b85d90bae156c6958983045a1b2a1a7c2e50d92230403f8217148e12b41a78e291c4a388c1d48528869f085c52385bf069e3a3c7498e951cae194435989d6869f01fc2c785910b26161c1d4834f1c2a14a4a9a434f875201fca0d885710da49ec10a834f0a52215472c434f9d3e0d3c72f45bf842e010c2ae80650a6f02ec0174529883609ac61e44ad85ca23047138ea51d563a347088eaf007619344d586b313ae215c72d881b0daa060cac043b98c720aac33883b914ea37e419d8e9904d20d542c9920300fe108459c43b980160a2c1cb807f0bb2176c1558335078e0cec2c992030b0e163c25284a90ce2085c2ae8591055e) (ReplayFast.packedGroup 6 0x11bc1c3820d1931115e9bf813305fe26f422b86fd0e79115e2968305149a0bfc18182f108ad051e10681472b5607ae0da840b03d511be0998217039a06fa178c4032b650aee0248a7a82674d74099815905761cb418282ff003218bc37486692c9a11ba15dc44f02660c1417f82bb26ba006438e964d02b20bc40ce89f485e30d24a998663166a4ccc4dd42bba6ba12240998171003218cc317862d0576113c17f844705e200041828303047e082403e848b0ff6159412d826f09fa27d40d0848d0952003c262448b93060a7450589f489130bfc099830526ba006431786650cde1c74b26873d09aa0564237cb3512e9113e17f82b9095508d63cf897082674d7418182f1060a04cc106800105fe006438e964d095627d439b87390dd219ac58b8b2d094e0766271823482670bfc181935d00320c34319871d0956102c1c386d102660762223c9f716b20a6c1478f1685e30bfca6f83030e3a4d7400c83a1070e12ac368873905e1105e6b180d317bd0d0e6ab850d1ab10c3618183a080cf010c04d80930a7e16e4033405d9bb6017460542f18cd22e2498b42e3839e21e215dcadf00310a4636183cf17d636240288d8284cf162c2ca84a52695087e2e885d310ea0b620bec5dd0e2e237a055c02709162e3c57b402787960f445738d450a26353a00cc01904ce009c17f8a7506061c7425587fb0156004c01f82f129be4214000821f047d02ae0be871d0e7a0bfc2558a75060602ac18493450a6a1334000823f07ae0a4410e86450ee605641a3429193860bfc3fd871d060a13ec16c892705761a3c2378097043f087c20b852916b102ae38e873d05fe12ac182895714ee3de417894df0156270c16c88e505e905f638e873d05fe12ac18284d50096255c53b93a71ef20bc424480ab13860bd2013c01902fa012c0138efd2b15009e17f826714ea0064398817d11ea0a44025830512760b8c2688027043a18ec32286a902b25a1c1a3402793860a442a882d9124e178434f868508ba54b46458aa7004d0b8e0258957274e585434f88de82fb1cc417f84ab04ce0bfc182801902fa255c17182c109f50b8e00c82ff14ea1cec48b829104ce0c140be94df00020f5c53b94a7166a255c398830305c64214b26820913ea0d0c43a869f0d0a30bc1864343839a073c84286a911be0b6437b80a7097e288cad4834685b3237c4e189270fad05f639d873105fe05f476684ab10ea1f5c3ed83d70aa21aa42c5859505820d0c72384a480330bfc13382d914ea006439c872d0e6e0c14b2684470dda1b7427084df07ae05642278467843a21ca227c303060a082411f800105fe13ec036892705761f5c17a85e111be074c233819d0972122c14e83cb07a2146c77f44478e5a1a9c4ab8b351b4205641f788090d761af4195919d068e261c5a1430d89160a741e585170a2234e200cc26700321cb418282ff14ea0c341f784df07ae2d7a186c6a70d761af48ce87d70aaa4f3216cc7391a35099e17f8303070e0e8400c856f0e72099c0008e9906120fbc35d86bd088d099e17f8303070e0e8400c8a750b2615bc186844f169a1ce4396830504ce255c1f78193162e29dc35d86bd048e0b62223d19d262d0b66b2689c507221f5c42693d71595099e39684c10612137c11f8267210242dc85782130d6a19dc21c84770ca21c2c48388ef113248d434a84470e920b642af959084cf093c147826721c6532c786430d8e5a0c322b7c56f05fd164e17f87370adf15bc10d82b509f515be53a86d08acb0a6c10f82b30b9a099c1278f08843f0a6c147821f0ff6099c78b455583a22802294c25b166513f630782b30da1138e1e58acc898b2ccc20b444f8da21ce48c990b1051e44aa155c3090001057e2e8844e804f174c3a8877302be16dc2fc89f90ade1e9419581391399006618282ff060625940138019042e086c68982ab285a1b42256c60320fe2a0a245c8210a36490a0b8ccb1058205c220bd07b21ae096c77d43c5878a2f2c5f483e519f5028e0518417047a14ec7b84457a9be2b2a226d1c1139e46ca20bc0a30be608f430c811f1ee1028e24593950b1616e42dd80a3089a0b9411e89ff262e421410194e105861c9c565922523764694795841708ad028e2459271272a16e49e785bb0b161624226823d0fba48e49ec87d7056a174c2ee861909fa047c91286f913fe0aec48b80a31596496c8dd9105235e1d948dc444d890611343cc89f114b22772255c0a9056a1f6c8fb897088af3cac22b8f490b460f2c42c448b847a048c7b8444d89061126334924687eb1f8c69543c5979634b211ec3c5047a1794212842b151e0fd4399812314c90fd61e285e50856109430d423d8bca0f141fa823d087601fc215831113e908f6024823c87eb112429d85f308762b6c1e2807f089a109421583110c2e30cc2c3858b0b1a3f144fa898f1582026c184807f06760fd419683af0469113631685f3087601fc1028c3314fe3baa224c5f308760f1403f91f30c32161c2c5842b084e22143ec85e102fa19cc3a382b0887708141fcc0170be6136430c43f593d2211c5b7436d95f20f7c149836d17910fa63db8de887bf0f7c8d08789233d0f7e3c8878b23ad0f161fc83b9840a10c211ac23513e50e0e8488aaf21d90df68b58f1b22de273c8774355835a05a40b58aa2869f459c20f9198868b))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1c31c803d237603e42748b0d23f2140c68681f708da346c04a403d80ea45c47ca90c30c7200f4884805b04924494424883d014608948d9849513c2026a051d0c300ea45c488482491f2a0ac431c84c7194a46ca01ec03f00ea45c486186392136559c8e08471092a194c130915b236623b401e9057107a077c8ec40759f2a430c31c8eaf00ea3d0401f80a3053e44ec44e8857247649ec07b91bb041e1594884909b2ace0c5c8e08495232e194c8d98265007a47622b2d15909cb093cacc91c0841f18e4000853f117503de03380751e82028c7ca84e9053e44ec44e885d111a1ad438386390e1a19f488485612996537c5b240a380ea3d0432d856480eb01d47ca90c31e82028c07b91bb02860a7c89d889d10ae48ec5dd91c11caa2c4c8d941438ce618e417f40a39f2a430c31c800129be06b403380a3000218e40118055041e0a7c2b0913b014259d444e84e509d2215c8dd923b0a962eec2dc894f2382073472a8fd929e6050c2bb46738002081482b465b8c721e040004647948a415a322c563019d190e37e82a28c77198c3034639a0ae188610180008b3f167c142461b84da097c8e086fd2185185693880008c1f4d7c00045f98086504c31582308bcb1e942fa92052b1619a439144c9967e0c244d4410f80c2043c67e40a78cd2029c2fc84c90ab704347e744c98bf21efc19f84d3039a138a053c0a704361322053c0a709930cfc26440a7814e1afc4c985e48417156c50b821b0d7e1922053c5f90dda1f043df8047067e19a4307872b0e6a082c50080a7121a27b2105c63b0c6a16442ae8a17041602a4121460f8bf617e43df88748c0b02d427145fb8e2a1d122fcc33f0992179633486bf07de134c2f2863726d117960e680a9067e271c27145db942e17668ce9210821b1b6c36f86e1002e163c7b886bf021a49cc36f458f8d7e1b7c086808d02461b8a086c08d0dc2005c36f86bf0db6180c09081c924ea00347b88a16801b163c35c810d001a3502046c6bd0d7602342ebc6030c32072459e45cf8216046c5ad408d8b9e1aec35e86e1002e124c35c93d50dbe1afc36d86410c5a29d42eb8981011a4b2cab645d7864e3dc40ed45d59f4a1b9c80f45cf8d921b8432086db0d721aec35e86df0d7e124c2bd86a7233a2d8a2bdc0d9017e07da06cc49701b207da291c12108a513260e6921087bf0a441e583d11aa90b9e27d866d0cce15ba133c57b1f0d009e0108633042e2c0418488fb09be136400081db004e0b9c4da899b221e32d413387dc804f148c062802685cf00844da899b196a132216cc2fd0e7e0ac433382d8813b01fc451871d013a0b9c3d18a2d0efa592a1b6c36d07be1e441498bc88b9b019c64245c78cf642e434c45c5a0b641ac14c902e8b7f019c1588ac5285216ae244845288f711ec5a3401980321d0a2d1c55727a6309c2db88b10b35164e12f85fb20e5115e3d484568adf019ca294127807e0294093456582360bfa2aac763113913d642989aa899b133427a401180221c422a8cfcd1f920a6c7d744c789aa012c26341358cd204d22a3c53f0d5114d62f98618826b1afc09a452da19a307a294c6e909f5148e50783cf1485148610d8b008a27401414c8ffa89fb1bac5ae43b7876e2d72271c9ed1c5e38cc14a8e3889c30a6c84844c58c5a29d225cc29905263f02255c4b9095500a61588a750dfa19c401444bf85163c5a108cfc705163f32014c0290972084441f878c895744fc2559184897344fc14c828b22a912ae1499122894b2ef41de92b688bf17842ed85d50776117a246c52103a5122eadf864705360a5c8ba41d983b2360a237c7870d9e2e82105c58f0ab6082a06ec0dd1acd04ce0fd813288af3cc48568ef0889f28343f38ec0860b162c593892683bf077c1008457040211bc59041df891a001c172844f0916072415884890f4a33440b881cf117e02a42018305018a032c17e81df0b8a151c4c4832113451236101891c89170b9422782b1039e12240e48403119e4efa244c0a90dd625c48ce446f840a07c400380511551115e174891d190a08140f8800700a22ed218ac315052e0a6486243c383920f0c55c444f94822af218ad1c7052a436a182c6a10e8d0c0e0338b1e85ff019c7b840fd91ba2b042fb843d03e627fca2186ef0ac202f426c858701fa2a0c3e2833f088d0bf610b821b05610bc6b0885e283db0d1c3ab832a82e3277c18a8299052a43520a3c6b9124d04ce0998af481cf039cac6802e826707b40ff8aa500a22bc2041c28505f9019e09986c90033113c38e935d028e04cc00c86670ce2020c17f889b060a0c0c0b894df260a019c1d0838715f204447944171810600020a3c0830bee0002041c13305fe115c4de82f1010611bc17f8133137a0bc4181926724b6073c0a38d2f1a521f846964147879e362464a8005270a0ea4196903a81070bfc09989bd05e2115c0418217060a0c0c172814702e2056453a8049161211bc14881d30bc22314b0a85c70a4612241e78d8915ee2fac62b8d61125235da244cbd71a5a30f456c8d2112523492237c3d1061b0f2c117ca711a9d07660288bea828f115c0998217060a0bfc18182f126ba00641178b0908de12240e9820d028e337418682bb070e14d40ec8ad0891304cc00c86710c5e0c0c0db832b0d1511be18183050266006411782ff0672) (ReplayFast.packedGroup 6 0x12548e08fad2365002600182bf238d000e31c80030046014c0044023800618e403a8023005236aa011c0230c722aea004d171000600a48dd802d0e0e18e407c80fb05d601247ca8f4120ae029415d80610e02043c3a0863f1a3607cc0a29396800700a48dd8023005a0aa415191712276000c7ca80f92229000e00180451e81000e01682a922e20a8c89d86b5005246ec024802301f64294179800300122194430880324a60bdc0428273221211fc16989b92382449c18e8cc8805300a47a0805b22e2044c07a8f95005a1c1c01e91090146049c15182da814718e444d86fd01460aea093c0291e82016c8b8811301ea3e54166913b007a44240118ea8807b00a47a0805b22e2044c07a8f95014a00b4024803d046218ac09e9648807b415c0148f41025e07347ec86730046049c8cb8185007a2ce2093c02d00523d0402d91710226012407a8f95137201ac82b8673042e3abc0938a8a825f00a47a0805b22e2044c07a8f9505a610648d44127832a0684aed835f0559044e339805b22e2008c31c81130b0a465a089d0570ce6016c8b88023005a1c1c31c8eaf1566000430881ff08322aec8d4873f0a7e199c1b140298ce600a2087c07f0086085c05282bb104a05ec85183f703e218c2014c127221200a4030805b22e2043c89d86b5005a010c01186390226410c2388495238246cc32885c713ae130415d4127805a085c02d810f0052049c030804322e2008c31c8eaf0daa559c18b85bd02de123c8cb95db0b360b4c1b991a9077e449c20a8c3c8053016c087913b005a010c01186391d5e3e54050812f22121b54ab38811062e060c23884952382465c8d9865122b623ac478925310fa45a42fc802906960e62097c70704660b72087c02d0546016c31c9171123a00b438093ec81ef0bfc15440a389821132011c02300b700b431c82a900a719cc17f402380a63e54016863922e2028c8cb80f71e82015407a861b00460a8c19c913b065a3f6410980a1113a4624019805a81ef00b402491710e0e18e407b86d5221209548e086430ea903de01680a3232e0cec8e486390306066c7ec80f705464d6444d84c1099e46ca07bc0a3232e068c31c802d00925a0c8b880530e0e3abc89d80f723820954884806507b6576a07bc0a3232e066c7ec81a30c7200b40249683067647240298f951d5e199c37e8505113a3dfc6498857236611c445040a3805a01248b880530e0e18e4757826b04d209448e08f412212190c36a94172ace0b7c2de817509220dd42cd4053805a01140298f4080b7219c42b40538c72014c8b880750551014e024826d04a64704884806b294e20ac4dc4045805a18e402195ab007b537c000402da18600f40168053008a3d040308eaf20864704127826501464422022c25f049a0112029ceaf0c7200f4016805b0562029482b80531e820bf409380f700c20b348d4812f221219f48b890c30ac21f548d9865f044a20ec422927d11a6462c8cb819d021e11c424f915b238103de01f81cd0c52072424482e3077a06f4aa390a30a3e043a029c12f221200f402d9171005a430c31c80352ca6014c42480af107a03da0a1d19d077a1222097c03d00b60b24158405380b645c401690c32ca64b1c029405ba186016c7a08035005a00f431c82bd2212463c424883d00a603dc057c4d50103012c53d405b807a016c8cb8067057a0b0488491a906a2035cae28377063a049a02dd0c3007a24947ec80390c72196c17f802d00b611c424f91c10ca619dc4a8405b8c72191a016c03d00b63d040168eb1133100b601e90c3232e00b412e824b008b45c415e9108805b00f402d8f41232e018486186391d5e050c7ec803903ee02bc09781490cba020411391c90c96197c8d984991e4e01149cd856d0ad600b40b79437035207245504149807a0b2488490c3107649f411b8410825f07dc86181431fb200e401e805b1e8201848dd86392382194c33b9673108221141a4881d11a61a64238847723660114337845d273600b42af8183025e05220fbd0c302863f6401c805b1e820ac432d863903ee20ec17f808083ef494c93e803d0c7244ec158865b057a442417f8274828700f402d8f4102b22662040c2212185016e040805b22e200f486182bd2212050c15b913a8287093401a82f710760882040c05b028645c203ac2ff047a000202dd1bb21861c1c31c82e501f6097c02d87411575016e01e82e505621c24861825f237603ec01a834d08e211e48d986650096185422e403da1863e5403a9171056200f47a0803504be016c8dd84e901023ef443288612476234430e90a8810345c48dd8f9501ea02a43838eaf010207dc8cb820f22120d346e4847f08f21abc8e091b3050a48f426e84d10d35083e8b891bb1f2a13a407a87070c723abc55a85030a02343423685d10bba177c58e82c70786246c1af91b3294e1c3c8e04081a37613a407a805501021ffc468862281ef39a48d9405b9f2a01d401e8f41218603dc02d41f7830a451207bc07522e23e5401e8f410c7203d4861825f0b7e2aea02dd17104be43c4029cbbb044a470472a91b2807b01d48b890c3007a016c07b805300ca44241249125109220f40fb82252366395413891c083ef00fc15880a90c720aac7bc40f780b600f403a8707137d028e18b919680b701d43838743007b00fc03a91711f2a)) (q (ReplayFast.packedGroup 6 0xcbc246415580fe019c351409d802e14a42c14053885610a40028017025e01fc0e68d13069219a449889d0800b014c842809d03fe0014107807f000210ac36881f1040207f40e383cf0fc206645ec8ae50b9a055403c8b17088d071e00081f1040207f4172807f038e01442e681f71429083e04e800503fe4214029800124b607c410081fd08560b9403f926706da173450a81f7079e019c4a041f7964a305c03c81f705f500160ff807f041e07e4196833b0672226c00080051eaa418483583d32075083e5a581ff862202720dec1bd00063f0c1468fc883bb077425f8f2083bb0a4c14c8f0a837b12e4108409d8e9a0274100807f1dd60274100807f0342114a04ed08500a601fc0de809d05620cec15884ab000254c428e83390dfa226c3d989ef05d207743c483e9122a37820dec07f037a0684775842705fa01fc17385be83ef224cb0d41c7982e2cc41ca8bb880a7014c00341a1898a29fa04ec07f14fe1b14363888a80a7019c0de805304f601fc503800080a706f413d8ac7013a014c03f833b084e29d437e862d0f7a12ac000878913dd014e03f843703fa068437582cf058e1cfc3808049015207240e78052834300042e481a1071a059e0b38293051645920dec5bf00fd068668c83cf19d5060e2c8814282cf445c14c912e825f09ec089c5ff2b16060c09781cd06820d240e480cb017a053c2b086e109a61efc95b8493142e28f42148112825f04bc0a78183147a10c406585610bfe0fcc471830703961efc0b392b6830706842b081830562285c3cc92b6834315840e492110307071c0a7417ba372453414790d2829f03140a7856109a61e6417f85da82cf0dbc0054127829e13642698126829f17fcac540fd81622b046c28d731aba01ec0eb80fc829305248a4828f21a1052614d8293210d051626c84d30bad03f607e8be6825f27d42b041278f32175a08ac21d068d044e3a9832b0eda0cc412240f7acb60f6206dc11d0c51028e38c8ca9127a059a045c45f0949014e10d83b7059a14e2011c23d00461b3405185f7260a537c0d68a4d061258c402980f70aee16949ae94290e3a0d540458113160e2bfc06d8b24822715dc2fb9305149a0c243f18aab160a2bf43048ae482231e846dc410fab221d443a7953881ef17dc982830907d5014eb1880230d9a028c2fb930529be06b4526830912962bac57b8af515da2a9457485ef0b6212c40b480db0a1215dc2d9964709f60f74a148ad929824634afb88308047008c57a85f7260a2ba41848aeb29be06b42d88a4d154a05a4b188aed01462bdc00487b701b6014a011c5f7260a0c2407b85b30ade1c742b88023178503de0518309118e028c526822d001258c405180f71622537c0d685f7260a028c184800901ee2bfcaa58169105a2afa07bc3d1079a1f8c2118ae4814717dc051958a81b7142425884630aa617ac22280da81472934b1880958e3a0454033899081170c2400b8b0f12a62bb408a8a1a80eb16dc681406985fa1d0c39f805b93061522022c77326d253ca01ec14f2a8d006638e8018801317dc98294df149a58c411e8309001200f40228af517062fa46ba8d5f01a601ec11583eb1af5011611e9631149a537c2fb93050012000c842882f061200f43d88045154a2bb4574850908c6016c41988b509da1c1c42794292679016e18488871422014e1f58576808b08f4b188a4d29be17dc9828009000642144178309007a1ec40228b2b16f62ddc9b588b30d3a28441f58b7c808b08f4b188a4d29be17dc98280090006421441787b1008a2f842b7935d28521a4467a897311e501160018a4d210a58c4a6f823d0bee4c14004882f061200f436787b10f6a1eb4286804517ba01ec2d8823d0ade4d743488bcf2636248ca774045861208f4b188a4d29be17dc982803d03ae15fc0d984231a4100f66b18aeb1ad62f7c6ab81d716f1002603380090fc61c7439f94df047a213ca14803d0c5e199c33183a1136100f6427873f05fa17dc982908529be00f49a587d6807b08f446f809b074258ec3438f2922be43f4129847a804742140118751096500b65928dd501a6305a011ca6f0be21dca004c71d29be213c11e8387109e17dc98294df047a002404d83a11e5100262fb930529be0442001c003238e1c740008003238e008c16191710012537c2068421232e101c1d040098002002431c823d15e5008e31c8009000208f4579800129be17dcac5823d2352002400191c70c72022c20c9171057256cc57283f515cd00260008003238e1c7401e800922e200b47ca90570392008c30880f51e8200fca6f8003238e18e47578045012a152c03187cf19a10116339802d1f2a008c004917120ae00f40f98003238e3abc29986c10fa646a420c8be701a635ca01ec5f7001245c40168f9520ae008c07a8f4129be57e4657402d805a07cc82b402d8046000c8e384f90c723abc05284cd20ae18448ce87cf00d1008e0049171237603e407d8f951e820004a6f8998801319cc0118f410006471c15c913b0012442431c80f72186093417f82c5250a3e52014d4df0161008e82b8009221218e417f80010006471c15c913b0c720aa40118029148a073c98140298006471c01482c51f2900a6861919704964a12011c2a92186000c8e382b9227618e439982c51f2a008c04d89e1236613944874023893e) (q (ReplayFast.packedGroup 6 0x1451d43c3800a28ba1dcc00518a10ede002894a8743001451f439f800a28da17fc00505fd0836002820c873700146254399800a358a1cac00517bd0e260028d6886ef00145154375800a2bd21b7c005159d0db60028ad886c700145754355800a2a921a8c00515e50d360028d74868700146b7432f800a35ca18ec00516f50c460028c4c860f00146924301800a2f8217dc00519e90bde0028d7085e7001469342f1800a2df2172c0051af50b8e0028a3285bf00146bb42db800a361a167c0051b050b160028d7c858300146c442bf800a35b215ec00517610ade0028b78855300145c142a1800a2e1214fc00516fd0a760028b3885370014696427b800a33a213ac0051a4509ce0028b6a84e300146944265800a283a122c00517d108f60028be4846f00145f34231800a2f8a116c00517ad08ae0028bea844b00145954221800a0e8210ec00519f508160028d8483fb00146c041f9800a35e20f8c0051a5d07760028d2a8303001467b40b387120604150404d80ce01340ee889b09be0ac426a871301661c7451a41dd89be0bf2059c0b30e3a167a026c89b009a137c03382b101521e944b8404d800a137c0ee804d158a0bfc0ee804d09be2b1408f875a83bb13448ed4091812200220eac6c90dfa15ba0d8c633042e119a093c5a70bce4ac2081cb1508060ffc1e44095800a0fd2004c103001202545268204812b040c04a8997024e25945f94127812a07e400441039b4a002404a8bef03ba24fc0fe4095812a040c6d38a030011040e09380951a6600241f081dd29be491c6d280b10eba0eac92a883311aa21dc61280d7071e53bc12d8c60812b0024102935f2c6207c418481270012008c0698095142634c469a94df096214345b687e302d206c469b4095804658c40f883090012025408185810fc63642081c0092c6207c4069892f106a20541848d9329be14345c6810318c90256b1881d5012a2b6a093c009024e08120fbc48307a207da093c21d024e07c4a148da50012108c3f18da71106287a10ed42900123694a8f81fd8fc6369a093c0092852108c2028bef1b4a2bec0fe8d8f0fc6049c6d341fd801207f444f420f87961c0a0eec205001300146af8005001201740ee8a270fc225946b04009800a083c5ee94df16ee08746ab822103e208945748343144e05a425880d3001235840d8d0850f324e442c5892b0b810026002822103e2083c5ee822515d2034c10e834329be2ddc6ab84b102d2289c2f78d5d04564e443bc877d03621e142bf88ab0f5e50244ca800883630014a6f8b771abe08746ab820f17ba05a411081f10962089457480d3068617bc11593910efe33cc1c687750b2217dc0d881b30bc634844c680b5078e0f7418784728457001411081f1043a355c1078bdd29be2ddc3ca87a50e9615fa112c00526be3572110c0052c62357210ec00506123572108c3cf0005083e0028a4d1ab908160ee87e70fca0174000814f1b5228c41e58d3483bb00146ad81dd053908061e58a3100b9077652781dc83ff032429b41fd87c20f8c6618d3283f31f8c5f841f78d9e000a0f8c0051ab207c46cd87e31b3107c60f88d9514921f346cb41f1800a35644be860b149207764b2805c838f05ac29e41c1a05e24447d24199a2da3c6c23c916a830718d43158a7502c504ee0dd813a82cf20243348b8b2b21058e53f82b082ab00146268bb10f862ce206ec00501ba14644ac414fa852017206fc0df11d104d67e4951b026213da042c2b11e360154068808506ae07347e4951b0ec21a0a097c33b05960ce419691752232455c7e481310c8904aea6f81c1172902b60b492da80bb001402e80ad0de6001410b821b029d0176003812b0f320172095c05d0c061f1c09787e7150a017484280010256287c1e58d50825f01743018799210a1f1c334855b000a017430187990f8e421451d812b92ce049208ac6a70fae49d4493407f8d5a2c6c8b0405d800a02b2029c5d32a01001600283010f1e001200bc497122d00160aa8005285605540028115025e109c215812b00a601fc05481cd002e2b1400081f1039241fc0e781df0a3a233c2a893930f4a545c178858b123653cc84b833109161ecc2b1805c802f04ac09781cd02aa0454029801709a60014213807f1bfe04d41a3818327250556102812f825608f400283ed08660ae4abf412b825604bc1fc812b002e18040978115000a06ec95f87a52b6904be029812b022a10ac00b84d300fe285c102919d0f4a0012095c11500a601fc2be82b0822b0454002812b07e256ca095c12b022a0014968941c8257045400282b528390456102811500a62d2cae382b50771045621d8115000902760b1816713de09bc0ee405380a60814002809d022b0fc48fb95b3057210ba04ec00500a6109c196940480a701fc53a862d00a64d6453f86fb0c0210c419c92be80a7014c0fc8425065a0efc11e800480a7417c03f402785622b142d54005800a1b2403f8053013a04bc01384272421009e0028053013a04bc1cf8027073601fc00b80c509a6285c0898601086607240e6919d022a0d1c3ac832b0a52007c4f28a79025632d4a87402780fe005c50b81130c0219a490881c9084e299c0138528825f014c3a6409d977a0012029c005177a001400b812f02aa014c0fc8005002e04bc300807f084a14a404e83af14d2) (ReplayFast.packedGroup 6 0x4d413c4057913600c201ac0310dfa00cc1428023016602bc26a84c704ce03d41554003806a00c402b8077113645bc877800305861d948b540778dfa00c202bc003058600c40198285004603d413380af0dfa02ca01ac03100660a1401184c726b2130437e80b306f900c6142802300060c4c158803105d20a5c07a8f7d05a20f9c18a403185622b14142802300620b2c16482c706ae47dc244403180660a1415884c700ee0024104831321de015c0188023000600d40e6835705a2056a01ac023001201ec7e49093006a0ac4001965f1076210493e881d029a5604a8d91570cc61d4c0c6918f22e501de18990ef00ae00c400190930cb200d401982850562131c8b580a908e201dc7bc80471f92020435b844b0916597c4ec883b10860f0493e9269100e0cc404391570282009c1d183190c4a08e2040c0032126196401a92d31086089a03bc033009b14cc0004033850a008c2a7804d00ee0734001808106260ac407d82d11f92424c8b982c90066196401890ef299a463a040c6fd1136037a03bcedb01f64082026c04d08e20a14011854f000645b479e817105d20a3489b82d1237a0b24882965310a2234c4ce86fd2371013614280230a9e000c004800705d20a340268f3d226e01dc16891bd05921ac473b9104809b000c1428007051a008c174854f01f614446fc831305563c3c76d82d11e860b2416686b11e063ce4732890724f6207c1a98f230dfa050c26880de800f008c2a7916d03323c6c28d808100f6013405894df000d0a16142967b00010d46a93800085873c6c1468f0e850b000416185410012031409082850a450b0e37e8522854b4dd49e041e9a67200020b9c8dd0001056e8b986b11ced02ce17580f301be07a41e382a51bf202cc26b84d900060c4c1468f0f02e600040ad94df0a664d0411b80b100120cbc0eb820482e702a40b984fc816737e405982ab80060c4c14693591e1d02ce241810d09ce3f3c5de866d0165029e535951529c6029c18941e985d603cc06f82a500023cec18496310a7e293453b800921f60d5c76281e9081a0fa422280d306850a96152800105560b0c560800900f600a2161c0f314ee29ec2fb94df008e02c421e807b21f657e400442ab854a000407a82eb01be141c1ab8e111f1e3e4c308847d00122b0449684a907120cbc23096230962537c0f988b3016208dc4568a4b2812077427382da854b03d417580f301be0aac53b80012c6214fca6f8a4d00120fac87d807b08323e3c22282f0850b499476d905508fa4142104c79d1e350806146864d13ad079e26488fc83733b6c76989d31dd23b940d6c6b301ed069605083d4830b05dc0344147aad60e1a08bc8630b1e3f3a046c66b09be218c1b2808d1f9d042e7f6826120a902de829905108ee4152044c049015205cc0e986011ef203cc2fe93c10c0606841d18117035a02dc83080890b8a158c0a383b1065a103c0d2810b05e1051e0d693c10dfa0612044cee52782418401b8003035a0cec19a81a50216412481d9581083609a440e82f1056e20142228088816f045cb428299035a4f042e280b7065a06940a341ad9f560a647d34185816e4184772906520761fb44f140b7853241448198ce7016e272a08bd3c1204a40847d2902b030a0cb419d901d022e17120c2d02b278206942ea846f2d0a07020b9c1b903761314142410bab4e0a640854147a07e3e9c76d8ce7030a11ba085d03f1f4e061476d40df894e0a9400440b78d9e1e1a00bc0b7017e037c10d821710c6005c90840e58a86002200bc1b50ace086c10b80c5017e218c58c811b0246042c1bf858d0b2e079caa08067058620a428180168157514435540238156008c22080e5004602ac8ee805c8047051c055802312c203920a3c001015605cc100814682e702ac1db896502e5051e1ba894506da02ac07287e715c103960728146815706b41a880aa835b06b4104415b88022d22055c3550411006ea96876b0bfa0dbc19d85b702b6520464581b70372177c1eb866f198e168c4c3801b01ce38042b084df01560bfc0b8436f8b6e17f40ad9481086a006c9ed436384420e1c81f435580462c8a1a8c7e306e9083e2dc8008835b008c1a840e587ba0dd4072840708060d52072c403127e008c554820f06ea06b41ee840701c906b60118ae281cb537c0d681690756240441888330d3a235443b94df035a0e4c923875d0f3216c401189670de61c0c2ba87d70c9e15dc3ba80d72c421e4c072835a841f24fc1ee802306ea101c20183551552035c571820f106d0d56923875d127e1e64a6f81ad06aa0dbc1b689670de615d43eb83630aee162c2ca94c1106220cc34e88d5104e2844b1094ef26e6002422184b4884f4c0c004437586ea008c590437586ea2c84518820886eb08240008b2106ea0f2c8ee8ae4884b019ca5940f78caa1eec07b86d288330d8c03d82b6828f2b6c923866925ee051c94c441782360ac220ad37f001103f63db9214800b001407e43df800a0f7a099c0050265076600281d8878b00141e24411800a2e02206c005082d02ae00280aa82e700140b94291800a0a42202c0050d850ffe0028ac8870f00141c343f9800a2a1a1fbc00511e50fd600286f487e7001447c43f1800a3d4a11fc005047d0826002820887db001423a43e9800a3d5a1ecc0051e550f4e0028c36878f)))) (q (q (ReplayFast.packedGroup 6 0x38c07489c5060a00b427e82e7152257b416c402d80b2017200dc0210002006c067802d0826102c03f402d8002053c01680cf003601741cf871d1aca493499a8187138a1de43d180598ac20612016c0b30135006e02e8067029e00b41388051017e06041f2805d022206cc1678001079e07f41cf802100c2218c011823f035e03ec00d815900b227ec195408f82220594537810f0add01860a7802d04e2014405f818107ca0b3c00087b303fa4ec441988d5104e21dc030813301f653bc9b9838f04b608fa030c23f029e00b4079820d017e041a016c05d26ba053c016800100c23464227816d1636104c6f38777276220cc43b835907520c3c02e8111150202cc356802100ce1c748b0901f1cfa445c1a782cd1f0a023c011820d01a605640ae8dcf00b201b408c408f9502379c02e808f03f6373c5d384eb0b6216b2010c05d28520174010935d288a088206fc5bd00110146073822a805b0184117402181be01749ae806700460084000823f044204540ca810708261ab4030844f00a2379c6aa8a8d1a3e0f7c0d992a10ac248b403188d90a32049c917800912be00b2028c0610d5a0004209805d26ba037c0118021070201446a780b31a322a040d985610eee05b49d8838b00c620cc1878877055a0d6c11981231b9e1434457412388da5702083c00105221584064810701ba039e073824481bb000408387b30f5e1ee43db8063080a01740d980dd074208740fe83c502da14642bc937d069a0b9408cc95f2a99037602e8051073e06049d88831106622b446a88db0012257c06e932905ed04560ac93d32a72174c2f08c8c820f076416040fb85420a7c3f082a881bf218c06f805d0002019c0a78d65052203ec0268bbd00ba019c90840fb83aa017206fc14f000201841868862811f019c38d949125d614c43a1866102f9018e1f980631b7e1f8c6de40638fce36ca010c05d0042019c38e935d2852041c08e80190e8a2ef4a0b80de80c300043f187e5079a3532010c02100ba4d741104021807e5a0c02e81a303360e74010808f00ca018400f80670e3a50a4a5086a705c207d403189850c8607b2010c19d073a068c010803f2d06017404b80670e3a50a40df895f0d4e43ecaed82dd05c22ef436b81f481cf1f8411e40df80ce57ca010c03f00ba008465a8097033606740d885670c1a177c48f80670e3a2642067c06700b9005e0f78016817f4d7402e40b387960f446a740af8c7a12f418140ab90c6008a04dc2cf079e09c2043c93d28fd015604386410c6a18f415886e5132a043431680550396074404d80ab00aa07340e886410c6a18f415880870dca218c0e580c90176265435d86bd068a039c193854d1c7d02ae15886bd0d7601540e881cb144a073430b409d87520fc202ac055056217dc04386350c8218f404e40558c820ac435d83450c5a01540e48114813b265402e409b8aba49da02ac0870c8218d431e82b1132a026c0e9813b00ba537c04d8054810f0ac435d86bd0c6a18b4043409b8c7a18d4316864109e5021e10585d8810b032405d813c81030ac4026827e80ef115c2f48c2910463be202bc5930705013601385bf00b9009e229804d004e000c1588ac509120724a6f942927fa1a840ef8331070e1384adb404d85622b1424481cd29be0d241fc8346804f009c158862929be2b0404d4027804e0bf4026898110560ac40548a9103860c8402ac2210681013605f80c5158a0ac400f8453023212240908003062605c4141805700aa00249e78479212e0a640264055856202a417e89192a82162c02a4057958a0ac42298489039e0a0c09081cd023202fc06282fd29c2162c2cc8757254a2c0caf7864880ab53840b1404da12e0a5486840499e260a4c4f591ce808f3d6423c91d0806311fc23b8f4d05263c42002d0211db609b482a4003800a00c400182ff0006019c001811f01560002018c00301be001e09182fe800b000c17f804b000a0d440b98458800b000c09186210e0a0002001c003000e1ff42ab866b12fe137c0258033008e14840248031116e0d4400240318006001c018897e809319ac49d8469118a0c92023c003000e137c335803303d225fa01bc4a90011001e0008003000e00dc0068669248e0d9201bc60f000d0036062811706c9001e00680df000b000c3308023006e0004a6f85f7262e184c0e485870b72279493a80092bea3f3c003868110d20bac00240378046153c00080a5061258c45268a7701e100360118003001a00d4059820922d600240188003006a45bc8498f1b04461364241810d1f9e19a48ba80371ef2011c8378fc8806f000c26c8483021a3f3c33491750f5600d48b78023014a0d5c0e687890fe23f2201ac4d90cc21cd4019cfcf021a120a006c00309b201243368f7900661cd47e7800d12f100ce00184d900923de4336802301660824740800912f200c629f800080070a1401980310dfa00d402b8209001200dc001804d26b100de01a80310dfa015c104800900660a1402682ba800700d402b80310dfa08240048033009a00d488c826701423c6c02a828500460d5c109805722d600c400186fd22de29dc0e681bd00ee00dc04e8a75025e18ac1ed8246806f00d478d80552232015c8b5803700621bf4104916f010a021c06790f302620cb48ab40779e3645ac01b843922de1ffc40087e9112e) (q (ReplayFast.packedGroup 6 0x4fc5b88d1d065e013c107802500da016c004866704424862038c2050022537c1fa40118022011c16d804d00e20774072810929be1042072c5f701ba185c30c920f041e039407381f9065e18241c44109802201c40ee804705b608140268515065e075c1078107071200948f941078f2e1d9a008c77f008e013402880591bd22a24a6f85f7016205a40388d5307560f8403d820f0c26141c01080251ba6370c06984b11496227c9c88461002103ce079924e810703cc04140fb81e60be2049c0f3012503c60798f7881db03cc07840e981e6143a011c12d00450246048802281cf14ec01140e58a5e008a071c5450045038608e802281bb080c01140b98172008a00bc0170045030622280c081b316ec0a3403d836e00f2067c28d09e9022e04582a6818b189c00140c38bd622a205fc007135902de0d082a2816b001c1ec40b3800e297a057c00707dd027604387c48137001c2414099800e28c204bc0070325023e0038a78811b001c4cf4087800e12ba041c471012d0206238845880ff11c435540098946002203ac495001101b6228800880d31244004406389420022030c49b0011017624e800880b711a4004405980b201c43f180d700b2013402880f300b6595c467922680b70164a6f80b100a2011c4198827038e00245608dc103ee108a02cd4df016217dc026805100b2035c00a885f079a1f8c9d8885910660bac41381c70ac200246e095f911ad01663f18d5129be02c454280591bba16ccaf7888e80b301340288b6919090146011804d008e000494b94e5292a17dca93820311ba162c9e78619001201446f48b0b1ba6377c24080c30e0e39ca028c0010046549c00482030bee186446e9495279e53943f18dd11bba370406186090a49013611b8047109501261e88002808f180c02483c70002011c9234049809a0004a6f80b100a2001c02480ab150a28741d5807913910146000879f2cc61792023c967008d013600089a50093001c3814047800e0494ac5403382f259ba018c53f001100b600388c2804b14cc004401581ae02c41c2838d04090036a6f8000800f0094003802d001a1f2415880a9046900360008025001a00b400a8a6302261124019401580020034016879f0f8e19a400a4025842e0034842866d0de600ca00ac145006500364b5800d000e0054775802d1652005600a8003021a03140128fcf0cd619843648007006200242788049052a011a018c015000e0314018897b14ba08d44d786c9287e1812023cecf08fa3fc200ac97b006229744d78235021a03140128fcf0cd619843648007023a138c05a8015001202dc023804908ee409414a8ff080933fd414a9028808f3fcc14a902680631b240039210804b4bc4000400d84060002003c0070152003401284d9095900960068007015208d425684d30bae0002006c007015212b400384250de22ef2003c00d000e0bfc033811b018a009408683ad022e02343368048804b0bfc062811b000e003448b8025008e00c2024c00302f6129c0048f13051e14b2023c051001249940248002808b0c240004031a29a475414991b8804b496c48b401581c214ac026400d85fe0114283806700b20054414800d0d7e047c4bd82b9046a020c15982b5135e49b409b89810af6173c484400d804a00540228009001a1984335811b000600c40238479219e0a3c8a34047840e000a018caef0005003600a8067001900967ed801580b2011400480150062499437e811b004900c600484170006111c23c847f0ff63f2c0a44025800600c45b7804708f20a4c8a34015857201640338045095a086c2838015004a0364101897a80b323740004051a4b60a94253404d88ca00b48fc84ff033e2962022c0010a0e49fa016c5f500010086293800880373f9c76780f51ec90066774944b205d000600c805d23ba006402e896b0032017491b801b0002259450c830b04c9000600c87990c061f1c3ae90850d9a017403394f7268a00041e58965042e086c1cf837705c60f0c28581db0996039200dc05d1462006602e80670042017400c89b3011e344a00cc05900ba1c74022801900361af435f839100aa1cd402d401b8e42044438e8649124e11aca9c8ce30bba0b4c1c8873505e9006600d805d008a01b403185e7005a4d74a1484b70046257c00480590e42044438e945300320134324892710ea1a1462e85d30bc208fc67182cd01a203b40c182b108aa2a441cb805103a6037403a404d8f461dec25d8098808b01640268a7500c201a402e871d0f461f5c2cc858b0c6a0064a29804d00b200b4088802104fe3954431954905b2087c2b98045093e177c03f81cd0356083203fc05d28524d740888021000232340e983871102407c8069031209a107c04e406980ba0184026805902221c7402e8a750ac2218c0344075805a048410640618d92013202dc05900ba016c53a80ae80b7017438e874509b21faa026c0590e420174a14935d02221c74353802113621dcc04785fd068254cc09d81390ace013493a8bbd0c92016c2fd823f024216a403a807680b7017439a9437010e16dc08483ec809b0174088804d28a60064040856110c6016a02cc05d28524d74088802100b226c4334866328a5016602e86670cda514a016c05d0e3a1a9ca148021036a3594205924d266a061c66e8b550ef21df42e985dd0f46) (ReplayFast.packedGroup 6 0xcec817400f801e17e444d84f1006e037c110403987463e9480e813106960d8410a8a7d10e2226c19d87f5204a070401d814a8067010410c90292042010c34b806500720d7c1b0901d00b6013c1d2800d050200fc0e28033005d00e67d28fe7007201947199413295a18dc816804d00b20cac09c82290346088202ccfe71c660e8c02c8c6307760ef422992b7012d0166939900925560ed4a63404da8263e947f38039203a04c400883a3009a0b1c1699273201206947b4404d94fa013422980a3011d004680e9021001a00441d282c72045010602183390d2e066c110804306721a5c0328041043240841af8361203a013c1d2800d038a4fea021d1e700e20164814901f04de3b5402186c900b901668f386c900b101c60388905208e09547ff4071a052033480f4043a3ce0194021809300e201d4157805880f300c40004075a3ce010c032809300f201c4810900900ea016c8118335074e40bc03ec2af035a40aa03ac04300ca024c0419009205201c416982d51ed240b40508555204e01d48128651055e40848fa902a80f3479c151807194a619b4021806505fa17e493982c7015219fc017405d80b240a480f826f1daa09647fd805d24e60b2c038405d80b240a480f826f1daa09647fd806523ce010c02e806f8e7e002202ed021295a0b54165805b204601e4804405980de0174135825507f63ffc02c807105ae0b541658f6d081e033c8064059a3ce017413583fb008609547ff80651c6e01bc02c82990126020c06f807d0c5618dc3448229209605d40b795430b86027c36c900c80fb017413591e707f609547ff80650086024c04180df048e05d498f405d80b201bc14c91e705fa411c13482511dc6400c032804300ba091c03e8093010605d406f81a9119a0ccc0a8800d207200bc1d4827d202d01f6021829900e20b54165905d00b6405c03cc3a706e60dc405c8287001901c6070806880bb010c344806901c21a2403480651c820bf4049808300ba08a40b781fe80df4124135906480a3016c9398051001a0b54081406180b60ff4a53806f282e0b4c038825f00fa2a6c00d80610672069c1ff4071a4e602aa028c05b05a60b5493983a328e600441b0824100a20ea481f8f6f00b2416413480a10d6a22744e9885710b62174436880d111a416484d905309d203e438680d50c4a2482036c2d300b5016681f826b20a9004602d82d300b200340088f6f07523d9a008c05900b60b54939800d28e601b44e980f504d209b412f802300e2405c7f28011201901c61d480a1207e415482c8fed22d21a1c72a866706720cec42b80c711323392036c00d282e01b4b34905480db0034135826100da40341d4903e80db505c16a9273001a01b41d48e3920b20c5c2aa905280db3f94005c00b0d920c5c034c7410011016602d9273001a51cc80582d300b23daa02dc3af077e003202cce3500b23b5c0329417295a40e481e855504d640dc18b903080b303d4134826d04be40c481c8fe900231a1c333833906ce0042028cf6b203a0b1c939805106c2504c76b80f50155004611080c700210146163900b1ed649cc16a903d113a494c43086b5203a40cc818841b047640e402882ef010a504c76b4051a066407420d900b1ed609a412e8ed71fd2426c3649037207603e4067403d859208640288065007e02dc5de80a9005e114c01e8093015501467b5901d1dae03d405b8bbd08a602aa027d05d1fde0984811404d94fa0efc159845309b2036a014c0dd000100360148051000217dc026800d0fc6002404c8025004258c40278d4480a3003402380290fc6002404c8cf0809b0004242804d002a2f6a026c0290fc60036000800d17b229346a8400d801200a4006804719de0e1400096311a8610542438024808f4d740044029853600a40008409045a30940f88095004a0034b18841503ae0c1a014c27b00120a6c3bb800d02d602640f88029000229341849631045a09d418381d70182038c93882f280531054000402581c6037498b40218062109a00bc0690b350036006800904e602645b987e316e9005604c80088023037c04881a6801300040148011002a00240da81f3087a510c4ff813f0b1a083c28381e300f6034407f8813104e062c20480d68023005c0088009078e005400081f3087a032405d88e902a603aca2189ff01f6083a008c01103ba001c04d80b504220b6a00bc0cb00120f1c00b80bd03d5005e00483c701de054c21e8000802b005c00440119442002600085f7009a002402880470022537c02c80b11bd2354c1d58079190d0046026800900a2004406b816d008e537c02c80b1002a00846e1805b1066209c96d802480b7004406b804d00120f8c0288047276e03440698a5b1ba50086260805a8013011c10282db00120e2401085f701ba483c30b9317015607e410785070d9e5612010c5f70012081400880d7009a0084a6f83f50162016c30981dd06f2083a010c0090712011c16d82050022035c02694df07ea02c402d81dd07a653040838833065e209c056802080b7100c0dd94e1119e16449df4009801217cc07380dd0c31002600880d7009a01c400481dd07a600a42f994c11066209c0568025841e0094309400980e20f1c02382db040a013400880d702da1e942018b1529be56cca0280b1050632ec19186491b6a07e43af85ed0ad2))) (q (ReplayFast.packedGroup 6 0x3c6401b801f1e5e2a4c00582e900ee16d415782d700d1002e00f8f19006e3cbc5498f3100623ccc034800f00160b44158400b9e520a641518f0d00160b5c78040319e62007c79780091db200c477880c509de12f40bb80c9039a3b241a483410c0e19d44aa847708b63cb2018c035055d007e78c801f0062002479480870002079c786828b055d00c600f82171e623c6401b8f291e66002401d82ed0b6a00040188693007e19c43db873f0d1202fc160403f9e523cdc04e87bb058100f616f94df149a0a84243822a80773c6400480371e520004018963129be293420f8311053a121c15e401f9e623c647948ef1018a01dc329801f1e66107c07e401f9de2194c0628f19054e3c340048f290e56007c79a40398d0e18ea01bc0ab002200d67948f19018a0a643648f32805f00bc3978008805f00247978f190d023ca439482fd1e6600043db841f24e20c249d98f2d09860afc61580be805758c40044025807e03cc00e80f08047001c0b3401f883e0a22008c0670011003e28b851b0a22002400782eb0ac231a4b188c66801f0e6c18483b880171acc10040058016003c93980050022007c011825320023fe4364833b200a0cb480380391ff9008e0028011003e0ce40078023001a0cb430f92be8047003c00f800500220cb4a39401f800a002c00f825304d23ffa00fc00500163fec12b901e800b00240028017a62e0002002c00f000a1cbc39a8e55085a003c93982b100163b4c76d8ed51da23b9c7728edf13b6094432b91ef1db223dc196925313a6531a007c00b000a003c32182770023004412682531fcd00460058ab71ff5003e0058005001e004400b8063003e3ffc0d1807f01d2008a00fc005002e018c007801f034603a4002807f00470094000401f802247c47f5401791ce0002008c00b00223fec12e8fe2802309441258fe6801f190c002400b800a002c00794170e020212007c017001600143218011001a003c196805100c23b4a00bc0050016190c007801700a240341348ed2802f001400586430d92004400686670d0e086419983230c92005c16a83b302be074a00bc0050d0e002c008800d0c86086433387a703210046007800b00220b24169806d065a41041348edb1da60e9c76e4011800a004400586670d0e00242a38000801f00140058667002e003c7b480110d9229d43218e552056402481286b30142195ca01885d0ff21b4c3db9020801f001434382c905a65924007805b0636003200bc00b000a505c38088cd001a190c007d021201251cc1d3836b2045002e00286870432002c7198fe7001e407c1318ed5282e019400f927305620154330803f0c922684011802b0172020c0318016805700bc143832928e60032011c03f02ea05fc04980b8803f002c7f3800f203e098c76a80230011003e0059021000a1a1c015800f058e408c01b835f0596091c1e4801f09b6017c3ef402b800a1a1c1588661007600ac1af9649006900ee00282b10cc21a1c02d836105a6504c01ac0110e6a1a92005c005001600d401d8011282e00f41af836100b500f6002868700160ac43308219006a00ec00880550c92505c01e831f00a100f6806825d1fc900ee002800b05621984343821905a6592402d805506be0dc41bd8648806b001400582b100671cd40044023801e0b2c153800521361d0a00dc0450011004654d8022801f001422986610d7e02cc05787350a6a0002005c0050592002c0088453011a00cc00794168023318c005c00b015200141648bbd08a602ac0648011027a505a008c01b04be097476c400b800a0b2434382c7001600441af82cb048e007c02f803318c6136c3ef4033800a114c17480350045004600282c70d0e0864008926d0f4e19842298c628023002c16382c9177a114c055801b06ae097c0088edc801f318c0dd81570cc2114a005c0a9000a505c01f813c800b010c00780050d2e00cc561821900ca002c1588453007e02a4017855d007500de63180108017003c002803315861a5c021800b24e600dc1308e2f007700fc0328219015607fc46280930336551c0d1819706be576a01bc00524e61a5c00780331586019410c810b0086390480b831720c600dc02d804f074e07fc006813729164afa01bc36105aa504c83382d30cea1ad47bb889d09d204a2019c25504923fd2005c00b054d004600683a50079002e002869700ca1afc10d800f0216010c14a8a7f007e38bc0e282c727f600ac0458096800b1b2401b80110066010c00282a300b60b54028800a800b00dc019800f00860014151833b037209b48329069207200e480b40378022003c021833905d249cc165806901c20222008c00f11921b2400882990a26095483240118086003c01986c906760044464833913ce00dc12a8ffd200a00e41518ff880730ea40d64037a0ca40e41519017075215645364033865a010a008d00704aa41a2007c0432052003c7fd824f1fce0cb40219029001e334c7fd824f1fce0cec8178011006619b452988fc80674074021800f20523fec1278fe7067640bc810902b0f7600cc19c889b1f4a272c81240338086003c8148ffb049e3f9c19d902f054600468109273201251cc03e400f808600cc196902100864074007800d00220e941b09022801f0104810803300860e8c01c800f14fa318c16a9009205a0abc35a902b01ee) (q (ReplayFast.packedGroup 5 0x1ec2d7800b00060c041ca818f0bde08c4b0281888007006c00580010bee0084009800700f612140158003081a0e6467c8511087e118c40785cb1121000e00580010bee0084009800700f6004400281cd29be00ac28b800d002e002400186cf0f66132c1a180a724e24b543b895de802f004c00085f70042001c03d800d001600ac1a6802f008e0bec62d803e801f01ec00b400b8036004c00094df0bee008400787e3000e16bc03d8005039a1214015800b17f630042f7818f03125814604400b80360004009807b0056002c6d880178a2210fc23180170b9656b2005c01300f6145c00c8833106a209c40a800a80334954017401780f622d445c8827102e002e05684210209001e00281cd000217dc01094df090a00ac009800b000e003e0048048801b4dac98c89d48017006c15b8225063a17bc9b588b3115a583c221844529c60bc2003c01b0fc60004a6f84850056004c5cb8b2f172616040174005800a0004a6f804706c5001600880010bee00849078007001e4c5ca6f84850056004c074800500660abc01c82a70016003409f801700ee055420f84f0802f000498b80050072537c00f400d868e0d241ae8220801700042fb8005262e00e4020920f0c2e162cac887510fad00160088007019200042fb80bb0c2e0084a6f84850056004c17e800d000a00b4a008c2b00a6229409f833715220cfc0a9833d056203a42c6858904860364039800b059a103c0aa40058002537c0028ad3000a03a43db89db205601ec20f829c801b004401b806e800f00042fb802129be004c00480030022001a004c01b0049001e00d80010bee008490793170a0e185c2ce8007001a00242c394df00261ecc1e7803503a60584078801d014a03cc00c8023067e009a004c01b000200ac0098009057e0b1416082df0f165082006c01b000217dc30b85870056004c17590210796104c20e803d2046407c19c800d2421004e00080290086005a005c05700150026009800880430084004404381c60022020c087001100b60168008807f0e8c1fb400d9206003201ed637001900ee0049429001900e63958008806f1c74004403583760032018d07f001900be211800c803f213c110400f80961584040400b802200dc7948f19001e3cbc0058f33001201e4000841f0f6e2b6c009d6310079002e0078f2f0066002a007c00b005e3cd478c80371e52141c5498ed9014a002400786610002107c1849631039a344c00f80311e0227440f080ed059a004c78680f106d100c600080a5006e01ac4ff80ec803f00dc78c8ed90016002400781cd05d21b2425e8349068200e40f2400f801600bc92480088017) (ReplayFast.packedGroup 3 0x212140158003000a001c00a8c02800f001400085f70042000ca6f802b002600545cc82df00f637541d5803a800b00140e680010bee008400394e30006537c00985110012034c005800d26d601ec45c8839102e04040618ba105e2010449780308017006c0048003000217dc0108013002a04ac00782be8013006c00180010bee0084a6f84850012002c00a8bfc801716840098511088a063c9f2807b0eba50045984009800a073400085f70042001ca718003090a005460540078036012c040845b0cde4b52001c01b000a073400085f7004212140158013000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38381 : (runProg 6 (evenMask 217) (s38381,get4 s38381 0) p38381).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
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
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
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
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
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
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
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
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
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
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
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
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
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
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h56 h64 h70 h78 h84 h87 h90 h94 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38381 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,(R (R Z7311 u16 16) u94 94),(R u1 Z3 1)⟩,⟨(R u78 Z817 78),Z4474,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R u87 Z1612 87),(R Z5295 u124 124),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6007,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z162,Z3601,Z7413,Z162⟩,⟨(R u87 Z1082 87),Z4702,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1858,(R (R Z5409 u84 84) u124 124),Z1858,Z1858⟩,⟨(R u113 Z2602 113),(R Z6458 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z3817,(R Z7531 u94 94),(R (R Z377 u6 6) u16 16)⟩,⟨(R u87 Z1235 87),Z4877,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R Z2046 u111 111),Z5678,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2784,Z6796,Z2784,Z2784⟩⟩,⟨⟨Z559,Z4102,Z7674,Z559⟩,⟨Z1413,(R Z5017 u56 56),Z1413,Z1413⟩,⟨(R u43 Z2218 43),(R Z5780 u124 124),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3045 107),(R Z7086 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3420,(R (R Z7334 u16 16) u94 94),(R u65 Z26 65)⟩,⟨(R Z904 u26 26),(R Z4542 u124 124),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u64 Z1643 64),(R Z5319 u84 84),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2492 49),Z6186,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3652,(R Z7435 u94 94),(R u1 Z206 1)⟩,⟨Z1125,Z4769,Z1125,Z1125⟩,⟨Z1883,(R Z5460 u56 56),Z1883,Z1883⟩,⟨Z2666,Z6554,Z2666,Z2666⟩⟩,⟨⟨(R u70 Z394 70),Z3861,Z7574,(R u70 Z394 70)⟩,⟨(R u90 Z1286 90),(R (R Z4898 u56 56) u124 124),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2077,Z5708,Z2077,Z2077⟩,⟨(R u127 (R u87 Z2828 87) 127),Z6825,(R u127 (R u87 Z2828 87) 127),(R u127 (R u87 Z2828 87) 127)⟩⟩,⟨⟨Z610,Z4234,Z7764,Z610⟩,⟨(R (R Z1464 u84 84) u124 124),Z5045,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u43 Z2244 43),(R Z5808 u124 124),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7174 u16 16),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3493,(R Z7354 u16 16),(R u65 Z63 65)⟩,⟨(R u87 Z980 87),(R Z4580 u124 124),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5368 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2517 113),(R Z6274 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u70 Z285 70),Z3710,(R Z7456 u94 94),(R u70 Z285 70)⟩,⟨(R u87 Z1182 87),Z4803,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1943,Z5479,Z1943,Z1943⟩,⟨(R u113 Z2718 113),(R Z6732 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z463,Z3992,Z7607,Z463⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z4947 u84 84),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2093,Z5730,Z2093,Z2093⟩,⟨Z2889,(R Z6852 u94 94),Z2889,Z2889⟩⟩,⟨⟨(R u109 Z660 109),(R Z4288 u84 84),(R Z7787 u94 94),(R u109 Z660 109)⟩,⟨(R Z1514 u94 94),Z5214,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2298 45),(R (R Z5832 u56 56) u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3201,Z7215,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3545,(R Z7379 u16 16),(R u65 Z115 65)⟩,⟨Z1002,(R Z4638 u124 124),Z1002,Z1002⟩,⟨Z1784,(R (R Z5386 u56 56) u84 84),Z1784,Z1784⟩,⟨(R u113 Z2549 113),Z6386,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3763,Z7489,(R u87 Z336 87)⟩,⟨(R u87 Z1199 87),Z4854,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u70 Z1989 70),Z5501,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2768,(R Z6773 u16 16),Z2768,Z2768⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4034 u56 56),Z7644,(R u90 (R u78 Z502 78) 90)⟩,⟨Z1391,Z4996,Z1391,Z1391⟩,⟨Z2174,Z5759,Z2174,Z2174⟩,⟨(R Z2968 u26 26),Z7046,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z758,Z4342,Z758,Z758⟩,⟨Z1575,Z5270,Z1575,Z1575⟩,⟨(R u109 Z2327 109),(R Z5860 u124 124),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u64 Z3276 64),Z7287,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3359,(R Z7320 u16 16),(R u1 Z8 1)⟩,⟨Z822,(R Z4500 u56 56),Z822,Z822⟩,⟨(R u127 Z1617 127),(R Z5300 u124 124),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6118,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z166,Z3609,Z7417,Z166⟩,⟨Z1096,(R Z4714 u56 56),Z1096,Z1096⟩,⟨Z1864,(R (R Z5415 u84 84) u124 124),Z1864,Z1864⟩,⟨(R u113 Z2614 113),Z6486,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u70 Z381 70),Z3822,(R Z7535 u94 94),(R u70 Z381 70)⟩,⟨Z1242,Z4883,Z1242,Z1242⟩,⟨Z2050,(R Z5689 u56 56),Z2050,Z2050⟩,⟨(R (R Z2808 u56 56) u63 63),Z6802,(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4110 u124 124),(R Z7701 u94 94),(R Z587 u16 16)⟩,⟨Z1421,(R Z5025 u56 56),Z1421,Z1421⟩,⟨(R u107 Z2228 107),(R Z5786 u124 124),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 Z3063 64),(R Z7119 u94 94),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3436,(R Z7338 u16 16),(R u65 Z30 65)⟩,⟨(R Z908 u26 26),Z4556,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1659,(R (R Z5323 u56 56) u84 84),Z1659,Z1659⟩,⟨(R u49 Z2505 49),Z6214,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3660,Z7440,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u70 Z1133 70),(R Z4780 u56 56),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1887,Z5465,Z1887,Z1887⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6581 u94 94),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z398,Z3866,(R Z7588 u94 94),Z398⟩,⟨Z1296,Z4926,Z1296,Z1296⟩,⟨Z2081,Z5712,Z2081,Z2081⟩,⟨Z2867,(R Z6839 u94 94),Z2867,Z2867⟩⟩,⟨⟨Z614,(R Z4244 u124 124),(R Z7772 u94 94),Z614⟩,⟨Z1471,(R (R Z5051 u56 56) u124 124),Z1471,Z1471⟩,⟨(R u43 Z2248 43),(R Z5814 u124 124),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u109 Z3151 109),(R Z7183 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3500,(R Z7358 u16 16),(R u70 (R u65 Z67 65) 70)⟩,⟨Z990,Z4594,Z990,Z990⟩,⟨Z1754,(R Z5373 u84 84),Z1754,Z1754⟩,⟨(R u113 Z2521 113),Z6302,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3718,Z7463,(R u78 (R u70 Z290 70) 78)⟩,⟨(R u87 Z1186 87),(R Z4809 u56 56),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z1967 u6 6),Z5486,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2726 113),Z6754,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z483 u26 26),Z4008,Z7614,(R Z483 u26 26)⟩,⟨(R (R u90 Z1359 90) u94 94),Z4954,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2097,Z5741,Z2097,Z2097⟩,⟨Z2893,Z6863,Z2893,Z2893⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R (R Z4298 u56 56) u84 84),(R Z7792 u94 94),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1518,(R Z5218 u56 56),Z1518,Z1518⟩,⟨(R u45 Z2308 45),Z5841,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z7229 u94 94),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3553,(R Z7390 u16 16),(R u65 Z125 65)⟩,⟨Z1006,Z4656,Z1006,Z1006⟩,⟨(R u107 Z1819 107),(R Z5392 u84 84),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2553 113),Z6410,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3774,Z7494,(R u87 Z343 87)⟩,⟨Z1213,Z4859,Z1213,Z1213⟩,⟨Z2006,Z5653,Z2006,Z2006⟩,⟨Z2772,(R Z6777 u16 16),Z2772,Z2772⟩⟩,⟨⟨(R u43 Z519 43),(R Z4039 u124 124),(R Z7652 u94 94),(R u43 Z519 43)⟩,⟨Z1395,Z5000,Z1395,Z1395⟩,⟨Z2178,(R Z5764 u56 56),Z2178,Z2178⟩,⟨(R u90 Z2979 90),(R Z7056 u16 16),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z775 u111 111),Z4349,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R (R Z1596 u23 23) u63 63),(R Z5274 u124 124),(R (R Z1596 u23 23) u63 63),(R (R Z1596 u23 23) u63 63)⟩,⟨(R u45 Z2332 45),(R (R Z5869 u56 56) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3317,(R Z7296 u16 16),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3393,(R Z7324 u16 16),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4516,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1627,Z5305,Z1627,Z1627⟩,⟨Z2479,(R Z6134 u94 94),Z2479,Z2479⟩⟩,⟨⟨Z185,Z3618,Z7424,Z185⟩,⟨Z1102,Z4736,Z1102,Z1102⟩,⟨Z1873,Z5446,Z1873,Z1873⟩,⟨Z2628,Z6510,Z2628,Z2628⟩⟩,⟨⟨Z385,Z3835,Z7552,Z385⟩,⟨Z1267,Z4887,Z1267,Z1267⟩,⟨Z2056,(R Z5695 u124 124),Z2056,Z2056⟩,⟨(R (R (R Z2812 u23 23) u56 56) u63 63),Z6811,(R (R (R Z2812 u23 23) u56 56) u63 63),(R (R (R Z2812 u23 23) u56 56) u63 63)⟩⟩,⟨⟨Z593,Z4196,(R Z7733 u94 94),Z593⟩,⟨Z1431,(R Z5032 u56 56),Z1431,Z1431⟩,⟨(R u107 Z2233 107),(R Z5793 u124 124),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u64 Z3070 64),(R Z7139 u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨Z35,Z3462,(R Z7343 u16 16),Z35⟩,⟨(R Z932 u84 84),Z4564,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1674 u94 94) u128 128),(R Z5354 u84 84),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u113 Z2509 113),(R Z6242 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3680,Z7447,(R u65 Z233 65)⟩,⟨(R Z1143 u94 94),(R Z4788 u84 84),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u45 Z1892 45),(R Z5469 u56 56),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2682 49),(R Z6587 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3881,Z7595,(R u1 Z414 1)⟩,⟨(R u90 Z1337 90),Z4935,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2085,Z5717,Z2085,Z2085⟩,⟨Z2873,Z6843,Z2873,Z2873⟩⟩,⟨⟨Z618,(R Z4266 u84 84),(R Z7777 u94 94),Z618⟩,⟨Z1503,(R Z5198 u84 84),Z1503,Z1503⟩,⟨(R u43 Z2252 43),(R Z5820 u124 124),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u64 Z3169 64),(R Z7193 u94 94),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3506,(R (R Z7363 u16 16) u94 94),(R u65 Z71 65)⟩,⟨Z994,Z4604,Z994,Z994⟩,⟨Z1769,(R Z5377 u84 84),Z1769,Z1769⟩,⟨(R u49 Z2525 49),Z6326,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z300,Z3733,Z7470,Z300⟩,⟨(R u87 Z1190 87),Z4844,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u70 Z1976 70),(R Z5491 u124 124),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R Z2755 u56 56),(R Z6765 u16 16),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u90 Z488 90),Z4016,Z7623,(R u90 Z488 90)⟩,⟨Z1365,Z4958,Z1365,Z1365⟩,⟨Z2101,(R (R Z5747 u56 56) u124 124),Z2101,Z2101⟩,⟨(R u113 Z2924 113),Z6869,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4322,Z7823,(R u78 (R u70 Z715 70) 78)⟩,⟨Z1534,(R Z5254 u56 56),Z1534,Z1534⟩,⟨(R u109 Z2315 109),(R (R Z5847 u56 56) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u127 Z3250 127),(R Z7257 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3560,Z7400,(R u65 Z130 65)⟩,⟨(R Z1063 u23 23),Z4668,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1837,(R Z5398 u84 84),Z1837,Z1837⟩,⟨(R u113 Z2557 113),Z6426,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z348,Z3797,Z7506,Z348⟩,⟨(R (R Z1223 u23 23) u56 56),Z4863,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2020,Z5661,Z2020,Z2020⟩,⟨Z2776,Z6783,Z2776,Z2776⟩⟩,⟨⟨(R u107 Z545 107),Z4044,(R Z7656 u94 94),(R u107 Z545 107)⟩,⟨Z1400,(R Z5008 u56 56),Z1400,Z1400⟩,⟨Z2202,Z5769,Z2202,Z2202⟩,⟨(R u90 Z2992 90),(R Z7060 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u78 Z806 78),(R Z4354 u56 56),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u127 Z1602 127),(R Z5282 u124 124),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u109 Z2356 109),Z5978,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3322,(R Z7300 u16 16),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,(R Z7328 u16 16),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4534,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u64 Z1634 64),(R Z5315 u84 84),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R (R Z2485 u111 111) u128 128),Z6162,(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩⟩,⟨⟨(R Z191 u84 84),Z3635,Z7428,(R Z191 u84 84)⟩,⟨Z1110,Z4746,Z1110,Z1110⟩,⟨Z1879,(R Z5451 u124 124),Z1879,Z1879⟩,⟨(R Z2651 u56 56),(R Z6534 u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u70 Z390 70),Z3847,(R Z7569 u94 94),(R u70 Z390 70)⟩,⟨(R Z1279 u26 26),Z4892,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2064,Z5700,Z2064,Z2064⟩,⟨(R u87 Z2820 87),Z6819,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z602,Z4220,(R Z7738 u94 94),Z602⟩,⟨(R Z1437 u26 26),Z5040,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u107 Z2240 107),(R Z5799 u124 124),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u127 (R u109 Z3134 109) 127),(R Z7143 u94 94),(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3467,(R Z7348 u16 16),(R u1 Z43 1)⟩,⟨(R Z959 u23 23),Z4572,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5360 u84 84) u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2513 113),(R (R Z6258 u16 16) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u70 Z276 70),Z3688,Z7451,(R u70 Z276 70)⟩,⟨(R u87 Z1178 87),(R Z4794 u84 84),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u109 Z1924 109),Z5475,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2708 113),Z6666,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3983,(R Z7600 u94 94),(R u65 Z446 65)⟩,⟨(R u90 Z1347 90),(R Z4942 u84 84),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2089,Z5725,Z2089,Z2089⟩,⟨Z2882,(R Z6848 u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4276 u84 84),(R Z7782 u94 94),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1507,(R Z5206 u84 84),Z1507,Z1507⟩,⟨(R u107 Z2273 107),Z5826,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u64 Z3174 64),(R Z7206 u94 94),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3522,(R (R Z7367 u16 16) u94 94),(R u1 Z92 1)⟩,⟨Z998,Z4626,Z998,Z998⟩,⟨Z1779,(R Z5382 u84 84),Z1779,Z1779⟩,⟨(R u49 Z2529 49),Z6362,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z330,Z3758,Z7481,Z330⟩,⟨(R u87 Z1194 87),Z4849,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u70 Z1985 70),(R Z5496 u124 124),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R Z2760 u56 56),(R Z6769 u16 16),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4028,Z7635,(R u90 (R u78 Z497 78) 90)⟩,⟨Z1383,(R Z4962 u56 56),Z1383,Z1383⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5754,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2937 113),Z6874,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z747 u16 16),Z4330,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z5265 u124 124),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 Z2323 109),(R Z5854 u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u127 (R Z3260 u111 111) 127) u128 128),(R Z7261 u94 94),(R (R u127 (R Z3260 u111 111) 127) u128 128),(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨Z158,Z3578,Z7406,Z158⟩,⟨(R Z1068 u23 23),Z4688,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1850,(R (R Z5404 u56 56) u84 84),Z1850,Z1850⟩,⟨(R u49 Z2578 49),Z6442,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z363,Z3811,Z7516,Z363⟩,⟨(R Z1227 u56 56),Z4870,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2032,(R Z5668 u56 56),Z2032,Z2032⟩,⟨Z2780,Z6788,Z2780,Z2780⟩⟩,⟨⟨(R u107 Z554 107),Z4084,Z7663,(R u107 Z554 107)⟩,⟨Z1408,Z5013,Z1408,Z1408⟩,⟨(R u43 Z2210 43),(R Z5775 u56 56),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7066 u16 16),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨Z813,Z4362,Z813,Z813⟩,⟨(R u127 (R u87 Z1607 87) 127),(R Z5288 u56 56),(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,⟨(R u109 Z2360 109),(R Z5994 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3328,(R Z7307 u16 16),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3353,(R Z7315 u16 16),(R u1 Z4 1)⟩,⟨(R u78 Z818 78),Z4476,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u127 (R u87 Z1613 87) 127),Z5296,(R u127 (R u87 Z1613 87) 127),(R u127 (R u87 Z1613 87) 127)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6014,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨Z163,Z3602,(R Z7414 u94 94),Z163⟩,⟨(R u87 Z1083 87),Z4704,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1859,(R Z5410 u84 84),Z1859,Z1859⟩,⟨(R u113 Z2603 113),Z6466,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3818,(R Z7532 u94 94),(R Z378 u16 16)⟩,⟨(R u87 Z1236 87),(R Z4879 u56 56),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R Z2047 u111 111),(R Z5683 u56 56),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2785,(R Z6797 u94 94),Z2785,Z2785⟩⟩,⟨⟨Z565,Z4104,Z7678,Z565⟩,⟨Z1418,(R Z5018 u124 124),Z1418,Z1418⟩,⟨(R u43 Z2223 43),Z5781,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u64 Z3057 64),(R Z7098 u94 94),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3432,(R Z7335 u16 16),(R u65 Z27 65)⟩,⟨(R Z905 u26 26),(R Z4544 u124 124),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R Z1646 u16 16),(R Z5320 u84 84),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2495 49),Z6190,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3653,Z7436,(R u1 Z213 1)⟩,⟨(R u70 Z1127 70),Z4772,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1884,(R Z5461 u124 124),Z1884,Z1884⟩,⟨(R Z2675 u124 124),Z6562,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u70 Z395 70),Z3862,Z7576,(R u70 Z395 70)⟩,⟨(R u90 Z1287 90),(R Z4899 u56 56),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2078,Z5709,Z2078,Z2078⟩,⟨(R u127 Z2830 127),(R Z6830 u94 94),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z611,Z4236,(R Z7769 u94 94),Z611⟩,⟨Z1466,(R Z5047 u56 56),Z1466,Z1466⟩,⟨(R u43 Z2245 43),Z5809,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u127 (R u109 Z3145 109) 127),(R Z7175 u16 16),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3495,(R Z7355 u16 16),(R u65 Z64 65)⟩,⟨(R u87 Z981 87),Z4582,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1731,(R (R Z5369 u56 56) u84 84),Z1731,Z1731⟩,⟨(R u113 Z2518 113),(R Z6278 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3712,(R Z7457 u94 94),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u87 Z1183 87),Z4804,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1955,Z5481,Z1955,Z1955⟩,⟨(R u113 Z2719 113),Z6738,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z474,Z4003,Z7608,Z474⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R Z4948 u56 56) u84 84),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2094,(R Z5735 u124 124),Z2094,Z2094⟩,⟨(R Z2890 u128 128),(R Z6853 u94 94),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4292 u84 84),(R Z7788 u94 94),(R u109 Z663 109)⟩,⟨(R Z1515 u94 94),Z5215,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2299 45),(R Z5833 u56 56),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3205 u128 128),(R Z7218 u94 94),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3546,(R Z7383 u16 16),(R u65 Z116 65)⟩,⟨Z1003,(R Z4640 u124 124),Z1003,Z1003⟩,⟨(R u43 Z1789 43),(R (R Z5387 u84 84) u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2550 113),Z6394,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3764,Z7491,(R u87 Z340 87)⟩,⟨(R u87 Z1200 87),(R Z4855 u56 56),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1990,(R (R Z5503 u56 56) u124 124),Z1990,Z1990⟩,⟨Z2769,(R Z6774 u16 16),Z2769,Z2769⟩⟩,⟨⟨(R u78 Z503 78),(R Z4035 u56 56),Z7647,(R u78 Z503 78)⟩,⟨Z1392,Z4997,Z1392,Z1392⟩,⟨Z2175,Z5761,Z2175,Z2175⟩,⟨(R Z2970 u26 26),Z7049,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z772 u111 111),Z4344,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1578,Z5271,Z1578,Z1578⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z5863 u56 56) u124 124),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R u64 Z3277 64),(R Z7293 u16 16),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3382,(R Z7321 u16 16),(R u1 Z9 1)⟩,⟨Z823,(R Z4504 u124 124),Z823,Z823⟩,⟨(R u127 (R u87 Z1618 87) 127),Z5301,(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,⟨Z2435,Z6122,Z2435,Z2435⟩⟩,⟨⟨Z167,Z3610,Z7418,Z167⟩,⟨Z1097,(R Z4716 u56 56),Z1097,Z1097⟩,⟨Z1866,Z5443,Z1866,Z1866⟩,⟨(R u113 Z2616 113),Z6494,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u70 Z382 70),Z3823,(R Z7536 u94 94),(R u70 Z382 70)⟩,⟨Z1247,Z4884,Z1247,Z1247⟩,⟨Z2051,(R Z5690 u124 124),Z2051,Z2051⟩,⟨(R (R (R Z2809 u23 23) u56 56) u63 63),Z6806,(R (R (R Z2809 u23 23) u56 56) u63 63),(R (R (R Z2809 u23 23) u56 56) u63 63)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4112 u124 124),Z7707,(R Z588 u16 16)⟩,⟨Z1422,(R Z5026 u124 124),Z1422,Z1422⟩,⟨(R u107 Z2229 107),Z5790,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 Z3065 64),(R Z7128 u94 94),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3437,(R Z7339 u16 16),(R u65 Z31 65)⟩,⟨(R u90 Z926 90),Z4558,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1668,(R (R Z5324 u84 84) u124 124),Z1668,Z1668⟩,⟨(R u113 Z2506 113),Z6218,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3671,(R Z7444 u94 94),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1134,(R Z4781 u124 124),Z1134,Z1134⟩,⟨Z1888,Z5466,Z1888,Z1888⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6582 u94 94),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z399,Z3868,Z7591,Z399⟩,⟨Z1306,Z4927,Z1306,Z1306⟩,⟨Z2082,(R Z5713 u56 56),Z2082,Z2082⟩,⟨Z2869,Z6840,Z2869,Z2869⟩⟩,⟨⟨Z615,Z4248,(R Z7773 u94 94),Z615⟩,⟨Z1474,(R Z5052 u56 56),Z1474,Z1474⟩,⟨(R u43 Z2249 43),Z5817,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3158,(R Z7184 u16 16),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3501,(R Z7359 u16 16),(R u70 (R u65 Z68 65) 70)⟩,⟨Z991,Z4596,Z991,Z991⟩,⟨Z1755,(R Z5374 u84 84),Z1755,Z1755⟩,⟨Z2522,(R Z6313 u94 94),Z2522,Z2522⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3719,Z7464,(R u78 (R u70 Z291 70) 78)⟩,⟨(R u87 Z1187 87),(R Z4810 u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z1969 u6 6),Z5488,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2731,(R Z6755 u94 94),Z2731,Z2731⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4010,Z7615,(R (R Z484 u14 14) u26 26)⟩,⟨Z1360,Z4955,Z1360,Z1360⟩,⟨Z2098,(R Z5743 u56 56),Z2098,Z2098⟩,⟨(R u49 Z2902 49),Z6864,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z4300 u56 56) u84 84),Z7798,(R u78 (R u70 Z702 70) 78)⟩,⟨Z1521,(R Z5219 u124 124),Z1521,Z1521⟩,⟨(R u45 Z2310 45),(R Z5843 u56 56),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3209 u94 94),Z7231,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3555,(R Z7393 u16 16),(R u65 Z126 65)⟩,⟨Z1007,(R Z4660 u56 56),Z1007,Z1007⟩,⟨(R u107 Z1827 107),(R (R Z5393 u56 56) u84 84),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2554 113),(R Z6414 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z344,Z3793,Z7496,Z344⟩,⟨Z1215,Z4860,Z1215,Z1215⟩,⟨Z2015,Z5658,Z2015,Z2015⟩,⟨Z2773,Z6779,Z2773,Z2773⟩⟩,⟨⟨(R u43 Z522 43),(R Z4040 u124 124),(R Z7653 u94 94),(R u43 Z522 43)⟩,⟨Z1397,Z5002,Z1397,Z1397⟩,⟨Z2195,(R Z5765 u124 124),Z2195,Z2195⟩,⟨(R u90 Z2982 90),(R Z7057 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z776 u111 111),Z4350,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1599,Z5275,Z1599,Z1599⟩,⟨(R u45 Z2334 45),Z5962,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3318,(R Z7297 u16 16),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3394,(R Z7325 u16 16),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4518,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u64 Z1629 64),(R (R Z5307 u56 56) u124 124),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R (R Z2482 u111 111) u128 128),Z6142,(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩⟩,⟨⟨(R Z188 u84 84),Z3620,(R Z7425 u94 94),(R Z188 u84 84)⟩,⟨Z1104,Z4740,Z1104,Z1104⟩,⟨Z1875,Z5448,Z1875,Z1875⟩,⟨Z2648,Z6514,Z2648,Z2648⟩⟩,⟨⟨Z386,Z3842,Z7557,Z386⟩,⟨(R Z1275 u26 26),Z4889,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2058,Z5696,Z2058,Z2058⟩,⟨(R u127 Z2815 127),Z6812,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z596,Z4212,(R Z7735 u94 94),Z596⟩,⟨Z1432,(R Z5033 u124 124),Z1432,Z1432⟩,⟨(R u107 Z2234 107),Z5794,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3076,(R Z7140 u94 94),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3463,(R (R Z7344 u16 16) u94 94),(R u1 Z37 1)⟩,⟨Z936,Z4566,Z936,Z936⟩,⟨(R (R Z1675 u94 94) u128 128),(R Z5357 u84 84),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u113 Z2510 113),(R Z6246 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3682,Z7448,(R u65 Z237 65)⟩,⟨(R u87 Z1175 87),(R Z4789 u84 84),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u45 Z1904 45),(R Z5470 u124 124),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2688 49),(R Z6594 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3895,(R Z7597 u94 94),(R u65 Z434 65)⟩,⟨(R u90 Z1341 90),(R Z4937 u84 84),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2086,(R Z5721 u56 56),Z2086,Z2086⟩,⟨Z2876,Z6844,Z2876,Z2876⟩⟩,⟨⟨(R u45 Z634 45),(R Z4268 u84 84),(R Z7778 u94 94),(R u45 Z634 45)⟩,⟨Z1504,(R Z5203 u84 84),Z1504,Z1504⟩,⟨(R u107 Z2269 107),Z5823,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u64 Z3171 64),Z7197,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨Z88,Z3517,(R (R Z7364 u16 16) u94 94),Z88⟩,⟨Z995,(R Z4608 u56 56),Z995,Z995⟩,⟨Z1772,(R (R Z5378 u56 56) u84 84),Z1772,Z1772⟩,⟨(R u49 Z2526 49),Z6334,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z309,Z3735,Z7474,Z309⟩,⟨(R u87 Z1191 87),(R Z4845 u56 56),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u70 Z1979 70),Z5492,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R Z2756 u56 56),(R Z6766 u16 16),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4022,Z7625,(R u90 (R u78 Z491 78) 90)⟩,⟨Z1371,Z4959,Z1371,Z1371⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5748 u56 56),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2928 113),Z6870,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z4324,Z7827,(R (R u78 Z720 78) u94 94)⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5255 u124 124),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 Z2316 109),(R Z5848 u56 56),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u127 Z3252 127),(R Z7258 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z139,Z3572,Z7401,Z139⟩,⟨(R Z1064 u23 23),Z4676,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1840,(R (R Z5399 u56 56) u84 84),Z1840,Z1840⟩,⟨(R u113 Z2558 113),Z6430,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z353,Z3799,Z7507,Z353⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z4864 u56 56),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2021,Z5663,Z2021,Z2021⟩,⟨Z2777,(R Z6784 u94 94),Z2777,Z2777⟩⟩,⟨⟨(R u107 Z547 107),Z4056,(R Z7657 u94 94),(R u107 Z547 107)⟩,⟨Z1401,(R Z5009 u124 124),Z1401,Z1401⟩,⟨Z2203,(R Z5770 u56 56),Z2203,Z2203⟩,⟨(R Z2993 u124 124),(R Z7061 u16 16),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u78 Z807 78),(R Z4356 u56 56),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u87 Z1603 87),Z5283,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2357 109),Z5982,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3325,(R Z7301 u16 16),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3415,(R Z7330 u16 16),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4536,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1636,(R Z5316 u84 84),Z1636,Z1636⟩,⟨(R (R Z2486 u111 111) u128 128),(R Z6170 u16 16),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩⟩,⟨⟨(R Z192 u84 84),Z3637,Z7429,(R Z192 u84 84)⟩,⟨Z1113,(R Z4747 u56 56),Z1113,Z1113⟩,⟨Z1880,Z5452,Z1880,Z1880⟩,⟨(R Z2653 u56 56),Z6542,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u70 Z391 70),Z3848,Z7571,(R u70 Z391 70)⟩,⟨(R u90 Z1281 90),(R Z4894 u56 56),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2067,(R (R Z5702 u56 56) u124 124),Z2067,Z2067⟩,⟨(R u127 Z2821 127),(R Z6820 u94 94),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨Z605,Z4224,(R Z7739 u94 94),Z605⟩,⟨(R u90 Z1440 90),Z5042,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R (R u107 Z2241 107) u111 111),Z5800,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u109 Z3137 109),Z7152,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3488,(R Z7349 u16 16),(R u1 Z44 1)⟩,⟨Z960,(R Z4574 u56 56),Z960,Z960⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5361 u84 84),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6261 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3691,(R Z7453 u94 94),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u87 Z1179 87),(R (R Z4795 u56 56) u84 84),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u109 Z1930 109),Z5476,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2712 113),Z6674,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3984,(R Z7601 u94 94),(R u65 Z449 65)⟩,⟨(R u90 Z1348 90),(R Z4943 u84 84),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2090,Z5726,Z2090,Z2090⟩,⟨Z2885,(R Z6849 u94 94),Z2885,Z2885⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4278 u84 84),(R Z7783 u94 94),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1509,Z5210,Z1509,Z1509⟩,⟨(R u107 Z2275 107),(R Z5828 u56 56),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3176,Z7208,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3524,(R (R Z7368 u16 16) u94 94),(R u1 Z100 1)⟩,⟨Z999,Z4628,Z999,Z999⟩,⟨Z1780,(R Z5383 u84 84),Z1780,Z1780⟩,⟨(R u49 Z2530 49),(R Z6366 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z331,Z3759,Z7483,Z331⟩,⟨(R u87 Z1196 87),Z4850,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1986,Z5497,Z1986,Z1986⟩,⟨Z2762,(R (R Z6770 u16 16) u94 94),Z2762,Z2762⟩⟩,⟨⟨(R u78 Z498 78),Z4030,Z7638,(R u78 Z498 78)⟩,⟨Z1385,(R Z4963 u124 124),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5756,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2942,Z6876,Z2942,Z2942⟩⟩,⟨⟨(R Z748 u16 16),Z4332,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1545 u14 14) u26 26),Z5266,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u109 Z2324 109),Z5855,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u127 (R Z3261 u111 111) 127) u128 128),Z7274,(R (R u127 (R Z3261 u111 111) 127) u128 128),(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨Z159,Z3583,Z7407,Z159⟩,⟨(R u87 Z1070 87),(R Z4694 u56 56),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1852,(R (R Z5405 u84 84) u124 124),Z1852,Z1852⟩,⟨(R u49 Z2579 49),Z6450,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z372,Z3813,Z7517,Z372⟩,⟨(R u87 Z1229 87),(R Z4872 u56 56),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2038,(R Z5669 u124 124),Z2038,Z2038⟩,⟨Z2781,Z6789,Z2781,Z2781⟩⟩,⟨⟨(R u107 Z556 107),Z4088,Z7667,(R u107 Z556 107)⟩,⟨Z1409,Z5014,Z1409,Z1409⟩,⟨(R u43 Z2212 43),(R Z5776 u124 124),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3041 107),Z7069,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u78 Z814 78),Z4364,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R u127 Z1608 127),(R Z5289 u124 124),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u109 Z2361 109),Z6002,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3339,(R Z7308 u16 16),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3355,(R Z7316 u16 16),(R u1 Z5 1)⟩,⟨(R u78 Z819 78),Z4496,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u127 Z1614 127),Z5298,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6022,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z164,Z3606,Z7415,Z164⟩,⟨Z1093,(R (R Z4710 u56 56) u124 124),Z1093,Z1093⟩,⟨Z1862,(R (R (R Z5412 u56 56) u84 84) u124 124),Z1862,Z1862⟩,⟨(R u113 Z2604 113),Z6470,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z3820,(R Z7533 u94 94),(R (R Z379 u6 6) u16 16)⟩,⟨(R u87 Z1237 87),(R Z4880 u124 124),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R Z2048 u111 111),Z5685,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2786,Z6800,Z2786,Z2786⟩⟩,⟨⟨Z579,(R Z4106 u56 56),Z7683,Z579⟩,⟨Z1419,Z5019,Z1419,Z1419⟩,⟨(R u43 Z2225 43),(R (R Z5783 u56 56) u124 124),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 Z3059 64),Z7108,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3433,(R Z7336 u16 16),(R u65 Z28 65)⟩,⟨Z906,Z4548,Z906,Z906⟩,⟨Z1656,(R Z5321 u84 84),Z1656,Z1656⟩,⟨(R u49 Z2496 49),Z6194,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3654,Z7438,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1128,Z4774,Z1128,Z1128⟩,⟨Z1885,Z5462,Z1885,Z1885⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6574 u94 94),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z396,Z3863,Z7583,Z396⟩,⟨Z1292,(R Z4901 u124 124),Z1292,Z1292⟩,⟨Z2079,Z5710,Z2079,Z2079⟩,⟨(R u127 (R u87 Z2831 87) 127),Z6833,(R u127 (R u87 Z2831 87) 127),(R u127 (R u87 Z2831 87) 127)⟩⟩,⟨⟨Z612,(R Z4238 u56 56),(R Z7770 u94 94),Z612⟩,⟨Z1467,(R Z5048 u124 124),Z1467,Z1467⟩,⟨(R u43 Z2246 43),(R (R Z5811 u56 56) u124 124),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z7176 u16 16),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3496,(R Z7356 u16 16),(R u65 Z65 65)⟩,⟨Z982,Z4584,Z982,Z982⟩,⟨Z1742,(R (R Z5370 u84 84) u124 124),Z1742,Z1742⟩,⟨(R u113 Z2519 113),(R Z6286 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3715,(R Z7458 u94 94),(R u78 (R u70 Z288 70) 78)⟩,⟨(R u87 Z1184 87),Z4807,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1964,(R Z5484 u56 56),Z1964,Z1964⟩,⟨(R u113 Z2720 113),(R Z6739 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4006,Z7612,(R (R Z480 u14 14) u26 26)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R Z4949 u84 84) u124 124),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2095,Z5736,Z2095,Z2095⟩,⟨(R Z2891 u128 128),(R Z6854 u94 94),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4294 u84 84),(R Z7789 u94 94),(R u109 Z664 109)⟩,⟨(R Z1516 u94 94),Z5216,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2301 45),(R Z5835 u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3206 u94 94) u128 128),Z7220,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3547,(R Z7388 u16 16),(R u65 Z117 65)⟩,⟨Z1004,Z4644,Z1004,Z1004⟩,⟨(R u107 Z1815 107),(R Z5388 u84 84),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2551 113),Z6402,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z341,Z3767,(R Z7492 u94 94),Z341⟩,⟨Z1201,(R Z4856 u124 124),Z1201,Z1201⟩,⟨Z1996,(R Z5504 u56 56),Z1996,Z1996⟩,⟨Z2770,(R Z6775 u16 16),Z2770,Z2770⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4036 u56 56),Z7648,(R u90 (R u78 Z504 78) 90)⟩,⟨Z1393,(R Z4998 u56 56),Z1393,Z1393⟩,⟨Z2176,Z5762,Z2176,Z2176⟩,⟨(R Z2971 u26 26),(R Z7053 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z773 u111 111),Z4346,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1584,Z5272,Z1584,Z1584⟩,⟨(R u45 Z2330 45),(R Z5864 u56 56),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3280 64),(R Z7294 u16 16),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3388,(R Z7322 u16 16),(R u1 Z12 1)⟩,⟨Z828,Z4508,Z828,Z828⟩,⟨Z1625,(R Z5303 u56 56),Z1625,Z1625⟩,⟨(R u64 Z2449 64),Z6126,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z174,Z3613,Z7419,Z174⟩,⟨Z1099,(R Z4722 u124 124),Z1099,Z1099⟩,⟨Z1869,Z5444,Z1869,Z1869⟩,⟨(R u113 Z2617 113),(R Z6498 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u70 Z383 70),Z3825,(R Z7537 u94 94),(R u70 Z383 70)⟩,⟨(R Z1253 u84 84),(R Z4885 u56 56),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2053,Z5691,Z2053,Z2053⟩,⟨(R (R Z2810 u23 23) u56 56),Z6808,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R Z590 u16 16),Z4116,Z7708,(R Z590 u16 16)⟩,⟨Z1423,Z5027,Z1423,Z1423⟩,⟨(R u107 Z2230 107),Z5791,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3067,(R Z7137 u94 94),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3439,(R Z7340 u16 16),(R u65 Z32 65)⟩,⟨(R u90 Z927 90),Z4560,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R Z1672 u94 94),(R Z5325 u84 84),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2507 113),Z6226,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3672,Z7445,(R u65 Z231 65)⟩,⟨(R u70 Z1137 70),Z4782,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1889,Z5467,Z1889,Z1889⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6585 u94 94),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z404,Z3874,Z7592,Z404⟩,⟨(R u90 Z1335 90),(R Z4933 u56 56),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2083,(R Z5714 u124 124),Z2083,Z2083⟩,⟨Z2870,Z6841,Z2870,Z2870⟩⟩,⟨⟨Z616,(R Z4254 u84 84),(R Z7774 u94 94),Z616⟩,⟨Z1475,(R Z5054 u124 124),Z1475,Z1475⟩,⟨(R u43 Z2250 43),Z5818,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u64 Z3160 64),Z7189,(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3503,(R Z7360 u16 16),(R u65 Z69 65)⟩,⟨Z992,Z4600,Z992,Z992⟩,⟨Z1756,(R Z5375 u84 84),Z1756,Z1756⟩,⟨(R u49 Z2523 49),(R Z6314 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3721,Z7468,(R u78 (R u70 Z293 70) 78)⟩,⟨(R u87 Z1188 87),Z4811,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u70 Z1973 70),Z5489,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2734,Z6758,Z2734,Z2734⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4011,Z7618,(R (R Z485 u14 14) u26 26)⟩,⟨Z1361,Z4956,Z1361,Z1361⟩,⟨Z2099,(R Z5744 u124 124),Z2099,Z2099⟩,⟨Z2916,Z6865,Z2916,Z2916⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R (R Z4302 u84 84) u124 124),Z7813,(R u78 (R u70 Z708 70) 78)⟩,⟨Z1523,Z5220,Z1523,Z1523⟩,⟨(R u45 Z2312 45),(R Z5844 u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3210 u94 94) u128 128),Z7234,(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3557,Z7398,(R u65 Z127 65)⟩,⟨Z1008,(R Z4662 u124 124),Z1008,Z1008⟩,⟨(R u107 Z1828 107),(R (R Z5394 u84 84) u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2555 113),Z6418,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3794,Z7502,(R u87 Z345 87)⟩,⟨Z1218,Z4861,Z1218,Z1218⟩,⟨Z2017,(R Z5659 u56 56),Z2017,Z2017⟩,⟨Z2774,Z6780,Z2774,Z2774⟩⟩,⟨⟨(R u43 Z531 43),Z4042,(R Z7654 u94 94),(R u43 Z531 43)⟩,⟨Z1398,Z5003,Z1398,Z1398⟩,⟨Z2198,Z5766,Z2198,Z2198⟩,⟨(R u90 Z2990 90),(R Z7058 u16 16),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u78 Z804 78),Z4351,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u87 Z1600 87),Z5280,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2335 45),(R Z5965 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3320,(R (R Z7298 u16 16) u94 94),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3395,(R Z7326 u16 16),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4520,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1630,(R Z5308 u56 56),Z1630,Z1630⟩,⟨(R Z2483 u111 111),Z6150,(R Z2483 u111 111),(R Z2483 u111 111)⟩⟩,⟨⟨Z189,Z3632,Z7426,Z189⟩,⟨Z1106,Z4741,Z1106,Z1106⟩,⟨Z1876,Z5449,Z1876,Z1876⟩,⟨(R Z2649 u56 56),Z6518,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z387,Z3843,Z7567,Z387⟩,⟨(R Z1276 u26 26),(R Z4890 u56 56),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2060,(R Z5698 u56 56),Z2060,Z2060⟩,⟨(R u127 Z2818 127),Z6813,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z597,Z4216,(R Z7736 u94 94),Z597⟩,⟨Z1433,Z5034,Z1433,Z1433⟩,⟨(R u107 Z2238 107),Z5797,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3105,(R Z7141 u94 94),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3464,(R Z7345 u16 16),(R u1 Z38 1)⟩,⟨(R Z957 u23 23),Z4568,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R Z1676 u128 128),(R Z5358 u84 84),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2511 113),(R Z6250 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3683,Z7449,(R u65 Z239 65)⟩,⟨(R u87 Z1176 87),(R Z4792 u84 84),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u45 Z1905 45),Z5471,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2694 49),Z6638,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3974,(R Z7598 u94 94),(R u65 Z437 65)⟩,⟨(R u90 Z1342 90),(R Z4940 u84 84),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2087,(R Z5722 u124 124),Z2087,Z2087⟩,⟨Z2878,Z6845,Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4270 u84 84),(R Z7779 u94 94),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1505,(R (R Z5204 u56 56) u84 84),Z1505,Z1505⟩,⟨(R u107 Z2270 107),(R Z5824 u56 56),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u64 Z3172 64),Z7198,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3519,(R (R Z7365 u16 16) u94 94),(R u1 Z89 1)⟩,⟨Z996,(R Z4612 u124 124),Z996,Z996⟩,⟨Z1774,(R (R Z5379 u84 84) u124 124),Z1774,Z1774⟩,⟨(R u49 Z2527 49),Z6350,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3741,Z7475,(R Z323 u23 23)⟩,⟨(R u87 Z1192 87),(R Z4846 u124 124),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u70 Z1982 70),Z5494,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R Z2757 u56 56),(R Z6767 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u78 Z492 78),Z4024,Z7628,(R u78 Z492 78)⟩,⟨Z1377,Z4960,Z1377,Z1377⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5750 u124 124),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u113 Z2930 113),Z6871,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z724,Z4326,Z7833,Z724⟩,⟨(R Z1541 u26 26),Z5256,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u109 Z2317 109),(R Z5850 u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u127 Z3255 127),(R Z7259 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z141,Z3574,(R Z7402 u94 94),Z141⟩,⟨(R Z1065 u23 23),(R Z4680 u56 56),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1841,(R (R Z5400 u84 84) u124 124),Z1841,Z1841⟩,⟨Z2575,Z6434,Z2575,Z2575⟩⟩,⟨⟨Z359,Z3800,Z7512,Z359⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z4865 u124 124),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2025,Z5665,Z2025,Z2025⟩,⟨Z2778,Z6786,Z2778,Z2778⟩⟩,⟨⟨(R u107 Z548 107),(R Z4058 u84 84),(R Z7658 u94 94),(R u107 Z548 107)⟩,⟨Z1404,Z5010,Z1404,Z1404⟩,⟨Z2204,(R Z5771 u124 124),Z2204,Z2204⟩,⟨Z2999,(R Z7062 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z809,(R Z4358 u124 124),Z809,Z809⟩,⟨(R u127 Z1605 127),Z5286,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u109 Z2358 109),Z5986,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3326,(R Z7302 u16 16),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,(R Z7332 u16 16),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4538 u56 56),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u64 Z1638 64),(R Z5317 u84 84),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2490 49),Z6178,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3639,Z7430,(R Z193 u84 84)⟩,⟨(R Z1121 u6 6),(R Z4748 u124 124),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1881,Z5455,Z1881,Z1881⟩,⟨(R Z2654 u56 56),Z6546,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u70 Z392 70),Z3854,Z7572,(R u70 Z392 70)⟩,⟨(R u90 Z1283 90),(R Z4895 u124 124),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R Z2072 u56 56),(R Z5703 u56 56),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u127 (R u87 Z2822 87) 127),Z6823,(R u127 (R u87 Z2822 87) 127),(R u127 (R u87 Z2822 87) 127)⟩⟩,⟨⟨Z608,Z4228,Z7749,Z608⟩,⟨(R u90 Z1442 90),(R Z5043 u56 56),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2242,(R Z5803 u56 56),Z2242,Z2242⟩,⟨(R u109 Z3139 109),Z7154,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3489,(R Z7350 u16 16),(R u1 Z45 1)⟩,⟨(R Z962 u23 23),(R Z4576 u56 56),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5363 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2515 113),(R Z6266 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3707,(R Z7454 u94 94),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u87 Z1180 87),(R (R Z4796 u84 84) u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u109 Z1931 109),(R Z5477 u56 56),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2713 113),Z6682,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z455,(R Z3986 u84 84),(R Z7602 u94 94),Z455⟩,⟨(R u90 Z1349 90),(R Z4944 u84 84),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2091,(R Z5728 u56 56),Z2091,Z2091⟩,⟨(R Z2887 u128 128),(R Z6850 u94 94),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4280 u84 84),(R Z7784 u94 94),(R u109 Z657 109)⟩,⟨Z1510,Z5212,Z1510,Z1510⟩,⟨(R u107 Z2277 107),(R Z5829 u124 124),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3183,Z7211,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3525,(R Z7372 u16 16),(R u1 Z102 1)⟩,⟨Z1000,Z4632,Z1000,Z1000⟩,⟨Z1781,(R Z5384 u84 84),Z1781,Z1781⟩,⟨(R u49 Z2531 49),Z6374,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z333,Z3760,Z7484,Z333⟩,⟨(R u87 Z1197 87),Z4851,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u70 Z1987 70),(R Z5499 u56 56),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2763,(R Z6771 u16 16),Z2763,Z2763⟩⟩,⟨⟨(R u90 Z499 90),Z4031,Z7639,(R u90 Z499 90)⟩,⟨Z1387,Z4964,Z1387,Z1387⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5757 u56 56),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2946,Z6879,Z2946,Z2946⟩⟩,⟨⟨(R Z749 u16 16),Z4334,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1572,Z5268,Z1572,Z1572⟩,⟨(R u109 Z2325 109),(R (R Z5857 u56 56) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u127 (R Z3262 u111 111) 127) u128 128),Z7275,(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨Z160,Z3585,Z7411,Z160⟩,⟨(R u87 Z1071 87),(R Z4696 u56 56),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1853,(R Z5406 u84 84),Z1853,Z1853⟩,⟨(R u49 Z2588 49),Z6453,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z374 u6 6) u16 16),Z3814,(R Z7522 u94 94),(R (R Z374 u6 6) u16 16)⟩,⟨(R u87 Z1230 87),(R Z4873 u124 124),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R Z2043 u111 111),Z5670,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2782,Z6794,Z2782,Z2782⟩⟩,⟨⟨(R u107 Z557 107),Z4096,Z7669,(R u107 Z557 107)⟩,⟨Z1410,Z5015,Z1410,Z1410⟩,⟨(R u43 Z2214 43),Z5777,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7073 u94 94),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R u78 Z815 78),Z4470,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u87 Z1609 87),Z5290,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6005,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3341,(R Z7309 u16 16),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3357,(R Z7318 u16 16),(R u1 Z7 1)⟩,⟨Z820,(R Z4498 u56 56),Z820,Z820⟩,⟨(R u127 (R u87 Z1616 87) 127),(R Z5299 u56 56),(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6102,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z165,Z3608,Z7416,Z165⟩,⟨Z1095,(R (R Z4712 u56 56) u124 124),Z1095,Z1095⟩,⟨Z1863,(R (R Z5413 u56 56) u84 84),Z1863,Z1863⟩,⟨(R u113 Z2605 113),Z6478,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u70 Z380 70),Z3821,(R Z7534 u94 94),(R u70 Z380 70)⟩,⟨Z1241,Z4881,Z1241,Z1241⟩,⟨Z2049,Z5688,Z2049,Z2049⟩,⟨Z2787,Z6801,Z2787,Z2787⟩⟩,⟨⟨(R Z586 u16 16),(R Z4108 u56 56),(R Z7700 u94 94),(R Z586 u16 16)⟩,⟨Z1420,Z5023,Z1420,Z1420⟩,⟨(R u107 Z2226 107),(R Z5784 u56 56),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3061,(R Z7109 u94 94),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3434,(R Z7337 u16 16),(R u65 Z29 65)⟩,⟨(R Z907 u26 26),Z4554,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1657,(R Z5322 u84 84),Z1657,Z1657⟩,⟨(R u49 Z2499 49),(R Z6198 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3656,Z7439,(R u70 (R u65 Z225 65) 70)⟩,⟨(R u70 Z1131 70),Z4778,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1886,Z5464,Z1886,Z1886⟩,⟨(R Z2677 u84 84),(R Z6578 u94 94),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z397,Z3864,Z7584,Z397⟩,⟨Z1293,Z4922,Z1293,Z1293⟩,⟨Z2080,Z5711,Z2080,Z2080⟩,⟨(R u127 (R u87 Z2833 87) 127),Z6834,(R u127 (R u87 Z2833 87) 127),(R u127 (R u87 Z2833 87) 127)⟩⟩,⟨⟨Z613,(R Z4240 u56 56),(R Z7771 u94 94),Z613⟩,⟨Z1468,Z5049,Z1468,Z1468⟩,⟨(R u43 Z2247 43),(R Z5812 u56 56),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3150 109),(R (R Z7179 u16 16) u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3498,(R Z7357 u16 16),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z986 u84 84),Z4592,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1752,(R Z5371 u84 84),Z1752,Z1752⟩,⟨(R u113 Z2520 113),Z6298,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u70 Z289 70),Z3716,(R Z7459 u94 94),(R u70 Z289 70)⟩,⟨(R u87 Z1185 87),Z4808,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z1965 u6 6),(R Z5485 u124 124),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2725 113),Z6742,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z481 u14 14),Z4007,Z7613,(R Z481 u14 14)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z4950 u84 84),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2096,(R Z5740 u124 124),Z2096,Z2096⟩,⟨(R Z2892 u128 128),Z6857,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4296 u84 84),(R Z7791 u94 94),(R u78 Z698 78)⟩,⟨(R Z1517 u94 94),Z5217,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2306 45),(R Z5840 u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3207 u94 94) u128 128),Z7223,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3551,(R Z7389 u16 16),(R u65 Z118 65)⟩,⟨Z1005,Z4652,Z1005,Z1005⟩,⟨(R u107 Z1818 107),(R Z5390 u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2552 113),Z6406,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3769,Z7493,(R u87 Z342 87)⟩,⟨Z1212,Z4857,Z1212,Z1212⟩,⟨Z1997,(R Z5506 u124 124),Z1997,Z1997⟩,⟨Z2771,(R Z6776 u16 16),Z2771,Z2771⟩⟩,⟨⟨Z512,(R Z4038 u124 124),Z7649,Z512⟩,⟨Z1394,(R Z4999 u124 124),Z1394,Z1394⟩,⟨Z2177,Z5763,Z2177,Z2177⟩,⟨(R Z2972 u26 26),(R Z7055 u16 16),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R Z774 u111 111),Z4348,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R (R Z1594 u23 23) u63 63),(R Z5273 u56 56),(R (R Z1594 u23 23) u63 63),(R (R Z1594 u23 23) u63 63)⟩,⟨(R u45 Z2331 45),(R Z5866 u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3283 64),(R Z7295 u16 16),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3392,(R (R Z7323 u16 16) u94 94),(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4514,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1626,(R Z5304 u124 124),Z1626,Z1626⟩,⟨(R Z2457 u16 16),Z6130,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z176,Z3614,Z7423,Z176⟩,⟨Z1100,(R Z4724 u124 124),Z1100,Z1100⟩,⟨Z1870,Z5445,Z1870,Z1870⟩,⟨Z2626,Z6506,Z2626,Z2626⟩⟩,⟨⟨Z384,Z3830,Z7547,Z384⟩,⟨Z1254,(R Z4886 u124 124),Z1254,Z1254⟩,⟨Z2054,(R Z5694 u56 56),Z2054,Z2054⟩,⟨(R (R (R Z2811 u23 23) u56 56) u63 63),(R Z6809 u94 94),(R (R (R Z2811 u23 23) u56 56) u63 63),(R (R (R Z2811 u23 23) u56 56) u63 63)⟩⟩,⟨⟨(R Z591 u16 16),Z4194,Z7718,(R Z591 u16 16)⟩,⟨Z1430,Z5030,Z1430,Z1430⟩,⟨(R u107 Z2232 107),(R Z5792 u56 56),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 Z3069 64),(R Z7138 u94 94),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,(R Z7341 u16 16),(R u65 Z34 65)⟩,⟨(R u90 Z929 90),Z4562,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨(R (R Z1673 u94 94) u128 128),(R Z5353 u84 84),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u113 Z2508 113),(R Z6234 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3675,Z7446,(R u65 Z232 65)⟩,⟨(R u70 Z1140 70),(R Z4784 u84 84),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1890,Z5468,Z1890,Z1890⟩,⟨Z2681,(R Z6586 u94 94),Z2681,Z2681⟩⟩,⟨⟨Z406,Z3875,Z7593,Z406⟩,⟨(R u90 Z1336 90),(R Z4934 u124 124),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2084,Z5715,Z2084,Z2084⟩,⟨Z2872,Z6842,Z2872,Z2872⟩⟩,⟨⟨Z617,(R Z4256 u84 84),(R Z7776 u94 94),Z617⟩,⟨Z1477,(R Z5193 u84 84),Z1477,Z1477⟩,⟨(R u43 Z2251 43),(R Z5819 u56 56),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u64 Z3162 64),Z7190,(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3505,(R (R Z7362 u16 16) u94 94),(R u65 Z70 65)⟩,⟨Z993,Z4602,Z993,Z993⟩,⟨Z1768,(R Z5376 u84 84),Z1768,Z1768⟩,⟨(R u49 Z2524 49),(R Z6315 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u70 Z296 70),Z3724,Z7469,(R u70 Z296 70)⟩,⟨(R u87 Z1189 87),Z4839,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1975,(R Z5490 u56 56),Z1975,Z1975⟩,⟨Z2754,(R Z6764 u16 16),Z2754,Z2754⟩⟩,⟨⟨(R u78 Z486 78),Z4012,Z7619,(R u78 Z486 78)⟩,⟨Z1362,Z4957,Z1362,Z1362⟩,⟨Z2100,Z5745,Z2100,Z2100⟩,⟨(R u113 Z2921 113),Z6867,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(R Z4308 u84 84),Z7819,(R u78 (R u70 Z712 70) 78)⟩,⟨Z1528,Z5248,Z1528,Z1528⟩,⟨(R u109 Z2314 109),Z5845,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u127 Z3248 127),Z7235,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3559,Z7399,(R u65 Z128 65)⟩,⟨Z1009,(R Z4664 u124 124),Z1009,Z1009⟩,⟨(R u107 Z1830 107),(R Z5395 u84 84),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2556 113),Z6422,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3795,(R Z7503 u94 94),(R u87 Z346 87)⟩,⟨(R Z1222 u23 23),Z4862,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2018,(R Z5660 u124 124),Z2018,Z2018⟩,⟨Z2775,Z6781,Z2775,Z2775⟩⟩,⟨⟨(R u107 Z542 107),Z4043,(R Z7655 u94 94),(R u107 Z542 107)⟩,⟨Z1399,Z5007,Z1399,Z1399⟩,⟨Z2201,Z5768,Z2201,Z2201⟩,⟨(R u90 Z2991 90),(R (R Z7059 u16 16) u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u78 Z805 78),Z4352,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1601,(R Z5281 u56 56),Z1601,Z1601⟩,⟨(R u45 Z2337 45),Z5974,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3321,(R Z7299 u16 16),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3399,(R Z7327 u16 16),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4528,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u64 Z1632 64),(R Z5310 u124 124),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R (R Z2484 u111 111) u128 128),Z6154,(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩⟩,⟨⟨(R Z190 u84 84),Z3633,Z7427,(R Z190 u84 84)⟩,⟨Z1108,Z4745,Z1108,Z1108⟩,⟨Z1877,(R Z5450 u56 56),Z1877,Z1877⟩,⟨(R Z2650 u56 56),Z6526,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z388,Z3845,Z7568,Z388⟩,⟨(R Z1278 u26 26),(R Z4891 u124 124),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2062,(R Z5699 u124 124),Z2062,Z2062⟩,⟨Z2819,Z6814,Z2819,Z2819⟩⟩,⟨⟨Z599,Z4218,(R Z7737 u94 94),Z599⟩,⟨(R Z1434 u26 26),(R Z5039 u124 124),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2239 107),(R Z5798 u56 56),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3115 45),(R Z7142 u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3465,(R Z7347 u16 16),(R u1 Z39 1)⟩,⟨(R Z958 u23 23),Z4570,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R (R Z1677 u94 94) u128 128),(R (R Z5359 u56 56) u84 84),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R u113 Z2512 113),(R Z6254 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3684,Z7450,(R u78 (R u70 Z275 70) 78)⟩,⟨(R u87 Z1177 87),(R Z4793 u84 84),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u109 Z1918 109),Z5474,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2700 49),Z6646,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3975,(R Z7599 u94 94),(R u65 Z440 65)⟩,⟨(R u90 Z1343 90),(R Z4941 u84 84),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2088,Z5723,Z2088,Z2088⟩,⟨Z2879,Z6846,Z2879,Z2879⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4272 u84 84),(R Z7780 u94 94),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1506,(R (R Z5205 u84 84) u124 124),Z1506,Z1506⟩,⟨(R u107 Z2272 107),(R Z5825 u124 124),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u64 Z3173 64),Z7199,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3521,(R (R Z7366 u16 16) u94 94),(R u1 Z91 1)⟩,⟨Z997,Z4616,Z997,Z997⟩,⟨Z1778,(R Z5380 u84 84),Z1778,Z1778⟩,⟨(R u49 Z2528 49),Z6358,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z328,Z3756,Z7479,Z328⟩,⟨(R u87 Z1193 87),Z4847,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u70 Z1984 70),(R Z5495 u56 56),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2759,(R Z6768 u16 16),Z2759,Z2759⟩⟩,⟨⟨(R u78 Z496 78),Z4026,(R Z7634 u94 94),(R u78 Z496 78)⟩,⟨Z1378,Z4961,Z1378,Z1378⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5753,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2934 113),Z6872,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z746 u16 16),Z4328,Z7844,(R Z746 u16 16)⟩,⟨(R (R Z1542 u14 14) u26 26),Z5258,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u109 Z2322 109),(R Z5853 u56 56),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u127 (R Z3258 u111 111) 127) u128 128),(R Z7260 u94 94),(R (R u127 (R Z3258 u111 111) 127) u128 128),(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨Z148,Z3575,Z7405,Z148⟩,⟨Z1067,(R Z4684 u124 124),Z1067,Z1067⟩,⟨Z1849,(R Z5401 u84 84),Z1849,Z1849⟩,⟨(R u49 Z2576 49),Z6438,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z360,Z3810,(R Z7513 u94 94),Z360⟩,⟨(R (R Z1226 u23 23) u56 56),Z4866,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2029,Z5667,Z2029,Z2029⟩,⟨Z2779,Z6787,Z2779,Z2779⟩⟩,⟨⟨(R u107 Z551 107),Z4080,Z7662,(R u107 Z551 107)⟩,⟨Z1407,Z5012,Z1407,Z1407⟩,⟨Z2206,Z5772,Z2206,Z2206⟩,⟨(R u43 Z3009 43),(R Z7063 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z810,(R Z4360 u124 124),Z810,Z810⟩,⟨(R u87 Z1606 87),Z5287,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5990,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3327,(R Z7303 u16 16),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3418,(R Z7333 u16 16),(R u65 Z25 65)⟩,⟨Z883,(R Z4540 u56 56),Z883,Z883⟩,⟨(R u64 Z1640 64),(R Z5318 u84 84),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2491 49),Z6182,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z194,Z3641,Z7432,Z194⟩,⟨(R u70 Z1124 70),Z4749,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1882,Z5459,Z1882,Z1882⟩,⟨Z2660,Z6550,Z2660,Z2660⟩⟩,⟨⟨(R u70 Z393 70),Z3860,Z7573,(R u70 Z393 70)⟩,⟨(R u90 Z1284 90),Z4896,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2076,(R Z5705 u124 124),Z2076,Z2076⟩,⟨(R u87 Z2823 87),Z6824,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z609,Z4232,Z7759,Z609⟩,⟨(R u90 Z1451 90),(R Z5044 u124 124),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2243 43),(R Z5807 u56 56),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3141 109),(R Z7173 u16 16),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3491,(R (R Z7353 u16 16) u94 94),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u87 Z979 87),(R Z4578 u124 124),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5364 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6270 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3708,(R Z7455 u94 94),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u87 Z1181 87),(R Z4797 u84 84),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1939,(R Z5478 u124 124),Z1939,Z1939⟩,⟨(R u113 Z2714 113),Z6694,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z459,Z3990,(R Z7603 u94 94),Z459⟩,⟨(R u90 Z1353 90),(R Z4946 u84 84),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2092,(R Z5729 u124 124),Z2092,Z2092⟩,⟨(R Z2888 u128 128),(R Z6851 u94 94),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4284 u84 84),(R Z7785 u94 94),(R u109 Z659 109)⟩,⟨(R Z1513 u94 94),Z5213,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R Z2294 u124 124),Z5830,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3189,Z7212,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3528,(R Z7378 u16 16),(R u1 Z104 1)⟩,⟨Z1001,(R Z4636 u56 56),Z1001,Z1001⟩,⟨Z1782,(R Z5385 u84 84),Z1782,Z1782⟩,⟨(R u49 Z2532 49),Z6382,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u87 Z334 87),Z3761,Z7486,(R u87 Z334 87)⟩,⟨(R u87 Z1198 87),Z4853,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u70 Z1988 70),(R Z5500 u124 124),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2764,(R Z6772 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R u90 Z501 90),Z4032,(R Z7643 u94 94),(R u90 Z501 90)⟩,⟨Z1388,Z4992,Z1388,Z1388⟩,⟨Z2155,(R Z5758 u124 124),Z2155,Z2155⟩,⟨Z2958,(R Z7044 u94 94),Z2958,Z2958⟩⟩,⟨⟨Z750,Z4336,Z750,Z750⟩,⟨Z1573,Z5269,Z1573,Z1573⟩,⟨(R u109 Z2326 109),(R Z5858 u56 56),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7280,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨Z161,Z3598,Z7412,Z161⟩,⟨(R u87 Z1072 87),(R Z4700 u124 124),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1856,(R (R Z5408 u56 56) u84 84),Z1856,Z1856⟩,⟨(R u49 Z2591 49),Z6454,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z3816,Z7526,(R (R Z375 u6 6) u16 16)⟩,⟨(R u87 Z1231 87),Z4874,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R Z2044 u111 111),(R Z5676 u56 56),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2783,Z6795,Z2783,Z2783⟩⟩,⟨⟨(R u107 Z558 107),Z4100,Z7673,(R u107 Z558 107)⟩,⟨Z1411,Z5016,Z1411,Z1411⟩,⟨(R u43 Z2216 43),(R Z5779 u56 56),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7075,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R u78 Z816 78),Z4472,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u127 Z1611 127),(R Z5294 u56 56),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u109 Z2363 109),Z6006,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3351,(R Z7310 u16 16),Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38381 ok38381)
